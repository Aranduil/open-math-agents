import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H1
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

private def L1 : List ℕ := [0x0]

private def L2 : List ℕ := [0x1]

private def L3 : List ℕ := [0x6]

private def L4 : List ℕ := [0x1e,0x38]

private def L5 : List ℕ := [0x1f8,0x3c0,0x1a9]

private def L6 : List ℕ := [0x1df8,0x7c00,0x2de0,0x3fc0]

private def L7 : List ℕ := [0x7bfc0,0x1f8000,0xbbe00,0x9f01e,0xe3cc0,0xffc00]

private def L8 : List ℕ := [0x1e7bfc0,0xfe00000,0x4fc01f8,0x70f9c00,0xe01b31e,0x4dc05a9,0x3effc00,0x5efc000,0x1f9b300,0x7ff8000]

private def L9 : List ℕ := [0x1f3effc00,0x707e78000,0x47f001df8,0x477fc0000,0xe03039df8,0x4be022de0,0xe00cc45a9,0x8730ffc00,0x331e7b300,0x1ff039c00,0x4fe003fc0,0x3f7ff8000,0x1fcec6000,0x5f7f00000,0x7ffe00000,0xff0000000]

private def L10 : List ℕ := [0x138c00e39df8,0x1f1f3effc00,0xa3cc209f01e,0x8ff0007bfc0,0xf07f1e00000,0xa3cc21830de,0xe07f3e00000,0x1c0301e7bfc0,0x781f3e39c00,0x1c030163ade0,0xc7f80001df8,0x3f3f7ff8000,0x96e010aba09,0x1c00c611b2c6,0x10b307738120,0x9ce006e3cc0,0x1c00c601968c,0x1231c5efc000,0x3c3c679801e,0x138077ff8000,0x1f67cec6000,0x10f306f78200,0x10f307ff8000,0x3fc771c0000,0x9fe000ffc00,0x3ff01e78000,0x3fcf6180000,0x7f7ffe00000,0xbf7f8000000,0xffff0000000,0x1ff000000000]

private def L11 : List ℕ := [0x28d98204dc05a9,0x4998023269f01e,0x28f98204fc01f8,0x7e3f3f7ff8000,0x780073871c1df8,0x21ff0001e7bfc0,0x21fb040981bfc0,0x4e1800f1e7bfc0,0x28f98208f061f8,0x299b0031f9b300,0x2871c2067e001e,0x6187083e060cde,0x41f8070e07bfc0,0x780070771c1df8,0x60ec0c071c1df8,0x31ff000007bfc0,0x2879820c0a1cf8,0x2879824c0a0cf8,0x70060171ebbe00,0x28d9821c2c19a9,0x1e03f3f1e78000,0x3193340667b300,0xce671f3ec6000,0x3c0ff1f0000000,0x700601c1ee3cc0,0x70060161aaba01,0x380ff3f0000000,0x18e3f3f71c0000,0x7fc73871c0000,0x23fe0003effc00,0x21efff00000000,0x259c01056e40c6,0x259c01156e4086,0x70018608ec5c38,0x700601f3effc00,0x70018600e64d18,0x438607c9e00cc0,0x237c0202fc1c20,0xfe7f7ffe00000,0x271c00770f9c00,0x458436fb8040c0,0x66c38f6160300,0x458436f3e84000,0x4e00f737e60000,0x42e60779e02200,0xc6536cb80401e,0x4b0275f7f00000,0x4e00f7ffe00000,0x7ef8f80e38000,0x7ecfcf6180000,0xff8f70e000000,0x25fc0105efc000,0xfff00f1e00000,0x43e607ffe00000,0xff9f60c000000,0xffe01f3e00000,0x27fc0007ff8000,0x2feff800000000,0x1feffff0000000,0x3ffff000000000]

private def L12 : List ℕ := [0x145e60404be022de0,0x146660404ce01b2c6,0x24c60046254dc01a9,0x1f87e3f3f7ff8000,0x146660404ce01968c,0x146660414ce0132c6,0x2586004c0f1f9b300,0x146660414ce01168d,0x10ffc0001f3effc00,0x143e302047b1061f8,0x241e00543869180f8,0x207e00f0f01e7bfc0,0x143ec0181ff039c00,0x146660414ce21328d,0x2984068c4ce01b31e,0x3c00e00f0f1e7bfc0,0x143c704067f0001f8,0x14c6c0031bc6c5026,0x113e304067f0001f8,0x2466204323476431e,0x2706001f1f3effc00,0x246620432367e001e,0x3c001e0f70e07bfc0,0x3181064c73980331e,0x24e600433347e001e,0x303870383f7ff8000,0x31810740b3806331e,0x143e704047f001df8,0x3c001e7070e07bfc0,0x13c60e80e03039df8,0xf831f8f00007bfc0,0x33010e98e700c61f8,0x143e7040c07039df8,0x10dec080980eddc20,0x33010f806730c61f8,0x10dec0849806ddc20,0x107de100331e7b300,0x33010f1887c0c61f8,0x107ec0908c067cf00,0x3f8fe7f7ffe00000,0x131e1890e0066431e,0x24c60047274fc01f8,0x187fe000001e7bfc0,0x107e60408c8663fc0,0x3183810c031e7bfc0,0x145e60448b8982de0,0x30c1c107e03039df8,0x151e185093806701e,0x11e780033379e001e,0x14c6c0071fcec6000,0x1464e0034fe603300,0x143e5040879181fc0,0x21e207330c7ff8000,0x10fec0801ff039c00,0x99d863ccc618001e,0x1266e0030fe603300,0x147e5040878181fc0,0x8fcf10780f039c00,0x30c1c106e030315a9,0x146466404fe603300,0x30c1c106c130315a9,0x1fd87300f79e0000,0x109c584063b80401e,0x301919508c267fc00,0x30616140b09818cde,0x149c784073d80001e,0x3182194083e060cde,0x227e00b0709e03fc0,0x3181870cc31863fc0,0xc7be1f000007bfc0,0x1e078038380e39df8,0x1fb8fc73871c0000,0x3ffe00f0f1e00000,0x141e6048c05838fc0,0x141e6048c45018ee6,0x14666040c0467b3c0,0x14366048c15031789,0x14666043c046633c0,0x380180271f4efe000,0x1864c680533e67000,0x3801802b174edc020,0x6799e3f3f6180000,0xf80fe7f0f1e00000,0x18c4ce80673ec6000,0x6394ed8b801001f8,0x7c1f03f3f0e38000,0x11999ecc3f6180000,0x598e68f4f8003300,0x599e08fcc001b300,0x380180381f70f9c00,0x380180381768d8c20,0xc18e63f707860000,0xc78fe7f70e000000,0x147e60404fe003fc0,0x3ff1e7070e000000,0x20fe00e0e03effc00,0x18ffc000003effc00,0x12c70020577101c38,0x12c70024577100c38,0x258086af738060300,0x119f00402fe078300,0x129f00204f6703300,0x59e06ac708078300,0x380060c08f61783c0,0x380060c00f313a1c0,0x380070c08770f9c00,0x3c3311f608e01c00,0x3801802f1f5efc000,0xf00fe7f1f3e00000,0x380060c00f2760f00,0x238106f33f1860000,0x39be13c031e60000,0x11bf00402fe078200,0x117f00401fc6e4000,0x213980e79f00c6000,0x1387000f707e78000,0x11ff80003f7ff8000,0x27003ef87f0e00000,0x3801803f3f7ff8000,0x11c70007587f38000,0x123f0038477fc0000,0x7f9feffff0000000,0x25801ebf738060000,0x22c10edf3f4100000,0x27003ee77f3000000,0x217980ef9f0084000,0x25809ebf7f8000000,0x27003effff0000000,0x23c10ebf7f8000000,0x2079e0ffff0000000,0x3fbe1f00f1e00000,0x3fb3f9f60c000000,0x12ff00205f7f00000,0x21f980ffff0000000,0x7ffc01f1f0000000,0x13ff00007ffe00000,0x7ff803f3f0000000,0xffbffff000000000]

private def L13 : List ℕ := [0x24c3001184b4ce0032c6,0x1fc3f8fe7f7ffe00000,0x1473301009ce006e3cc0,0x24c300118434ce00168c,0x107ff00001f1f3effc00,0x27830003e1f1f3effc00,0x145b3010096e012aba01,0x298201a3098e006c50e6,0x3c007003e1f1f3effc00,0x24c3009184a4ce00b685,0x144f3010893e0109bf00,0x145b3010296e010aba09,0x14633010098e00e64d18,0x3c000781ef0f01e7bfc0,0x144f3000893e008bae20,0x31c1c07000f0f1e7bfc0,0x303d80600f0f01e7bfc0,0x144f3010897e010bae20,0x14b3600062fc358e40c0,0x71c1f87e3f3871c0000,0x14633010498e0084d873,0x14633010898e00664d1e,0x14633010498e00a514ec,0x14633010498e00a5d0e4,0x2583001301f1fcec6000,0x2433001a063531e67000,0x14633010499e108c5833,0x24c3201180f4fe603300,0x25c3001184f0fe603300,0xb0c9987e3ccc6180000,0x143f381008ff0007bfc0,0x131f1c20107c071c1df8,0x131f1c201c00771c1df8,0x141f301001f78f039c00,0x183e78201c0301e7bfc0,0x107ef0400781f3e39c00,0x141f3003087e030ffc00,0x141f0c0c0a7b880c01f8,0x143f381010f80e07bfc0,0x141f1408087a88181fc0,0x8ce61a61c00f6160300,0x207f003c1e01f3effc00,0x149f0c080a79881c01f8,0x187ff0000001f3effc00,0x221f002707847f001df8,0x21e1c07c018070e39df8,0x14633010898e406c4d1e,0x281ce0780380771c1df8,0x14e36000e3fc771c0000,0x14633010498e20ac14ec,0x301dc04c01878f039df8,0x141e700309ff80039c00,0x14633010498e20a4d0e4,0x203f80066f0f01e7b300,0x121f300309ff80039c00,0x14633010498e20a494e4,0x87ecc0cfe0070ec6000,0x203f801e0f0f01e7bfc0,0x14633010498c108c54ad,0x121f700301ff80039c00,0x14633010491e208c54ad,0x161e700309f780039c00,0x29820323098e00cc45a9,0x31810c10e87f80039df8,0x3301182190c031e7bfc0,0x14633010698e208c54ac,0x29820323091e00cc45a9,0x31810c10f07e03039df8,0x2b020626033c3618331e,0x14633010698e208c14ec,0x280e0c2c0c48730ddc20,0x283201aa0d08c067fc00,0x14633000698e20ac50ec,0x28c201a80c0b0066331e,0x14633000698e20ac54ac,0x141e3c1009ff80039c00,0x14633000698e202cd0a6,0x109e2c100c7b801001f8,0x28c221a188cb0878331e,0x149e3c100e7d800001f8,0x14c3600183ccc61180de,0x330007a61c30c6183fc0,0x14c36000633c3294121e,0x330083a61c7086141ee0,0x28c221a18ccf0060331e,0x107f301009ff80039c00,0x283209ac0d09c067fc00,0x14633010699e208cd0a6,0x14c36000e33c36160318,0x14c36000e33c76141238,0x240f1013058548f01cf8,0x24c3201180f0f679b300,0x3600078d98f60a01cf00,0x24c30011e4f4fe003fc0,0x14c36000e33876160318,0x24c32001e8c8c8783fc0,0x2433101265353990701e,0x30c0e041fc0301e7bfc0,0x3c000f83ee0e03effc00,0x14c36000e37c76140238,0xf818fe3e00003effc00,0x2433181064353b90301e,0x240f1213058548f00cf8,0x10273010498c308c14e4,0x31810c13087f80039df8,0x31810c50107e03039df8,0x31808390ee79800c61f8,0x330007a19cc036183fc0,0x3c002384e98384fc01f8,0x2473101065363f80001e,0x63cc7be1f000007bfc0,0x318081930e39400c50f8,0xf8233f0018070ec61f8,0x330086066cf336183300,0xb0c87be130001863fc0,0x31c00781e7f7ffe00000,0x330086407cc036183fc0,0x30c0a1998f38c000331e,0xb0f07b8100301863fc0,0x330007e00cf336183300,0x301c8c1309fe000ffc00,0x148f26100a3cc209f01e,0x301c8c301876030ffc00,0x318083930e79800c61f8,0x148f26020a3cc21830de,0x18e31c00e073f7ff8000,0x318083d01678030c61f8,0x141f1c180c7f80001df8,0x141e3c100c7f80001df8,0xe1d0ffc0001830ffc00,0x3c000f9c0e0e03effc00,0xe1f03bc0181830ffc00,0x330087a61cf006183fc0,0xe1e0ff00601830ffc00,0x133311a21c00c469f01e,0x133311a21c00c47830de,0x330087e00cf306183fc0,0x13c305a09c030163ade0,0x303c380e07f7ffe00000,0x10f341a81300c9980cde,0x330087c610fc06183fc0,0x21e103f306067ce001f8,0x133311a211cc0469f01e,0x21e203f007867ce001f8,0x24e103a7fc0007ff8000,0x12e303a0138c00f381f8,0x12e313a0118c00f381f8,0x281c3c4ce187ffe00000,0x7e20ff0078070e39c00,0x9e0b39ce879800001f8,0x13e243a01e0180039df8,0x330083a61c7086141fc0,0x203c781feffff0000000,0x7e163b8f38000001df8,0x141f2c10180384f381f8,0x330083a31c72031061f8,0x10f360201300f79780c0,0x306083b811f203f3e000,0x10cf60201300f2f59200,0x10cf60209300b6778300,0xfc03f8fe0f0f1e00000,0x330087a61c7006141fc0,0x10cf6000930076759220,0x148f26121904c47830de,0x303091e202fc05efc000,0x36000f8f19f60c039c00,0x307091b812f105efc000,0x30c0c1e80b30c806331e,0x31c0c1a197300980331e,0x10f360207300c79780c0,0x330093e00a71831c01f8,0x10cf6021930032f59200,0x118ec64001f63a667000,0x10f3e00063c3c679801e,0x118ec64200f63a667000,0x330085c610bc06122de0,0x103ed8480330f8663300,0x36000fc318760c0ffc00,0x330085c6107c06122de0,0x330087e10c7306141fc0,0x150e3e4018c30e000cde,0x103f602410c131f9b300,0x106f6024118072f3e020,0x306083d4107383ff8000,0x307091e002fc05efc000,0xfde199e3c3c6180000,0x318083d0107e030c61f8,0x10ffe00003f3f7ff8000,0x266103b3e7860c039c00,0x20f121c660c3f9f80000,0x27030007e3f3f7ff8000,0x130f06241c013198331e,0x130f0c241c00729260f8,0x36000fcc01f78f039c00,0x306093d4107183ff8000,0x133318207c00c601bfc0,0x3180c3d01076030c61f8,0x3fc7f9feffff0000000,0x24c300116474be002de0,0x2433001266353980701e,0x123f18281830c619b300,0x321085c610bc06122de0,0x307091d81231c5efc000,0x1c3ff800000001e7bfc0,0x301c9c58138077ff8000,0x3601064c01363a66701e,0x145b301111688c0aba09,0x360118418430f8663fc0,0x31c0c1c194330980331e,0x144f301111388889bf00,0x106f30109148330ddc20,0x307091d81130c5efc000,0x114f061015083c06701e,0x144f301110788c89af00,0xfe61c610c3379e0000,0x144f300191388889bf00,0x30c0e0417c030163ade0,0x1473301071c83c0e3cc0,0x303098487304cf800cde,0x1533181070f80619b300,0x11b3c0026636cb80401e,0x123f182804f33e003300,0x144f300191788889be00,0x1633180878330818331e,0x23c00799ef3f30003300,0x144f02111138cc0bbe00,0x1533180064f33e603300,0x14c360007330c79e001e,0x32808c40f38c00f381f8,0x3cf81998f0f0000331e,0x1533380060f33e603300,0x3200b040fe0183039df8,0x14c3e0006330c79e001e,0x30a0e040f88300e79fc0,0x141f2c1010798c03fc00,0x143f2c1010790c03fc00,0x14c2618183fcf6180000,0x1132580068f738003300,0x153278006cfb30003300,0x8cce1a79cc00618001e,0x4cce1a79cc00618001e,0x12637000e1fe700c6000,0x10cf618183ccf6180000,0x10ff502001fd80f38000,0x8fe5c40f00d80f38000,0x30c0e0419c030185b2c6,0x1fef003ff8070e00000,0x8fe63c7100c771c0000,0x3180c1c31846030c50e6,0x303098507300f79f8000,0x300c8e5610c231ff8000,0x20cd60587300f1863300,0x230e1841fc0331863300,0x223f002a0e08f207fc00,0x223e20260f0cf0003fc0,0x20ff00380f03f1e78000,0x227f002a0e08f007fc00,0x213f002e0b08f8003fc0,0x4fd783e10f001e78000,0xb0ce1a670c00618331e,0x303039e80333cf80001e,0x30c0e1e00c30c1863fc0,0x71ce387e3f3871c0000,0x1fdf87e00f0f1e00000,0x1e02a007078078e01df8,0x1fdc7f1e7070e000000,0x1433301218211125f086,0x3800c00f03f787e38000,0x3800c00c61f535e64000,0xc604f8fe8767c000000,0x18c261a188f3361e0000,0x8ce61e008c3f61e0000,0x63ca7b6170008003fc0,0x63cc78fe7f70e000000,0x59c73a3e9f8000c6000,0x33ce607f3c036180000,0x67ccf8fe7f60c000000,0x61c8fbc178003039c00,0x47c4faf0f8800039c00,0x5b06e2a6e380000401e,0x59cf023f98000ec6000,0x3800c00e02f6378600c0,0xc607c0fee0670e00000,0x145f3010097e010bbe00,0x143f180808fb08183fc0,0x143f600603ff01e78000,0x227f002c0e09f00ffc00,0x3fff003e1f1f0000000,0xc7df07c000003effc00,0x258049abee3801807000,0x53f01a78cc806780000,0x3e1b04ce981f0e00000,0x31d83c7ec0b801c0000,0x3800c009e3f4f7f80000,0x3800c00ae2f4f6f00200,0xf807f9fe1f1f0000000,0x23808c3f07f070e00000,0x2ccb8478430f9800000,0x30d8187e4cb01980000,0x147f301009fe000ffc00,0x20ff00381c03f7ff8000,0x18ffe0000003f7ff8000,0x3800c00be3f5f7f00000,0xf007f9fe3f3f0000000,0x11ffc00007f7ffe00000,0x3800c00fe7f7ffe00000,0x7fcffbffff000000000,0x230c1e1ffcc330000000,0x241c7c38eff380000000,0x111f80070877ff000000]

private def L14 : List ℕ := [0x1fc1fc3f8fe7f7ffe00000,0x20fff000007e3f3f7ff8000,0x407f001f07c01f1f3effc00,0x47838000f83e1f1f3effc00,0x530200d18261c003294121e,0x4f030001f87e3f3f7ff8000,0x780007c0fbc1e01f3effc00,0x7c0003c079e0f0f01e7bfc0,0x603dc03801e0f0f01e7bfc0,0x283f3c08021ff0001e7bfc0,0x27c303d004e1800f1e7bfc0,0x27c303d00700700f1e7bfc0,0x78007001f87e3f3f7ff8000,0x283f3c080600f00f1e7bfc0,0x4b030009805e33c36160300,0x6381c038003e1f1f3effc00,0x231ece200780070771c1df8,0x231ece20060ec0c071c1df8,0xfc01fc3f8fe0f0f1e00000,0x49c30008791e8ff0007bfc0,0x1f8187f0f800001f3effc00,0x60e1c0203980c7c771c1df8,0x307ff80000001f1f3effc00,0x60e1c026000ec7c771c1df8,0x43c1c03e00600f0f1e7bfc0,0x47838003c03e1f1f3e39c00,0x3fc3fc7f9feffff0000000,0x61c0e0207f00700f1e7bfc0,0x530203118261c00c611b0de,0x11ce60d387000f707860000,0x530200d0a261c0076061e18,0x63010c087a1ff0001e7bfc0,0x49830088c12898e004d146d,0x530200d1a261c0076940e38,0x49830088c12889e004d1465,0x660118103c0e181f3effc00,0x560203031cc00f63a664300,0x63010c087c1fc0301e7bfc0,0x49830108c12698e008e4c1e,0x49830088492898e006d1464,0x49830088c92898e006dd026,0x530201d18261c0076141e38,0x4b0301019a5130076f58220,0x530201d18261c0076141f18,0x530201d18261c0076160f18,0x530201d18261c0076940e38,0x498300c8c12898e006d542c,0x289b3008424dc0104af6049,0x660003d307060c60a07cf00,0x28e330082271c00368d8c26,0x28b330081259c01154cc486,0x28b330081259c01156e4086,0x28b330081259c01116e4486,0x28b330081259c01156cc086,0x28b330081259c01116ec484,0x520e031302c1830ca07cf00,0x63010e09c20ff8000e39df8,0x66001e1307c018070e39df8,0x28b330001a59c01156ec084,0x780021c23a707847f001df8,0xc3cc3df87e000001e7bfc0,0x28b330081a5bc01056e40c4,0x516081d2df0020577701020,0x2660e1d03cf00060c039df8,0x1f033019c00e070771c1df8,0x2cc1c3206006c0c01e7bfc0,0x2660e1e03cc01860c039df8,0x7c000cc0781ef0f01e7b300,0x28b21048121bc01016e4484,0xb1d3e0fc20f38000001df8,0x60e1300e020ff8000e39df8,0x603d802402e0f08f007bfc0,0x601d601c04c01878f039df8,0x2c1d31e1c600c0c071c1df8,0x68611807010e87f80039df8,0x19e27830c30180070e39df8,0x581e1830c3018078f039df8,0x60e13028040f38c00e39df8,0xe3d7c1f841e0000007bfc0,0x4f0201e1c78038380e39df8,0x1c3dfc3f800000001e7bfc0,0x3e03e00380e00f0f1e7bfc0,0x1ce2c1e1c180c0c00e39df8,0x71c71c1f87e3f3871c0000,0x107c9e1c3f000078f039c00,0x2963600018b783547100c26,0x289b3008425dc0115ab4201,0x107d981c3b001878f039c00,0x289b3008425dc0111ab4601,0x28cc43c863e1c0001e7b300,0x219d81f003c0181f3ec6000,0x28c330082261c0082760f1e,0x290f6000a0b798474705020,0x28c330082261c0092468f54,0x28c330082261c0092760f16,0x28c330082261c0090760f54,0x1fcfc1f87e00f0f1e00000,0x28c330082263c1082560b1e,0x10fd31f9c000c7c771c0000,0x29336000989f134c7980c00,0x288f30084257841056bd220,0x10ff01d9c180c7c771c0000,0x660082d307061024b03ed20,0x28c330082a63c1082560b15,0x2933600098bf835c5904c00,0x2983600058c78324b0261e0,0x298320c842c18310b026d26,0x288f3008420fc410569d220,0x288f3008424f841056bc220,0x28c330084261c007303b1d8,0x28c330084261c007391b0d8,0x2963600038bf87587101c00,0x28c330082243c00a2859ae2,0x29336000983f934c5980c00,0x28c330082263c10a2851aa3,0x2933600098bf134c7900c00,0x28c330081a61c00c2661f18,0x28c330082a61c00a2a59ea0,0x28c330080a61c10a2851ae2,0x660082d307061428287de00,0x28c330080a63c00a2859aa2,0x289b30084a5dc0101ab4601,0x28c330482261c10a2851aa3,0x298320c842c1831450652c6,0x298320c842c183142865e18,0x28c330482261c10a2851ea8,0x660084d307060c30989bf00,0x28c330082263c10a2d41a23,0x28c330082a61c00a2d49a61,0x288f30006257c0045e9c300,0x318260d087000f30989bf00,0x28c211084249c003191a1d8,0x288f30086257841056bd200,0x28d331084261c003311a0de,0x118e60d307000f3098833c0,0x28b330081a5fc0105ee40c0,0x28c330082a65c2086160755,0x28c330082a6583086168354,0x288f3008621fc410569d200,0x288f3008625f841056bc200,0x28c330482265c2096160716,0x118e60d327081360b006138,0x291f2608028f98204fc01f8,0x283f2c02021fb040981bfc0,0x291f2601028f98208f061f8,0x283f1c04021f7080e07bfc0,0x283f1c0c031ff000007bfc0,0x223f1c08031ff000007bfc0,0x22cf431205063073980331e,0x22cf4312050630f0181b31e,0x22cf4312050630b3806331e,0x261f16100700275871381f8,0x268f13108447804c389f01e,0x261f16110700075871381f8,0x268f13108700234c389f01e,0x261f161107000758c03e1f8,0x22cf4302050670f0181b31e,0x219f461404c00787c0c61f8,0x22cf4302050670b3806331e,0x231f0e08040fc03871c1df8,0x261f1611044f805871381f8,0x22cf431204e08373980331e,0x22cf431204e083f0181b31e,0x251f0e10048f8038f001df8,0x22cf431204e083b3806331e,0x251f1e10040f8038f001df8,0x4c1d303e000e383871c1df8,0x23e301d005c118870039df8,0xf1e3e203f8038380001df8,0x23e321d004c118870039df8,0x271e4e10060ec00071c1df8,0xf1e3e38018e38380001df8,0x311e6611070018474fc01f8,0x305e7810470060171ebbe00,0x341e1e1404c01898c039df8,0x303e3c08058130c01e7bfc0,0x303ef00186600f0f7ff8000,0x303e5c1004e1800f9e03fc0,0x313e5c100461800f9e03fc0,0x20fcfc3801e00f0f1e78000,0x243e7c10078030001e7bfc0,0x282f3001821784307738120,0x219fe000c0ce671f3ec6000,0x209f30084257841056bc220,0x223ecc2200788f4fe000cc0,0x223ecc2200788fcc6018cc0,0x238ec3208198e393008701e,0x20bef02081982f1f469c000,0x283e3c28007930c01e78cc0,0x207e781004f1801f3e39c00,0x2a1e3e20063060e00039df8,0x227eb8200630078700ffc00,0x1fde60fc0ce67070e00000,0x28e330003a71c0077ff8000,0x288f3000e247900c5efc000,0x2a1f0e08048f0078f001df8,0x291f2609048f20988f061f8,0x283f1c0c041f8070e07bfc0,0x263f1c10031ff000007bfc0,0x293f1c08041f00b09e03fc0,0x503ce01c7ce00070e07bfc0,0x431dc0383980383871c1df8,0x603dc0260060f0f01e7bfc0,0x407f8003c3c1e01f3e39c00,0x503ce02c7c007070e07bfc0,0x407f800f03c1e01f3effc00,0x447f001703c11f003effc00,0x187df83f0000001f3effc00,0x387ff8000000001f3effc00,0x448f00126138a3cc009f01e,0x4331c03861802313469f01e,0x4331c0386180233047830de,0x441f0011c1b087b801381f8,0x43c1c03e00600b07163ade0,0x4c310c39809883c07818cde,0x448f04126198a3cc21830de,0x40f130278219cc300618cde,0x448f04126198a3cc211c31e,0x481e3021c20f38c071c1df8,0x4331c030e1802313469f01e,0x41e0e02f043007070e39df8,0x508ce03c0098234c389f01e,0x508ce03c0098234c39830de,0x4c301c39809883c07818cde,0x508ce03c0098234ca11c31e,0x501c9833013087e700c61f8,0x28c330084261c807291b0d8,0x501c98330300876730c61f8,0x501ce03c0070275871381f8,0x28c330084261c807283b0d8,0x28c3300842618403613a1f8,0x501cb833013007e700c61f8,0x520c9c3180988373980331e,0x28c330084269c403611a0f8,0x501cb8330300076730c61f8,0x4a611827c60007870039df8,0x28c330084263c10661321a9,0x28c3300842698403613a0f8,0x4981603f003018070e39df8,0x520c9c33821883f0181b31e,0x42e1c031c18007270f381f8,0x50e081f03b80383f7ff8000,0x504ce03c0098234c389f01e,0x52609833000f1887c039df8,0x28c330086261c803603b1d8,0x231fc001c18ef8f80001df8,0x28c330086261c803283b0d8,0x52609837000f18870039df8,0x28c330004a61c80561325b1,0x56009837000f18073039df8,0x28c330006261c807611b1d8,0x511ce03a00700738f001df8,0x541cb038007007c071c1df8,0x28c330004a61c80563321b1,0x28c330006261c807693a0d8,0x660084d307260c60989bf00,0x28c3300862618c03613a1d8,0x28c330086249c803613a1d8,0x518084d31f200c639e83300,0x28c330086249cc03611a1d8,0x28c3300862698c03613a0d8,0x28c331084261c807611a1f8,0x28c330082261c40b2259ea0,0x28c330484261c80561325b1,0x28c330082243c40a6051a63,0x318260d087200f60989bf00,0x28c330082a61c40a6059ee0,0x28c330082a61c40a2259ea0,0x28c330002a61c4096051a61,0x28c231084249c803611a1f8,0x28c231084249cc03611a1d8,0x28c330482261c40b6051ae2,0x28c730084261c80563321b1,0x285330084261c807291b0d8,0x2053300842618c03603b0d8,0x20d330084269c403611a0f8,0x28d331084261c803611a0de,0x28c730484261c80661321a9,0x118e60d307200f6098833c0,0x285331084261c807611b0d8,0x20d331084261c403611a0f8,0x602dc0260060f0a4163ade0,0x28c330482261c10a6051aa3,0x680d302182190c3079e0cde,0x601dc021c180d8b80f381f8,0x601dc027003078e03039df8,0x620d1c380018b373980331e,0x608d073801802f1f5efc000,0x680d702180190c3079e0cde,0x601ce02304306078f039df8,0x601d860cc3c1e0070effc00,0x609dc020c180d8b80f381f8,0x28c730482261c40a6051aa3,0x28c330082a61c50a2541a61,0x418f800363191c63a60401e,0x41e38000db070778a819c20,0x281e660300fff8070e00000,0x406f8003c3c1441b2e19c20,0x403e3009999fc30c6183300,0x418f8000fb191c63a667000,0x40f300de07803c3c679801e,0x460e1c007b67730c9803300,0x478207031bd95c03260401e,0x403e7001999fc30c6183300,0x418e070c18de5f6cb804000,0x580e700078790c3079e0cc0,0x403dc0219980f0f01e7b300,0x413f800c1b61700c9803fc0,0x414f800f03191c03266701e,0x414f800363191c63a60401e,0x540e3030606130c079e0cde,0x443e303019990cc06183fc0,0x413f80039b61700f9e03300,0xfc33de1f863c3c6180000,0x28c330082243c40a2459a62,0x28c330082062c50b2451a20,0x28c330082a61c50a2451a61,0x660082d307161424287ce00,0x28c330082a63c40a2651a28,0x28c330482261c4032451e28,0x318260d047101724287ce00,0x501cf01e3c70003871c1df8,0x601d0e3801803f3f7ff8000,0x13e2f001fe0e38380e38000,0x107ce6133fc000070ec6000,0x43c003c7f9feffff0000000,0x28c330082261830861592e6,0x28c330002a61820961516e4,0x28c330082a61830861592e4,0x28c330002a45c40961516a5,0x28c330002a45c40963512a5,0x87ce6133fc000070ec6000,0x28c330082a47c40863512ac,0x530203118261c00c611b2c6,0x530203518261c10c6113685,0x288f30084249c81047a22e6,0x630103091a27cc00469f01e,0x66011800f83ff8070e39c00,0x6601031304a00363a66701e,0x660100d304881878a819cf8,0x66011810c428031b2eddc20,0x60c1031c0680033c9980cde,0x6c01300198663c3c79e001e,0x530203118247c00c611b2c6,0x207f660300cff8070e00000,0x63010c085c17c030163ade0,0x530203118247c10c61132c6,0x630103091c47c00c469c31e,0x6601071304c01363a66701e,0x63010c085c0fc030163ade0,0x60c1030a1c87300cf800cde,0x50c2031a0286333cf80001e,0x530203180206c330618331e,0x6c000cc6661ec0c0679b300,0x5602071300a78360a06701e,0x6181260c3c0fe0180039df8,0x40cd30067e18c3c36183300,0x28c330083263c5086051aa9,0x530243118267c300618331e,0x50c2131c0286733cf80001e,0x50320c1603070f3079780c0,0x50c203141b07300c79f8000,0x60c003da04660c3ff818000,0x500e0d1603190f306778200,0x403e182c0438636fb8040c0,0x28c330083a63c4086251aa8,0x2983600078c78b6028652c0,0x318260d067101360287de00,0x298320c862c18b10c0652c6,0x28c330483261c5086051ea8,0x570203198066c303618331e,0x5072601098c66c63a60401e,0x2c0d30c66618c0c06183fc0,0x5072181883060f6cb81cc00,0x530203101a07c00c6183fc0,0x630003d805860c336183300,0x28c330003261c40a23516a9,0x2983600060c78b60a8452c6,0x2983600060c78b64a044306,0x318260c067101760a85de00,0x51822190c2316086c0c45a9,0x318260c067100764a05cf00,0x503220d302a11c83387fc00,0x118e60d307101460a84521e,0x28c730403261c40a61512a9,0x2983600060d98c308680f1e,0x503220d282a10c83387fc00,0x6c000cc78666c08c067b300,0x29836000e0d91c60a604c1e,0x29c3640060d98c608600cde,0x660006d30706186088ddc20,0x130ec0c78660c08c0063fc0,0x603018d884d8036fbe04000,0x2983600030cb8528a0441b1,0x2983600038c78728a0450f8,0x660082d307161424a07ce00,0x660003d307160464a05cf00,0x503208d483612c031ff8000,0x670003d185870c036183fc0,0x607018dc04d8136fbe04000,0x4c0c0f386066c0c07ff8000,0x28c330083265c4092741630,0x28c330083263c5086541231,0x28c330083a65c4086549270,0x6c0007c61e3ec0a03964c00,0x661082d307161060a05cf06,0x2983600078cf8b64a0443c0,0x50c203d60307330c79f8000,0x40ce132c04e00f3ff818000,0x481b10098160a88e8069781,0x483310098160a38f807b3c0,0x481b10098122a88e8071789,0x2983600078c78b60a8452c0,0x480f1009a168ac8b8078ec0,0x403f201302c11c83387f0c0,0x481f10098160a88b8859fc0,0x481f10098160a8878059ee0,0x481f10098128a88b8059ee0,0x49832008c0361b638ec5020,0x481f10098168a8878058ee0,0x481f1009a160a88b8858ee0,0x49832008c03e1f67cec6000,0x48c3200a609e4f33e603300,0x530240c1e078cfcc6180cc0,0x48c33008601e4f736603300,0x4833240b00c6531f1e67000,0x49c3200a601e0f33661b300,0x4873200898c6636cb80401e,0x407208d681612c131f78000,0x49830008b91e97e000bbe00,0x130c8cc1f878cccf6180000,0x4b030008787e3ff01e78000,0x48630009398ea79801c01f8,0x48c31008791e8fb08183fc0,0x6c0007c4e61ec0b0079b000,0xfc6cf1e307430c9980000,0x48c320027a994c83e003fc0,0x48631009314aa69881c01a9,0x483310091926a38c816431e,0x2b0340c0e1991cc00783cc0,0x48c330007a194c83601bfc0,0x6180e020bf0060171ebbe00,0x6180e0207f00600f387f0c0,0x6180e020be1060171ebbe00,0x486311091946a39481c10f8,0x483314091946b39c816001e,0x606098243cc098f80039df8,0x486311091946a79481c00f8,0x6060e0213f0038474fc01f8,0x483304091946b39c81e001e,0x6301c001f9e03f3f1e78000,0x485310091946a39481c10f8,0x6300cc207e600f0f7ff8000,0x487310091926a39c816401e,0x487310091966a39c81e001e,0x60c070287d8130001e7bfc0,0x65008c207ce1800f9e03fc0,0x6400b0207f8030301e7bfc0,0x6140e0207e20600f3e7fc00,0x630083c87b9f30006183fc0,0x660007d03f0e1860c0ffc00,0x307f07d80600e0e03effc00,0x66011813043f801f3effc00,0x1f803fc7f83e1f1f0000000,0x660082d3061810602864e06,0x1f0133f980000f0f6183fc0,0x6031300c8247cc00469f01e,0x66011803c03ff8070e39c00,0x6061280e020fb8000f381f8,0x638007c0f9feffff0000000,0x63010c282417c030163ade0,0x466218103fc018070effc00,0x66011820c40f98070effc00,0x603088c89a5fc0005efc000,0x61802628010fe0180039df8,0x660081c0fb3e7860c039c00,0x46621820ff0078070e39c00,0x60c090cc1ae70c00980331e,0x638081c83acf188030c61f8,0x780022c25a60644be002de0,0x60c060da0760030c806331e,0x6c000f019e66c0c079e001e,0x780022c23a60704be002de0,0x603014d304d8136fbe04000,0x780022c23a60644be002de0,0x780021c0fac0781ff039c00,0x780021c27a507047d001fc0,0x660007d0c7300760c0ffc00,0x780029c23a705847b1001f8,0x780023c23a507047e041fc0,0x781022c25a60704be022de0,0x706041c43cc087e030ffc00,0x461f8003c0ce6778f0001f8,0x6300830983992300611b3c0,0x303f03c380e07f7ffe00000,0x21e09e103f300067ce001f8,0x119c99dc3c300078f0001f8,0x1c320bf8018023135efc000,0xc3ca3db85e00080007bfc0,0x1c62c1e1c180c0a00f381f8,0x1d82c1e7003018803039df8,0x11e207e706001f873039c00,0x1fc1fdf87e00f0f1e00000,0x103c98dc66200063a667000,0x13c24ce60219cc00061b31e,0x11b098d8e7000063a60401e,0x1c300fde1986303079e0000,0x3e0067c3c03e1f60c039c00,0x1e6261f0c00e0760c0ffc00,0x266307d0070060070effc00,0x60e081c83a7fc0007ff8000,0x660086203f300760c0ffc00,0x6c000ce06666c0c079e001e,0x10ce03f98018c3c379e0000,0xc3e0ff80186303079e0000,0x601c9803c0ff9867ce00000,0x291b2608028d98214dc01a9,0x29332c080299b0031f9b300,0x291b26080a8d98204dc05a9,0x290f230882878c2067e001e,0x2a334c00191f334ce01b300,0x601c9810c43f8067cec6000,0x407d18303b307867ce00000,0x290f260102879820c0a1cf8,0x2a334c02011f33c0607b300,0x290f260122879824c0a0cf8,0x29332c001a99b003878331e,0x291b26010a8d9821c2c19a9,0x290f230182a79c20c060c1e,0x103dcc278000cccc061bfc0,0x3031cc078006cccc061bfc0,0x603dc0260060cccc061bfc0,0x603dc0078066cccc061b300,0x1660e610fcc000070effc00,0x1661e03038c018070effc00,0xb0c70c87be130001863fc0,0xb0c70e819e1300c1863fc0,0x1661e020f8c078070e39c00,0xb0c70f07b8100301863fc0,0x601d980cc33198070effc00,0x301e41d60381380071c1df8,0x301e21c8c301876030ffc00,0x28e37000387fc73871c0000,0x281e4e06038ff8000001df8,0x131e3e183e70c0c00001df8,0x241f4e06018ff8000001df8,0x281e3e08038ff8000001df8,0x211e2e08030f78008001df8,0x291e3e08038fb8000001df8,0x119d07fb01001f8730c6000,0x119f01d701301f9f00c6000,0x161f01dc0430601830ffc00,0x26631191070018454dc05a9,0x26631191070218464dc05a9,0x263310d107200c43476431e,0x26c313101f00304c1f9b300,0x260f16112700035471180f8,0x265310d10708184347c10f8,0x265311d10700184347c10f8,0xcce23f800668c4ce01b300,0x267214d107200c43476401e,0x266310d107001807c0a1cf8,0x26c313101f00304c878331e,0x266311910f001846c2c19a9,0x263310d187000c13c0e0c1e,0x260f161127000354c81e0f8,0x260f151107000758c81e0f8,0xcce23f800668cc0607b300,0x247314d107001c43e060c1e,0x278304d0470064131e9af00,0x27830590470061161ab3a41,0x27830590470061151cb3a09,0x278305904f0060161aaba01,0x278305904f0060151cb3a01,0x278305904f0060151caba01,0x278304d067086013169bf00,0x259304d0470064131e9af00,0x271305d047006013169be00,0x269305d04700601316bae20,0x20f340d404604ccc6180cde,0x217340d404c01c9cc01cc1e,0x433108f86180e393008701e,0x4c3120f980988343e003fc0,0x433108f86120e393008701e,0x478007f3c30f87183039c00,0x41e121f4c0c067e700001f8,0x436109f1c180c7a701001f8,0x41f120f860e0b373980001e,0x431d0e3e000e3f3f71c0000,0x43e101f4c0c067e700001f8,0x49e101f0c0c18067ce001f8,0x9e181fcc0c00067ce001f8,0x260f16110447805471190f8,0x263310d10459805047640de,0x26631191047180454dc05a9,0x266311910c7180464dc01a9,0x433208f801982f1f469c000,0x433208f801982f3c47800c0,0x433208f80198e393008701e,0x433208f80138e393008701e,0x263304d10459804367e001e,0x266301d10471844347a00f8,0x263304d10459104367e001e,0x40f240e60279cc00679801e,0x247314d104598043676001e,0x40f2c0260278cc03679801e,0x247304d10459804367e001e,0xcce23e386068c4ce01b300,0x247214d104798043676001e,0x41f220f800f8b373980001e,0x431e0e38018e3f3f71c0000,0x43e201f400f067e700001f8,0x42e201f101b01f3f0f38000,0x49e201f000f18067ce001f8,0x25e301d004f180073e39c00,0x25e309d004b18007ce001f8,0xbe207e7063007870039c00,0x25e307d004c180073e39c00,0xfe087fc00f000070e39c00,0x13308bc8fa47c000469c000,0x1780e1ccf83e78000039c00,0x501c1e2339307f9fc000000,0x13e099cf3a0f980000001f8,0xfe1c1de39f000000001df8,0x520c1f259898bf7f8000000,0x50e031e7c00effff0000000,0x607088dc045e401fc6e4000,0x601c8e1c047e403ff038000,0x21b3600084c01c6c9e80cc0,0x290f260906409843c0a1cf8,0x296320c906408354c81e0f8,0x290f230906408c50e060cde,0x290f260926489843c0a0cf8,0x291b26090e429846c2c19a9,0x600c963120b780577700020,0x284f230906608c43c0e0c1e,0x60b090d8849e204f7f80000,0x60b090d8843e204f7f80000,0x260f830300c6536cb80401e,0x260f830303c1500c381cc1e,0x26338c001b194c30e018cde,0x230ec320007e53a33960000,0x26338c021b194c30e000cde,0x260f83028307130c387fc00,0x278383009bc1500c381cc1e,0x20f3b00818790c30679801e,0x20f2f0201e600c0c679801e,0x3cfc0c781e0cccc000331e,0x310e1f0c0361700c9800cde,0x2332cc201878cc8f6198000,0x230ec321801e53a33960000,0x218ec324003e5393c067000,0x20f2f02019983c0f6180cc0,0x20f2b0e801983c33618001e,0x214ec324003e6393c067000,0xfdb0c678790c336180000,0x61c023d8197ebc7c8018000,0x60b084dc843e204f5f80000,0x40f120e198983fcf6180000,0x41b120e318385f9fc004000,0x205f601204600b2b8f81220,0x1bec0e3003e5c9cc604000,0x618081e8c40e7867fe00000,0x287f3808023fe0003effc00,0x307e78100700601f3effc00,0x40ff001e07803f3f7ff8000,0x30fff00000003f3f7ff8000,0x466101e0ff007860c039c00,0x49830008f93e9fe000ffc00,0x78000fc1fb81c03f7ff8000,0x1f018ff1f800003f7ff8000,0x26330c101f004c308783fc0,0xc3e18f8003e5090c667000,0x2cc330007e06c00c79e0cc0,0x21ffe00000fe7f7ffe00000,0x4e030003f8fe7f7ffe00000,0x49830008b11a96e000aba01,0x7fc7fcffbffff000000000,0x64408b26045903c05ee40c0,0x60e090ec0486385b6f20020,0x60b090ec04861c5f5f04000,0x608c962c04a823577701020,0x608c932c0498236f3e84000,0x6c010c26001ecc8f619b300,0x6c010326006653a3396001e,0x6c0107260046c3b319e001e,0x6c010726004653a3396401e,0x28b33008845910c056e40c6,0x60b014ec84863c4f5f00000,0x28b330088459108358fcc00,0x21b3601080a6636cb80401e,0x20db3008445306316b70201,0x630cc321841ec0336183300,0x601c4e2e047107007ff8000,0x60b090ec04461c5f5f04000,0x28b33008841f10c358e4c00,0x293360018498234f79800c0,0x6180e020e700601c1ee3cc0,0x6180e020b70060161aaba01,0x60c0b0207d8033f31863300,0x60309c261c608cfc0000cde,0x28b330081c3903d0587cc00,0x23c3c0007998f0b3001b300,0x2333c00199865cac210001e,0x28cf3008641ec0c36183300,0x513088e27c61805c79000c0,0x646098203cf180073e39c00,0x63f80c363191c60a01cc00,0x287330081c5903c058fcc00,0x28cf30c06078cccf6180000,0x13cdc0e66000f0f0000331e,0x107e5e203cc19807ce00000,0x24c230c0607fcc036180000,0x1330c3c79e66c0c00003300,0x4ccb0d1e3990000618001e,0x14ccf0d9e5980000618001e,0x33cc3c79e66c0c00003300,0x11b097131f000063a60401e,0x1c30c3c67866c0c06183300,0x15c0ec1a64060003860331e,0x60c033f01998f0f30003300,0x107c87dcc4c00067cec6000,0x430dc3187866303079e0000,0x78003e09c18f07c00001df8,0xbe07e163b8f00000001df8,0xe3ce3c3f8fe7070e000000,0x99c1fdf03f018070e00000,0x730b0e7801e3c330000000]

private def L15 : List ℕ := [0x1438460083d07fe0000f1e7bfc0,0xa0fe7808010ffc0001f3effc00,0x1107e0013c0f821ff0001e7bfc0,0x141c4c0101e03980c7c771c1df8,0x7f83fc3fc7f9feffff0000000,0x987e3c100207e00f0f01e7bfc0,0x10784c0103fe00600f0f1e7bfc0,0x1e000f80f800f83e1f1f3effc00,0x9f8603d003c00e00f0f1e7bfc0,0x1438460103d07ce1800f1e7bfc0,0x81fff000001f87e3f3f7ff8000,0x987e3c10038001ef0f01e7bfc0,0x13e060000fc1f87e3f3f7ff8000,0x181c270201f003f1f8070e39df8,0xc0fcf81002706001f1f3effc00,0x10f838039c0c001e0f0f1e7bfc0,0x11e070000fc1f87e3f3f7ff8000,0x8c7d9c2003c001e0f70e07bfc0,0x13c021c39c0c001e0f0f1e7bfc0,0x178040e0f006398e070771c1df8,0x14079c03c007801ef0f01e7bfc0,0x18381e0203fc00e00f0f1e7bfc0,0x1807b8021c0c03e1f00f1e7bfc0,0x1f0007807800f83e1f1f3effc00,0x1063f000f019c670070771c1df8,0x1407d8021c0c03e1f00f1e7bfc0,0x18f038038000f83e1f1f3effc00,0x180fb003001f07c01f1f3effc00,0x1f80003c03c079e0f0f01e7bfc0,0x1c079c01c03801e0f0f01e7bfc0,0x14c0400d191307000728a8440f8,0x1063f0003e19c670c7c70001df8,0x1580403030e6001e53a32103300,0x100ff000f81f07c01f1f3effc00,0x110fe001781f043e001f3effc00,0xc0fcf81003801c01f1f3effc00,0x8c7d9c2000f831f8f00007bfc0,0x1270600087c8fa3fe0003effc00,0x18c021c09c107fe0000f1e7bfc0,0x101fe001f03e007e3f3f7ff8000,0x14c0401d181307000728a0441f8,0x198003c1303e00600f0f1e7bfc0,0xc1fff000000007e3f3f7ff8000,0x18c0103c83dc7ce00070e07bfc0,0x10f03803e003003e1f1f3effc00,0x1980031d01f83980383871c1df8,0x11e010e131f9c000070771c1df8,0x11e070003c01f87e3f3f1e78000,0x13c0201e7800c0f078070e39df8,0x1980203d03e60060f0f01e7bfc0,0x18701c0207f801c01f1f3effc00,0x1e00043c23d381e08ff0007bfc0,0x11e010e33019c00e070771c1df8,0x13c021839800c00e0778f039df8,0x1e0000fc0fde07803f3f7ff8000,0x178043000cc0781ef0f01e7b300,0x30f987df83f0000001f3effc00,0x11e0500231f80070070771c1df8,0x7e030ff0fc000003f3f7ff8000,0x13c001e3980cc00e0760c039df8,0x18e0101c81de3c70003871c1df8,0x1f0001e007c0fbc1e01f3e39c00,0x7c0463f8003801e0f70e07bfc0,0x181c0f01c039c18007070e39df8,0x18e0101d803e0070073871c1df8,0x1f00007c07cf03c1e01f3effc00,0x33c381e7800c30180070e39df8,0xa43e4e080143e704047f001df8,0x181c201d01f801803f3f7ff8000,0x180381e2180cc0fe7f67ce00000,0xa3c641c2013c60e80e03039df8,0x1c60081c41c9c38f380071c1df8,0xa43e4e010143e7040c07039df8,0x1cc001e098103fc018070e39df8,0x93c641d2030c0c087f80039df8,0x1cc0101c81d304c01878f039df8,0x978603d403181810c031e7bfc0,0x1c60081c41e1c20f38c071c1df8,0x93c641d2030c0c107e03039df8,0x9cc611d0824c60047274fc01f8,0x978603c403183810c031e7bfc0,0x93c641c2030c1c107e03039df8,0x13c041c203fc001e0f70e07bfc0,0xc07e03dc03801e0f0f01e7bfc0,0x99c621d1023c6008747f001df8,0xb38603c600f831f8f00007bfc0,0x978603d002786000f8f007bfc0,0xa07e3c0c0187fe000001e7bfc0,0x978623d002386000f8f007bfc0,0xa07c7c080187fe000001e7bfc0,0x3f8463e1c3c001e0f00007bfc0,0x9f8483d00338300000f1e7bfc0,0x99c621d103800708747f001df8,0x983e1e12038000e78e03039df8,0x9cc611d0838013047274fc01f8,0x87c681d4026007138c00e39df8,0x18c0218087d0ffc0001f3effc00,0x8f8603c802c04e1800f1e7bfc0,0x18c0218087e0ff00601f3effc00,0x93c641d2027043087f80039df8,0x978603d402e04610c031e7bfc0,0x93c641d2027043107e03039df8,0xb38603c603c001e0f70e07bfc0,0x8f8603d002e04610f001e7bfc0,0x8f8643d002604610f001e7bfc0,0x18e038038001f87e3f3f7ff8000,0x3f8463f800f801e0f00007bfc0,0xa07e5c0803001e08f8f007bfc0,0xa3c641ca034020e78e03039df8,0xa43e4e09032027087c07039df8,0xa07e3c0c03801e00f331e7b300,0x9981c3d03e78000c0c01e7bfc0,0xb30381e01c0c301801f3effc00,0xc07cfc1001f861e00001e7bfc0,0x9981c3e03e60060c0c01e7bfc0,0x7e067018e00380e073871c1df8,0x181c2c01c0203980c7c771c1df8,0x1a18230070087a1ff0001e7bfc0,0x1838260280207ce1800f1e7bfc0,0xf807c003807003e1f1f3effc00,0x738583e1c0c0301800f1e7bfc0,0x919d33240078267cc00061b31e,0x919d33240078660cc03061b31e,0x833d662800f04c007070ec61f8,0x3f003fc3fc7f83e1f1f0000000,0x919d33240078466cc0f061b300,0xb41c4f2103182184c43f800cde,0xb41c4f2103182184cc07818cde,0xb41c4f2103182194083e060cde,0x8d1d932043c0046134c389f01e,0x983f0e03006398ef8f80001df8,0x919d330400f8660cc03061b31e,0x7e04ce33001c07007070e39df8,0xa83c7e20036007138000e39df8,0xb41c4f210059a787c43980001e,0x1e3b3e3f000380e38380001df8,0x1f80fc01fc3f8fe0f0f1e00000,0x87c131dc039c000c7c70001df8,0x8c3a7838000c3f1f8000039df8,0x87c501cc039c180c7c70001df8,0x833d662800c3c0e6060c0c61f8,0x983f0e0301e078038380e39df8,0x919d33240161a670cc0618331e,0xc3c087c81dc07c0001f3e39c00,0x124c600091c93a8f98004fc01f8,0x87c631d0021c600c7c70001df8,0x1238600083cc7b1ff000007bfc0,0x119c401cf01e3f8e000071c1df8,0x121c600091cc3a8f3800f001df8,0x1258610083c87a1fb040981bfc0,0x1f87300cc187e1e00001e7bfc0,0x124c608091ca3a8f98208f061f8,0x3f019e187f0f800001f3e39c00,0x10f8403f800f831f8f00007bfc0,0x1826380208cc0347134c389f01e,0x1a06230280c98660cc03679b31e,0x1a06230280c98467c00c679b31e,0x7f0387f87c00000001f3effc00,0x181c380211cc030f4738f001df8,0x181c380241c6018f07c071c1df8,0xe0fff80000000001f1f3effc00,0x1826380260011b47134c389f01e,0x10cc3803860c008e27474fc01f8,0x10d838038c0c001e4c0f981bfc0,0x188c218380043af0f8870039df8,0x10f03803e003002e0f171ebbe00,0x188c218380043af1e0073039df8,0x1a0c260218103c0e6067cec61f8,0x103c26027810c73060070e39df8,0x182c380260013b0f275871381f8,0x10cc38030e0c008e27474fc01f8,0x1803b8023808c2f0f8870039df8,0x103c380211cc030f4738f001df8,0x1803b8023808c2f1e0073039df8,0x11987000c304789e8343e003fc0,0x188638021c0419667373980331e,0x11987000c304799883c0601bfc0,0x1803a6029820c40f8078f039df8,0x11867000f0071926231318e701e,0x103c7000c6183d0e60e03039df8,0x1186700033071926e393008701e,0x11e070003301783e2f1f469c000,0x129823027c30001f0f001e7bfc0,0x1a0627024c101e60cc03679b31e,0x12602c03f00180600f0f1e7bfc0,0x10b838031c0c001e4f0f9e03fc0,0x83ffe000003f8fe7f7ffe00000,0x1f00078007c0f83e1f1f3effc00,0x13c060001fc3f8fe7f7ffe00000,0x184c1c0211f8013047274fc01f8,0x18581c0203f801600f4c981bfc0,0x184c1c0211f8013047278f061f8,0x13c0606019c338ce671f3ec6000,0x181c130241e60271f8000e39df8,0x161847000f107e18f0031e78cc0,0x16304e001e00fc30071f3e39c00,0x181c1c0211f800f08747f001df8,0x160641c0c31c1c863070f800cde,0x160641c0c31c1d8030707818cde,0x178041c0c304789e8343e003fc0,0x178041c0c304799883c0601bfc0,0x17804070f0071926231318e701e,0x160c4380c6183d0e60e03039df8,0x10785c000f3981800f0f1e78cc0,0x10785c000f1f81860f0f1860cc0,0x1618470303101a07c0301e7bfc0,0x181c170241e60071f8000e39df8,0x18039e02982c000e1878f039df8,0x107c7000c6183d0e60e00039df8,0x181c1c0211f8013047274fc01f8,0x1898130203e604610fc01e7bfc0,0x11387000c304789e8343e003fc0,0x111c7000f006394e072731c01f8,0x113c4603060f04c180070e39df8,0x1898130203ee04610f001e7bfc0,0x1980130203ee04600f301e7bfc0,0x18781c0203f400e00f8f007bfc0,0x1e000e001fc3f8fe7f7ffe00000,0x1938160203f000e1800f1e7bfc0,0x14c040310c1307001c6026e0c1e,0x14c0406118130f0218608cc19a9,0x158040c130061e06c08c6063fc0,0x18c0206091d13f3000474fc01f8,0x198023000fc1ffe00f0f1e78000,0xff87fc7fcffbffff000000000,0x126060108c094223c0046858ea6,0x126060108c094263c1046850a8e,0x126060108c094223c1046850ea6,0x14c04071181307001c6086e4c1e,0x126060108c094a61c0044a50a65,0x126060108c094a6141044a50ae4,0x14c04071181307001c70a660c1e,0x126060108c094a63c1046850aa5,0x14c0400d0b1127000b60307c1c0,0x1260601084494261c0056858ea4,0x12c0602018d284c00b6b2e25220,0x14c0403104d21f001c4360e3c00,0x126060108c494263c0046850a8e,0x1260601084494223c0046850eac,0x126060148c094261c0056850a65,0x126060148c094261c0056a58aa4,0x126060148c094261c1046850a65,0x126060148c094261c1046850eac,0x126060148c09426141044a50ae4,0x1241e020980a82c18308d0252e6,0x1260e0108c094261c1046850eac,0x14c0401d1a1307000b68a81d2e0,0x1260e0108c094a61c1046850aa5,0x1980230102e058603b277738120,0x126060108c094a25c0044a50a65,0x198020c120e218188f4fe003fc0,0x198020c120e600188fcc601bfc0,0x1980203108e09980e39318e701e,0x1980230108e098182f1f5efc000,0x186020c180e8181930c01e7bfc0,0x1b00260007c0f8ce6767cec6000,0x14c0401d1a1327000b68a81c2e0,0x126060148c094225c1046850a65,0x1007a34130f80038d3a31907000,0x18c0218085e0bf0060171ebbe00,0x18c0206091e23f0018474f061f8,0x18c0218085e07f0060171ebbe00,0x10c1e021181287000b682824e26,0x18302060a1e43cc018f80039df8,0x186024c0c3e07f8030001e7bfc0,0x126060208c093263c10871301a9,0x1260602085091a61c00c70390d8,0x1260601084894a61c0064a50a61,0x12c06040980278c7837098033c0,0x1260601084c94223c0066850e28,0x126060148c894261c0066d48271,0x126060208c493263c00871301a9,0x126060308c091a61c00c71191d8,0x126060148c894263c0066d48231,0x1220e01084894261c0074a50a60,0x1301c0c06301fb194c338780000,0x1805919094131f000c6fa604300,0x14c0402d181327080b60a05e1e0,0x14c0402d181327080b60b01e1e0,0x1181e0403325003edcac071c000,0x126060188c094263c10669502a9,0x148c401d3016063007a03fc1c00,0x1481c071301606061cc03f83c00,0xa26660084126700210b7988886,0xa26660084126700210b7b88884,0x1260601c8c094263c10669502a8,0xa26460484126f02204a7980885,0xa2c66008112c60222546719032,0xa2c66008110cf0022546719032,0xa2c66008112cf0222546511033,0xa2c66008110cf0222546519032,0xa2c66008112ce0222546711032,0xa2c660080d2c70024536920c38,0xa2c66000152c70021546511071,0xa2c66008150cf0022546719030,0xa2c66008150cf0222546519030,0xa2c66008152ce0222546711030,0xa2c62048112c70023556511038,0xa38660083138700032c6e38218,0x828e6008112c60222546711038,0xa2ce6048112c70022546511033,0xa2ce6048112c70022546511431,0xa2c66008112cf0222167111033,0xa2c66008152c70022566709038,0xa2c66008152c60222167319030,0xa28e6008112c70022177111438,0xa2ce6048112c70022167111033,0xa2ce6048112c70022167111431,0x1818243093141e780043f800cde,0x198020e03e063ff007070001df8,0x18302260c6103df000870039df8,0x18180c31903980188343f800cde,0x18060f01843861802313469f01e,0x19800331073861802313469f01e,0x1b000780663cc00e07070effc00,0x18300a61c037003007870039df8,0x18c00861183c003060070e39df8,0xa2c42048110cf0022177519020,0x1e00048c28d26138a3cc009f01e,0x1e00048c24d26138a3cc009f01e,0x1e00041c31d1c1f0c7f80001df8,0x1e00041c29d1c1b087b801381f8,0x1e00051c21d3c17087b88001df8,0x1998c3cc3df87e000001e7b300,0x87c13e101f9c000c7c70001df8,0x307943dbc2f800100001e7bfc0,0x3879c3dfc3f800000001e7bfc0,0x86610bd08fe00202f1f469c000,0x9861c8d08e66020c090469f01e,0x8cc161d01e3c4019860c039df8,0x99811cd20f860008343980331e,0xb30187c07cfc30180070e39c00,0x71878004f041a184c43f800cde,0x71878004f041a184cc07818cde,0x71878004f041a194083e060cde,0x7c0660193011846134c389f01e,0x730618181c8c2309887c039df8,0x4f06180e6103cce00070ec61f8,0x4f06181e01038ce18070ec61f8,0x73078003e043a3098870039df8,0xf8033e031c0380ef8f80001df8,0x71871004f041a184c43f800cde,0x71871004f041a184cc07818cde,0x71871004f041a194083e060cde,0x730638181c8c23098870039df8,0x730638181c8c23180073039df8,0x76067018e00380f000771c1df8,0x71861c1c3041906c0f0181b31e,0x7c0648181c2c0b038074f381f8,0x7c0644193011846134c389f01e,0x4f0698061e0c30f98000039df8,0x76074003e00387138c00e39df8,0x730720019c8c00e8787c0c61f8,0x5e07000ce003f80070771c1df8,0x4f864c133101e60cc03061b31e,0x4f864c133101c67c00c061b31e,0x8c1a18e1800c0f65778a801020,0xb01b9821800c3010478a819cf8,0x8c621b2180098de5f63a604000,0x86610be08f801802f1f469c000,0xb06398218009b011063a66701e,0x86610be08f801802f3c47800c0,0x807a632440303d95c03261cc00,0x99812ce20e066008343806331e,0x9981c2e02e60060c084163ade0,0x9861c8e08e60038c090469f01e,0x86610be04f801802f1f469c000,0x81e12ce10f80098b373980001e,0xb30381c07c3c301801f3e39c00,0x98c1c1e09e60070c0a00f381f8,0xb06380e04c303011063a66701e,0x99811ce20e266008343980331e,0xb06398214001b011063a66701e,0xb30187e01ccc30180070effc00,0xb1825c260001b07430c980331e,0xb062472600303c15003261cc1e,0xe6030cc0cd806003c3c79e001e,0x661f0c003d806003c3c79e0cc0,0x83e26c260021b67730c980001e,0x1d8000cc3c2600660f0f1e7b300,0x1c180631832263074330e000cde,0x1c06018d80e09bc1500f3e67000,0x1c060781e02880c65303266701e,0x1c06060de02880c65360a06701e,0x1c018661e02820f054608819cf8,0x1c180631832203074330e060cde,0x1f00078018c29b191c03266701e,0x1f00060c03c26361700c981bfc0,0x1f0006601e02a30707608819cf8,0x181c2c00f0063ff007070001df8,0x178040cc3300781ef0f0061b300,0x9cc1e1e01f300300060c039df8,0x8e6170e80e980193c006180cde,0x1811ac0184260018cc9c469f01e,0x1f00007c18c29b191c63a667000,0x1a18230070085a17f004163ade0,0x1a06230070091a27cc00469f01e,0x1a06230064091a47cc00469f01e,0x1a18230061085a17f000163ade0,0x1a06230064091a27cc00469f01e,0x1a60203047089a47cc00469f01e,0x961a8cf030e06600c03618331e,0x1a06230064089a47cc00469f01e,0x1a3026006600f83ff8070e39c00,0x1a0c238058083a0f78803039df8,0x1a06224070091a47cc10469f01e,0x1a06224070091a27cc00469f01e,0x1a0c228070083a4fb8000f381f8,0x983b01f0e180180c0c071c1df8,0x1e67c003301783e2313469c000,0x61e4cc3031804808343f800cde,0x61e4cc30318048083c07818cde,0x6664c33301804202313469f01e,0x6664f03031804202313469f01e,0x66670c033101a073cc06180cde,0x66670c033101e003cc36180cde,0x7987030cc0418868343998331e,0x19e43c0c3266660c0c00618cde,0x19e43c1c3266060c0c00618cde,0x19e7c001f0598e68343980001e,0x81fb8e270003b8fc73871c0000,0x61e4cc2131804808343f800cde,0xcf01e618630c00e07070effc00,0x107c4c0231e1c78007070001df8,0x1059c130cc19e4f88343980001e,0x1318420e433181064373980331e,0x1318420e43318106c0f0181b31e,0x1318420e4331810643b3806331e,0x1318420e43318106c0b3187b300,0x13c0408e133c00981c23269f01e,0x10c3c86360033c0e6060c0c61f8,0x13c0408e133c00981c2361830de,0x1318420e432382184c43f800cde,0x1318420e432382184cc07818cde,0x1318420e133181064373980331e,0x1318420e13318106c0f0181b31e,0x1318420e5031810643b3806331e,0x10f0401e860f070e60183039df8,0x1318420e503182194083e060cde,0x13c0408e073c00981c23269f01e,0x1330401e263302309887c039df8,0x73067818600c30180070e39df8,0x1780401c3e07c1f0c7c70001df8,0x10f0486201df04ce00070ec61f8,0x10f0580201df00ce18070ec61f8,0x11e050020e3e000e38380e39df8,0x10784c03030f87803c031860cde,0x11e0501e0e26060038380e39df8,0x1303c0e270303b81c03871c1df8,0x10f8480f030f83873c001860cde,0x10f8480f030f87803c031860cde,0x703a61e1e0003c1e0183039df8,0xe064c3000de078030301e7bfc0,0xf0066001e003bc1e0183039df8,0x703c61e1800c3c1e0183039df8,0x73c6181860c030180070e39df8,0xe060c3c0cde078030301e7b300,0xfc07e07e0e3b8fc7000001df8,0x43c261fe000003e1f78f039c00,0xc30261de000c03e1f78f039c00,0xbc03e021800c00e0778f039df8,0x2079c313c3e000033331e7b300,0xc03f8007800c0ce671f3ec6000,0xa01dc003c3e001833331e7b300,0xc3849c1601c041e000f1e7bfc0,0xc03d8607803c0ce671f3e00000,0x183c061f800f003e1f183039c00,0xde03c0101c1c180070771c1df8,0x9839c1d3039c000c0c071c1df8,0x983d01e3021c600c0c071c1df8,0xacc486218103c0f8060c039df8,0x983d01e3019c780000071c1df8,0x20f887c9e1c3f000078f039c00,0x20f981d981c3b001878f039c00,0x20f887e860c3f006078f039c00,0x51984cc43c863e1c0001e7b300,0x433899d81f003c0181f3ec6000,0x3f81fcfc1f87e00f0f1e00000,0x863cce30001f87ec7c771c0000,0x18038ce33001f87ec7c771c0000,0x4c3ce6201d304ce0060c0c61f8,0x666470f030982073c006180cde,0xa2666008412e602221a5b14045,0xa306600821307001423383f0d8,0xa306600821307001407b03f0d8,0xa6600fc0cde1e063c3c6180000,0x1980104d3038184848341fba200,0xa30660082130f021226b036178,0xa30660082030b021326b036132,0xa30660082030b021326b036138,0xa606c0004c61e064cb01983f00,0xa306600825307001207b03e530,0xa306604821307021226b036171,0x1460104d30f800480fb319a2200,0xa30e604821307001226b036133,0xa30e604821307001226b036171,0xa60640c8416060624b019a221e,0xa30e604821307001226b036178,0xa306604821307021206b036d22,0xa306600821317041125b02e1b1,0x461cc0d3038004e0cb019a22c0,0xa306600825317041024b02e5b1,0xa4c6c0008c4dc469478c039020,0xa306604821317041024b02e171,0xa2366008412b61021555d44209,0xa30e604821317041024b026171,0xa30e604821317041024b0261f8,0x461cc0d3138204648b011833c0,0xa466c0008c57c26ac5ca11c000,0xa21c61084123e1820535744300,0xa21c6108412be1820535745200,0x84e6c0008c4fc668c6cc098000,0x823e61084129e1820535744300,0x823e61084129e1820535745200,0x823e61084105f1820534745200,0xa3066008212170015292c6da11,0xa3066008252170014292e6da10,0x1980104d21381850502c377c100,0xc604c0d04380056502c3764106,0x1460104d31f82050532b3144120,0xa30660082521f0614282865614,0xa306604821317041428286d255,0xa306604821317061428286d254,0xa30e6008213170414292865255,0xa30e6048213170414282865256,0xa30e6048213170415282865215,0xa4c6c0008c5dc4694788039020,0xa3066008153070218263076581,0xa30660081530f0018263276181,0x1460103d30f800604f333983000,0xa30660081d227081823305f0c0,0xa60640c83160606304c3983cc0,0xa30660080d30702142a2c75608,0xa32660080d307000c27305e1c0,0xa32621080d307001c27305e0c0,0xa306600811307081823305f0c6,0xa30660482930702142a2c7d240,0xa306604809307041428286da51,0xa60640c8116060e28503164d18,0xa306604809307061428286da50,0xa306600811327001823385e0c6,0x84e6c0008c5fc668c6c8098000,0xa2666008492e602201a5b14045,0xa2666008492ef02201a5914405,0xa3066048093170214282c6521a,0xa30e6008093170015292c65211,0x461cc0d31380056502c3144106,0xa30e6048093170015282c65218,0xa2662048492e700201b5914406,0xa41e43088141e1850a0a160fc0,0x427a60f83018187334c7980000,0xa30660082930f02142ca464a0d,0x1088108d24381818308c46fb000,0xa34662084130700073086a1cf8,0xa34662084130700073486a0cf8,0xa34662085130700033486a0cf8,0xa3424308513070003308e81cd8,0xa30660082932e0a1060b216925,0xa30660082922e0c1060b406521,0xa306604829327081160b01e92c,0xa0de5802110dec0849806ddc20,0xa0f65802050f6c081980cf5409,0xa07e58024107ec0908c067cf00,0xa31e43024131e1890e0066431e,0xa0de5800110dec004980eddc20,0x8b36861202830c0e69802c45a9,0x8b1e861202818c1e0140ec50f8,0x8bc680d2028c0c154800e19cf8,0x88de9812128c0071b84c0ddc20,0x8b36861206830c1e0180cc45a9,0x887e981242818198c50067fc00,0x88de9812128c007834430ddc20,0x899e83130281861b040066331e,0x899e830102818e1b00c866331e,0x8a2e861202830c1e0180cc45a9,0x8b6680d242b00195c80061cc1e,0x88de9812128c0071780c0ddc20,0x8bc680d2128c0c154800619cf8,0x167d0ce83061f80300f6183300,0x8b1e851202818c1638430c50f8,0x8b9e131202818e1f00c060331e,0x887e941202818390f90c07fc00,0x8b9c131202a1861f00c060331e,0x9a362610822360091384dc05a9,0x985e2c101382096b0709622de0,0x9a362610838008c91384dc05a9,0x9a1e2610838008e943847c10f8,0x9a362610838088c98384dc05a9,0x9a362610878008c98314dc01a9,0x9a1e26109380086943847c00f8,0x9a362610878008c91384dc01a9,0x9a1e2310c380086902c476031e,0x9a1e26109380086943847a00f8,0x9a1e26109380086943447c00f8,0x9a362610862360098384dc01a9,0x9a362610878088c98384dc01a9,0x9a1e231043880868c2c476431e,0x9a1e2310c3880868c2c67e001e,0x9a362610862360098314dc01a9,0x9a1e26109221e00943847a00f8,0x922e2610838008c98314dc01a9,0x9a1e23004221e208c2c476431e,0x991e231103800461cc026e701e,0x887e980242819398c50067fc00,0x88de9802128c10f834430ddc20,0x9aa620d083820b0832371190f8,0x899e830302819e1b040066331e,0x98a620d083820b0832371380f8,0x989e231083880868c2c67e001e,0x9aa621d083800b0832371190f8,0x88de9802128c10f876030ddc20,0x989e271083800868c2c47e001e,0x98a621d083800b0832371380f8,0x899e830302819e1f00c066331e,0x92a621d083800b0832771180f8,0x909e271083800868c3c47e001e,0x8b6680c242a81199c03c01cc1e,0x9a9c271083880868c2c476401e,0x989c271083880868c2c47e001e,0x9a9c071083880868c2c676001e,0x9a1c07108229e008c3c676001e,0x8b9e930202819e1b00c060331e,0x817eb014020e047231c5efc000,0x817eb014420e047230c5efc000,0x843e8c1402600170bc06122de0,0x839e831402381078370980331e,0x839e931402181078370980331e,0x929e27108221e008c3c476001e,0xcfd1e26000fc0f9860c039c00,0x929e07108221e008c3c676001e,0x347c4ce23301a60704ce01b300,0x9a9c07108229e008c2c676001e,0x985e29110380016b0c41782de0,0x8b368612027020be0180cc45a9,0x8bc680d20270229c4033019cf8,0x8b1e86121270207e01806c50f8,0x8b368612067020de0180cc45a9,0x8b1e83124270207e00c066431e,0x887e981242462078c60067cf00,0x88de98121241a31836030dd026,0x899e83130258207b00c07e001e,0x899e83110258207b00c866331e,0x8b1e86101270207e0180ec50f8,0x8b1e83104270207e00c266431e,0x887e981042462078c60267cf00,0x8b1e83124270207e010066431e,0x887e981042462078c50267fc00,0x899e83110258207b040866331e,0x8b1e86101270207e0140ec50f8,0x8b1e86121270207c41806c50f8,0x8b368612067020dc1180cc45a9,0x8b1e83124270207d00c066431e,0x887e981242462079060067cf00,0x8b368602067020be0180cc45a9,0x8b1e83024270227e00c066431e,0x887e980242462278c60067cf00,0x899e83010258287b00c866331e,0x8e668c100e61a18cf336183300,0x899e13120258206f3cc000331e,0x8b1e07120270206d39c006701e,0x8b1e83024270227d00c066701e,0x8b1e8602127020fc41806c50f8,0x899e83030258287c00c078331e,0x899e13120258086f3cc000331e,0x899e83110238207b00c866331e,0x887e9812424e2078c50067fc00,0x88de98121243a31834430ddc20,0x899e83130278207b040066331e,0x88de98121243a31876030ddc20,0x1166240e70d06786300c6183fc0,0x8b6604d202462a19c03c01cc1e,0x8b1e831202702275380386701e,0x8b368612067020d668130c45a9,0x8b1e831242702076390186431e,0x887e981242462070f90c07cf00,0x8bc680d2127023154800619cf8,0x8ae684d202462c18c03c01cc1e,0x839e93120258207b04c860331e,0x8ae684d202462a18c03c01cc1e,0x167d0ce70107f80300f6183300,0x8b9e13120258287f00c060331e,0x899e831302582074380198331e,0x8b9c93120278207b00c060331e,0x839c93120278207b04c060331e,0x839e13120258206f3cc000331e,0x8b9c13120278207f00c060331e,0x8b6680d2424e2c15c80061cc1e,0x1341a1c38c041a184cf0181b31e,0x887e941202462070f90c07fc00,0x88de91120241a311b84c0ddc20,0x899e9012025820733c0186331e,0x8b1e85120270207638430c50f8,0x887c9412024e2070f90c07fc00,0x10c3a98278003ccf801830c61f8,0x1161a4c23c101a670cc0186331e,0x10c3a98278003bcf980000c61f8,0x1161a4c27c101be70c00186331e,0x131c201f81c1c381c03f7ff8000,0x847f0c0c01c1d800c4c601bfc0,0x919f30043119e60c0031e7b300,0x833f60086033cc0071f3ec6000,0x8bc580e20031aa8f88308010f8,0x8b1d832200360a7e01c260401e,0x887d9822003603f8c50261cc00,0x9c1f0c0131c1d800c4c601bfc0,0x859fc00130599e08fcc001b300,0x89e5b0200c7827933c0186001e,0x88dd98221031a37876030c5020,0x8bc580e21031aa9e00330010f8,0x8b1d832240078a7831cc067000,0x8b1d832240360a7e01c060401e,0x887d9822403603f8c50061cc00,0x8b1d83224007aa7930cc067000,0xc19cf01031e060630301e7b300,0x88dd11220031a37876030c5020,0x88ad9822003c23d98600c31409,0x8e35862080cc38b260041c05a9,0x8ec580e080c19a9380441190f8,0x8aa581e20031af1e00330010f8,0x88bd91220031a37836030c5020,0x8a9d872200362c7e00c260401e,0x88fd9422003621f8c60261cc00,0x88fd1422003621f9c60061cc00,0x11fb30c3cd1e660c00f1860000,0x8ec580e090c1ba9380041180f8,0x8e35862084cc38b260041c01a9,0x8ec580e090c19a9380441180f8,0x8e1d8320c0c6127231041e001e,0x82f5e02080cc0aa3e464d00409,0x8e1d830040ce3a72300416401e,0x8e1d852080cc387230441c10f8,0x8e1d852080cc387230449c00f8,0x8e1d052080cc387270049c00f8,0xa31c472800364398063a60401e,0x8e3d852080cc387230041c10f8,0x8a9d872080c63872300616001e,0x8a3d852080cc387230049c00f8,0x889d872080c6387230061e001e,0x869d872080c63872310416401e,0x849d872080c6387231041e001e,0x829d872080c63872310616001e,0x8e3d052080cc387270041c00f8,0x8a9d072080c63873300616001e,0x8c9d872080ce387230041e001e,0x8e9d072080ce3873300416001e,0x827d442080c609e3f436780000,0x80bde12080cc0b63b434720020,0x80fdc42080c609e2f436780000,0xa51e430942584810ca380630de,0x1119a302b0c987e00c03186331e,0x1107c7000f167f9830036180cc0,0x1123600126098a8d98004dc01a9,0x1246400e4c146660034ce01bfc0,0x10cc3803860c008c6146c2c19a9,0x10c1b80380cc00a8385471190f8,0x10cc3803860c00862407c0a0cf8,0x10c61843830c8086234347640de,0x10cc3803860c088c6046c0899a9,0x10cc3803860c088c6146c0c19a9,0x10f03803e003002c0d161caba01,0x10f03803e003002c0d161aaba01,0x10f03803e003002c0d151cb3601,0x1103e081160cc20f58208f061f8,0x10c61843830c80866043c0e4c1e,0x1198300f0cd801188cc0667b300,0x10f03803e003082c0e151ab3a01,0x10f03803e003082c0d151cb3a01,0x10f03803610300260f13169bf00,0x10f038036043002c0d161caba01,0x130c21839804c20780540e19cf8,0x1306218398046027805c261cc1e,0x104e3803870c00866053c064c1e,0x10c23803e10300260b1316bbe00,0x10d23803610300260f1316bae00,0x1031a60260d307c0071828c50f8,0x1031a60278103f06601828c50f8,0x130c21839044c20d80780c315a9,0x1031a60251101f06601828c50f8,0x10c1a07263101c3f8060a07fc00,0x101e27023c10679830300618cde,0x11236081260c8a8d9820c0c19a9,0x101e07023c08659930030618cde,0x1121e081260ca2879820c0a1cf8,0x130621c38c046207c03c0618cde,0x1123608126088a8d9820c2c19a9,0x1301a073830418a1801fc07fc00,0x112c608120c83aa98320c81e0f8,0x112c608120cc1ab18320a901cf8,0x1121e081230c62878c20a1070de,0x112c608120cc1ab10720a901cf8,0x11236081244cc28d9821c0c19a9,0x1121e081250cc2879420c0c1cf8,0x1308a1839804c20d80780c315a9,0x1211c60213111c99804c39830de,0x11236085260cc28d9821c0899a9,0x1121e0c1230c62878c30c080f1e,0x1121e081260ca287982087260f8,0x1121e081230c82878c20878331e,0x1121e0c1230c62a79c20c060c1e,0x112a608120cc3aa98320c01e0f8,0x1121e081070c62871c20a70701e,0x1241c0c213141c983073980331e,0x112c609120cc1ab18324a900cf8,0x10661c02c32600462313469f01e,0x10c1b80308cc00a8385471190f8,0x10781c02f02180160b07163ade0,0x1241c1c243141e187073980331e,0x121c401e7011c780073f7ff8000,0x10f01863e003c00e07070e39df8,0x118611c2cc2261068343f800cde,0x1198300f1c1801188c4ce01b31e,0x1043b80308cc00b0385471190f8,0x104e38030b0c00a62353476401e,0x1109e081230ce2278c20878301e,0x14231c03c004c08c98314dc01a9,0x14219c03c004c0869834c0a0cf8,0x14231c03c004c08c9831c0899a9,0x14219c03c00460868c30c080f1e,0x14231c03c004c08c9831c2c19a9,0x14231c03c004c08c9138c0c19a9,0x130c03839804c20d80510c315a9,0x14219c03c004c0869438c0c0ce6,0x14231c03c004c08c9138c0899a9,0x14219c03c004c0869438c0a1cf8,0x130602c38c046087807c8600cde,0x14219c03c004a08e9834c0c0cf8,0x1446180f80c98119304ce01bfc0,0x130603c38c066087807c0600cde,0x14231c07c004888c9838c0c19a9,0x14219c13c004a0869838c0c1cf8,0x14219c43c004e0868c2cc0e4c1e,0x14039c03c004c0869834c0a0cf8,0x142a1c03c00418b08327c81e0f8,0x14229c03c004c08c9138c0c19a9,0x14099c03c00460869c2cc0e4c1e,0x142a1c03c00418b08727c01e0f8,0x14099c03c00460869c3cc0e0c1e,0x14218c43c00460a68ca0a70701e,0x14219c13c004a08698a087260f8,0x14219c13c000a08698a08f060f8,0x140a1c03c10418b08323c03e0f8,0x14219c43c000e0868ca0a70701e,0x1446180f80c98119308f819b300,0x14229c03c004c08c98a18d061a9,0x142a1c03c00418b087a0b101cf8,0x142a1c03c00418b087a4b100cf8,0x142a1c03c10418b083a0b101cf8,0x14299c03c40460868ca0a70701e,0x14039c03c003409ea8708e01fc0,0xa3066000513061007649682ee0,0xa30e600841307200d291cc1981,0x140398638607010f608730ffc00,0x140396636003c00f9f60c039c00,0x142194c31c086107b340980331e,0x148313831804c20ce69802c45a9,0x148193831804c206e39400c50f8,0xa30660085134710036086a1ee0,0x14819233070702068fe0207f0c0,0x14b0123307041ac0ec83201c0de,0x148313831044c20ce69802c45a9,0x148c121f00c622309be000ddc20,0x14819273030682069fe0007fc00,0x1486130f30019a18cf336183300,0x1411970330180046931c18e701e,0x148191c31c046206b38c806331e,0x140393831804c206e39400c50f8,0x142192c30c046206b3cc018331e,0x1409938318046206d39c006701e,0x1489938314046206e38c206701e,0x148a138311041a30f8830819cf8,0x1428123307041ac0ec93001cc1e,0x1409938314046206e39c006701e,0x140396636010c00f8760c0ffc00,0xa30660084131e060c609a832c4,0x1403970330180016cb306122de0,0xa30660085134610036096a1ee0,0xa3066000513461007649680ee0,0xa3066000513461007649e80ec0,0xa306604841317040c60988b28d,0x148313833810c20de0180cc45a9,0x148313833810c20de0110cc45a9,0x148193833810c207e0140ec50f8,0x148313833810c20dc1180cc45a9,0x148313833810c20be0180cc45a9,0x1486120f20d202198f408183fc0,0x148313833810c20bc1180cc45a9,0x14b0123323101aa19003c01cf1e,0x14819233231282078c50267fc00,0x148192c32c120207b040866331e,0x148193833810a207e0140ec50f8,0x1483138338008a0dc1180cc45a9,0x148c120f20d22229836030ddc20,0x1483138338108a0be0180cc45a9,0x861ec010826801ec39c40670c0,0xa30e6048413461006609c81b41,0x461cc0d3430801ec09c4067c00,0x14131c03c004c08c98314dc01a9,0x14131c03c004c08c91384dc05a9,0x148192c32c026281f00c061b31e,0x148c120f20c22229876030ddc20,0x1486120f10d182194330e063fc0,0x1498130330005c610bc0163ade0,0x14119c13c004a086983847c10f8,0x14129c03c004c08c98314dc01a9,0x148193831110c207e0140ec50f8,0x148313833050c20dc1180cc45a9,0x148191c32c106207b040866331e,0x14b0027323101aa19c03c01cc1e,0x14129c03c004c08c91384dc01a9,0x141a1c03c10418b0832371380f8,0x141c041f01ce02713f007ff8000,0x1486130f30d18219c330618331e,0x148a138338101a31c4033019cf8,0x1488138338106207d00c06670de,0x148293833810c20dc1180cc45a9,0xa30661086130708036016c2de0,0x148a138338101a29c4033019cf8,0xa30660086122720032816c1de0,0xa30660087122728032816c1cc0,0xa3066048613072005281cc9981,0x1470146326003cc087870039df8,0xa30e6008613072005291cc1981,0xa21e6008c121f400c503863cc0,0xa606c0009061e46c09848c60e6,0xa30660004930e220a609a93305,0x143c160366003cc01f070e39c00,0x1460009d30f90028c39b48c6020,0xa306604049307200b60989b306,0xa30e600049307200b619893306,0xa30e604049307200a60989330d,0xa30e604049307200a60989330e,0x461cc0d30390028c09848c6c26,0xa30e604049307200b609893344,0xa306600049306220a629a83705,0xa606c0009061e46c49840c60e6,0xa306600061306280b688e81ce0,0xa306604049307200b62988b306,0xa306600061326280b688e80ce0,0xa30e60004930f200a62988330d,0xa30e604049307200a62988330d,0xa30e604049307200a62988330e,0x461cc0d30390028c49840c6c26,0xa30e604049307200b629883344,0xa306604061307200d689c89981,0xa30e600061307200d618cc3981,0xa3066008512263003609681ce0,0x427a60f93018307334c7980000,0xa30e600061307200d699c81981,0xa326600061327200b689680de0,0xa30e604061307200d689c81981,0xa30660082120f1016222c75609,0xa3046108612673803608683cc0,0x83266008612671803608682dc0,0xa30660884110f200a60981b344,0x1028108d30f18018c31f6063000,0xa306604841307220a60989330d,0xa30e608841307200b619893306,0xa30e60c841307200a60989330e,0xa3066008252171014602a6ca15,0xc604c0d0838801ec08c467f0c0,0xa30e6048212171014602864a55,0xa31660084130f200a62988314d,0xa31660084130f200a629a83345,0xa31660084530f200a629a83305,0xa316604841307200a62988314d,0xa316604841307200a629883745,0xa31460484130f200a629883345,0xa30e60084130f200a62988330d,0x831e60084130f020a629883344,0xa30e604841307200a62988330d,0xa31e604841307200a62988330e,0xa11e600841307200f23989b300,0xa34662084130720072486a0cf8,0xa3466208413070803608681df8,0xa34662085130720032486a0cf8,0xa34662084530f2006618c819a9,0xa3466208513272803608680cf8,0xa10e608841307200c60988b28d,0x180b3802600303c109161aaba01,0x1988108d30391838c08c607b0c0,0x1809b80261030349481316bae20,0x1809b80261030309481316bbe00,0x180b3806600303c148161aaba01,0x180b3806600303c148151cb3601,0x1816300ec00607802f1c5ee40c0,0x180b3806600303c148151ab3a01,0x831e60c841307060c6098833c0,0x461cc0d3438801ec08c4067c00,0x100bb802610303c1481316bae20,0x4618c4d2439801ec08c40e3c00,0xa30e60c8213070405602865254,0xa3166088213071015612a65215,0x107870000d98301ad1a80c70601,0x106c701030d81c46d4b801010f8,0x107870000dd81c1634a80e78200,0x107870100cd81c1674a80e58220,0x107870100cd81c1634a80e78200,0x107830100dd81c16f4a80658220,0x1068f0000d98341af0a80c70601,0x1019f0003c1a2510332b0e59220,0x101b70003c5e0512362d0c70201,0x1019f0103c1e0510332b0e59220,0x101b70043c1e0510362d0c70241,0x101b70043c1e0510352e0c70209,0x101b70043c1e0510352e0c68201,0x101b70043c1e0510352d0c70201,0x1019b0103d1e0510372b0658220,0xa306604829307161424a064a46,0x100bf0003c1e0510332b0e59220,0x1031c60087ca9f06600c3867000,0x100bf0003c1e2510332b0659220,0x101bf0003c1a2510332b0e58220,0x1031c070e0c37c3e606cb804000,0x10c1c1c083cb9ce7800c9803300,0x100787004cce7d870c006183300,0x1061f0000bc8e45853a33964000,0x130186c06ccb9b194c00800331e,0x11b0423018cae5d81383200401e,0x1181c23018c8fd1e50e02067000,0x11e040b030de6558032321040de,0x11e0408c360e3d46143801010f8,0x11e040b030cae5581323210401e,0x1061f0000fc8e45893a319e0000,0x10c1e1818320e3c1500c381cc1e,0x1061f0400bd8645853a33964000,0x1183c38006db1dc6189808c5020,0x11e040cc331f85660c0f001b300,0x11e040f030cae5581323210001e,0x11e040f030c6e5581333010001e,0x1061b04007d86458d3a31964000,0x1007cb000cc67d870c336183300,0x1031ce001b0a9fc0130c380401e,0x11e0007034dee5580323010401e,0x11e0c0e0319ec570062601005a9,0x11c0c0e0319ec570062601081a9,0x1036600de02880d85c63a60401e,0x11c240e030dec568032301200f8,0x106a70000ed81c4ed8b40718020,0x1031e061e02820c64778a8010f8,0x11e240e031dec568032301000f8,0x101e4c0c3319e61ec0c06180cc0,0x102a480c6603dc3660638e01020,0x100bce0018ccdf06186088c5020,0x100fce0018cc7f061c60a067000,0x106340e0c186a97cd8b80100409,0x106c408cc602b976c3a30901020,0x101e1c0ccf386060c0c0679801e,0x1306070db32e0007030c6183fc0,0x1031b8021b0c03191c63a60401e,0x1007b8020ccc0361700f981b300,0x101e7000c0de07803c3c679801e,0x101e700ccc1e07800c0c679801e,0x10c1a0c2633003674300818331e,0x1062c0e0c186f17cd8b10100009,0x1043c0e0c0c6d976d8b40120020,0x1063c0e0c0c6d976d4b80101020,0x1407dc000f078186f0f01860cc0,0x1609ce0018c364c01c6cb80401e,0x1051f000f008a470072331c10f8,0x1051f000f008e4581323396401e,0x1047c1c0c305f9f8b3f00018000,0x10537004f018c470062631c05a9,0x1501c603030284c1806cb81cc1e,0x121e4c0203d98606c0c079e0cc0,0x1131c07300c364c01c6fbe04000,0xa21e60084122720280b58c4d06,0xa30660082930f1214242864a45,0x1071f04023d8651853e32067000,0xa30660082d30f1414252864a44,0xa306600029227101221a84d265,0xa606c0005045e26c0a82944e26,0xa3066000292271012622a4d625,0xa30660002922f121262a845625,0xa30660002d22f101263a845264,0xa30e60002922f101262a845265,0xa306600829236121062aa456a1,0xa21e600851267202047d085e18,0x18c0200c9611a706005471180f8,0x198020313021800653a3396001e,0x1980203130241860f0a3187b3c0,0x1980200d3020606074a80e58ec0,0x198020193020486071a80a71b81,0x1980200d3020606054a80e59ec0,0x14c0c06918130704196088dd026,0x1b00003e60031bc1500f38670c0,0x1b00260018c298d85c6cb80401e,0x1980201d30244068f4a80658ee0,0x1980a01930244060f0a80c71789,0x1982200d30244068f0a80e58ee0,0x1b0020c060ca1b194c30e00331e,0x186020c180e819e130c0186331e,0x158040c130047e06c08c6160fc0,0x158040c030e46066c38f6160300,0x14c0407118121f001c648ec4c18,0x18c021808720e700601c1ee3cc0,0x18c0218085a0b70060161aaba01,0x18c0206091a2370018454d061a9,0x18c0200c9622c70003547100ce6,0x18c0206091a2370018454b061a9,0x198020b13026004653a3396401e,0x1980208d3026007054b80f190f8,0x198020e13026004647a329c10f8,0x198020b130248046c3b319e001e,0x198020e111260046c3a329c10f8,0x198020b11426004653a3396401e,0x198020b124248046c3b319e001e,0x18c0218085a0770060161aaba01,0x18c0218085a06f0060151caba01,0x186000cd430679e7f0030003300,0x158040c100c07e18c0c0679b300,0x198000cd03187986c0c06183300,0x198220e130260046c3a329c10f8,0x158040b114019e06c0a0396001e,0x18702460c1e43ec098800039df8,0x1031a60063f063071360a067000,0x678ccf0f181e06cccc6180000,0x1019b00103d86180c3c36183300,0x1099b80143ce61e1f000061b300,0x106180f2330199fff00f0000000,0xa30660083d3171010432a65680,0x1fd80e1c0c637970038660000,0x15c0407198031b061360a06701e,0x1506404de00a80d8600f3e1cc00,0x156044318c099b870300618331e,0x1411cc010d06a186d8b801000f8,0x461cc0d3038805044a829450f8,0xa30e604031307101422a8552c6,0xcc058300c311b21402c99800de,0x140c44193015047106382bf0409,0x1403c4613015044718232fd9020,0xc224c0c06388016c8242f1e020,0x140e440d30150439032c3f7c000,0x1418443120d41c610c3379f8000,0xa706c80070666185083201cc1e,0xa706c8001c61e06449808c50f8,0x678f0f33181c660c3c6180000,0x140e440d28150439032c3f7c000,0xa606c0002c61e1654a02941ee0,0xa606c0003862e1a50a02141b81,0xa606c0003c61e1e50a02941ec0,0xa606c0003c63e1650a42140fc0,0xa606c1002c61e1650a02941ee0,0x120c620090ca2247388071c10e6,0x1206e200984912a11c813857085,0x120362049a0b42b115803c35809,0x120e6200940b02870f901e67c00,0x100de401211604471423373e020,0x1202e2009a0b42b115803c35809,0x1203e2009a0b22b11380361cd20,0x1203e2009a0962b11380363cd00,0x12076200980b02a10e802a6da01,0x1203e200930b42b113803e1dc00,0x1203e2008b0b42b113803e3cc00,0x1203e2009b0b42b11384361cd00,0x1205e200980922a11388263ed20,0x1205e210980b02a10b84265de20,0x1205e200980942a113042e5de20,0x1205e200990942a113042e5ce20,0x1205e200990942a913802e5ce20,0x100fe40130168439032c1f64c00,0x1205c210980962a11380267cf00,0x100fe40134168459032c1f64c00,0x1fa60d60e38418733ce060000,0x1203e200990942a11384265ce20,0x1207e200990942a11384265cf00,0x1207e200990942a113042e5ce00,0x1205e210980b00a9138c265fc00,0x120762009a0b02a116882a2da09,0x120762009a090aa116882c2da09,0x1205e2009a0b22a10788261cd20,0x1205e200930b00a9138c261de00,0x1205e2009b0b00a9130c2e1ce00,0x1205e200990b42a90b802e1ce20,0x120762049a0b02a116882c2da09,0x1205c210980b62a10f80261cf00,0x1205e2109a0b00a9138c261de00,0x123866009300791eb333801b300,0x12706400a600d83663470ec5020,0x12466400a4c318a66c5cc00401e,0x120e6400a0c299c66cec200401e,0x12706410a600d83663630ec5020,0x12706404a600f03c66660ac4409,0x12706410a0c0d83654783019c20,0x1211e4108e06c128c3a301200f8,0x1216604088c61926ccbc018001e,0x4e194cc0fc1e198cf0c6180000,0x1216604088c619a6dcbc010001e,0x4c1918c1bc363191f60a004000,0x120c62009189328d1880a3061a9,0x120c62009189328b1880a3061a9,0x120c621090c91a871884b1050f8,0x12186220918a328d2881e041789,0x12186220918a328b2880e041789,0x12186220918a328b2880e241b89,0x12186220918a2a8d2880e041789,0x1218621090ca1a872884e041ee0,0x1218603090ca1a8f2c80e840ec0,0x1212622090ca1a872884e060fc0,0x121a622090c83a872c80e060ec0,0x1212622091ca1a872884e040fc0,0x120c6080918a2acd3880f0005a9,0x12146200918a2a8d2880e041789,0x12146200918a2a8d2880e241b89,0x1214621090ca1a872884e041ee0,0x1203e080960aa2f12380c6010f8,0x120e608090c89ac73c80d88001e,0x1216624090c91aa73c80990001e,0x1019cc01233980068f4ce01b300,0x181c2500e0103eb020278f001f8,0x18c021828260b70060151caba01,0x18c0219282209f006417169ae20,0x1c0188b04b260259c0035ee40c0,0x1e000458235301c096e000aba01,0x1e02044c22d301c093e008bae20,0x79833f33181e06f0f00003300,0x1e00045c22d3219093e0089ae20,0x1e040458259301c096e010aba09,0x1e040458259301c096e002aba09,0x1e040458259301c096a110aba09,0x1e040458259301c095e010aba09,0x1e04044c21d301c093e0109bf00,0x1e040458255301c096e010aba09,0x1c18082c42e60217c0307738120,0x1059f000c3047998b3f0001b300,0x1059f000c31c1d803070181b31e,0x101fcc0030d87e1e303079e0000,0x10c3f8001e0cc0ce6760c0001f8,0x1059e100c304789eb3738003300,0x1191e0403301783ecc9c469c000,0x1033e200c600f93e6787c0c6000,0x33c398219c0c00e077ffe00000,0x4f0419e663000ce1f070ec6000,0x1879c310f3e000630307ff8000,0x466424e433081c723c0008701e,0x41e413e4c32011f834ce000cc0,0x33c39801fccc00e0767ce00000,0xfc419ce603fc3e60070e00000,0xde05c0001e03980383871c1df8,0x67c0f330d86618f0f00000cc0,0xa4664c080146660434ce00168c,0xa4664c080546660424ce00968d,0xa8c698000c8dcc698e006c5026,0xa4664c080946660404ce00968d,0xa4664c080946660414ce0132c6,0xa4664c080946660014ce01b2c6,0xa4664c080946660414cc2132c6,0xa4c65808114c6c0031bc6c5026,0xa4664c0809466604149e213286,0xa41e4c012141e6048c45018ee6,0xa4364c01214366048c15031789,0xa41e4c012141e600cc05838fc0,0xa41e4c012141e4848c05838fc0,0xa8c698001c8fcce98e00ec6000,0xa4364c012142e6048c15031b89,0xa8668c010c27ce68cf00603300,0xa4364c012142e6248c05031b89,0xa4c65800194c6c00686c0c45a9,0xa70640c06170606189806dd026,0xa46658000d466c00383a0670de,0xa4c65800194c6c0068682c45a9,0xa4c65800194c6c00586c0c45a9,0xa41e58006141ec014988819cf8,0xa4c658001948ec00686c0c45a9,0xa4364c012542e6048c15031b81,0xa41e4c013143e6848c05018ec0,0xa4364c012542e6248c05031b81,0xa41e4c003143e6848c05038ec0,0xa41e4c013103e6848c05818ec0,0xa41e4c013143c6848c45018ec0,0xa4c65800154c6c00586c0c45a9,0xa4664c010d466604383818331e,0xa70643004d686180393187fc00,0xa4664c01094666042c2606168d,0xa4664c01094666042c2226168d,0xa4664c01094666042c2424b2c6,0xa4664c01094666042c2226b685,0xa4664c01094666041c2606168d,0xa4664c01094666041c22263685,0xa4664c01094664242c2604b2c6,0xa4664c01094664242c2426b2c4,0xa8c69802108dcc7846036c5026,0x4f0383380c083c1500c381cc1e,0x431a633e00080d85c63a60401e,0x43c260fe00020361778a819c20,0xa68643000d686180393187fc00,0xcc0383180c303c1500c381cc1e,0xcc038c183001b074030e01b31e,0xc30260de000c0361778a819c20,0x431b832630083071360a06701e,0xa4664c010d4666043c22263684,0xcc0383104c303c1500c381cc1e,0x4c1b8c3130003074330e00331e,0xc0637014c00181f0f0079e0cc0,0x1fb30cf0d986600c0c79e0000,0xc063c0130001860cccc061bfc0,0x1831b8026000e3071360a06701e,0x1831b802070c00d85c63a60401e,0xa4664c010d46e6242c26063284,0xa4664c010546e6242c26063285,0x5861c310be6002023135efc000,0xa4664841094664242c2606b2c4,0x2c18e0c86df04c0041828ddc20,0x20d886e860c1f006078a819c20,0x2c18e0c86df0488001828ddc20,0x23609b2980c67000363a0040de,0x23609b098d8e7000063a60401e,0x466307308d80180e393008701e,0x20d886e860c1e086078a819c20,0x2c18e0c93db84e0000c9803fc0,0x236097098dc67000063a60401e,0x207887c98dc66200063a667000,0x236097098d8e7000063a60401e,0x3860c3c0fde1986303079e0000,0x20d886e850c1f006078a819c20,0x22e09b098d8e7000063a60401e,0x2b80ec0d0d3e418000c9800cde,0x2c18e0e81cf0488181828ddc20,0x1807ac013c219e00cccc061b300,0x2360972980c67000363a60401e,0x21989ce80cb86800c0f9e03300,0x21989ce90cd86800c0f9e03300,0x23609b318d0e4218063a60401e,0x2d80ec360d384800c0c8060cde,0x20b886e860c1f006078a819c20,0x2c18c4f18dc04200c60a06701e,0x1841b0c0c31c1d803070181b31e,0x18418cc3030599e08fcc001b300,0x18118c3330017878e3b018e00c0,0xc05c42c8c182616c0307738120,0xc11c48c87188646c00c5efc000,0xc41c60c931a0686300ce003fc0,0xc11c44c83188646c00c5efc000,0x80fc81d18303b307867ce00000,0x23989ce80cb87000c0f9e03300,0x71c5f000fce380e073871c0000,0x26393e1c1f9c000c0c00001df8,0x186030c0c31c1d803070181b31e,0x18600cc3030599e08fcc001b300,0x9986231103800620b4ce213286,0x9986231103808608a4ce01b2c6,0x9b0626100f800c0941bc6c5026,0x9986231107800608a49e213286,0x9986231107800600b4ce213286,0x9986231103810428c49e0132c6,0x9986231103810428c4dc2132c4,0x9986231103818608c4ce01968c,0x9986231107810608c49e0132c6,0x9b0626100f820c0981bc6c5026,0x9986231107810608c49e213286,0x994620d103840688347e840ee0,0x9a8623100f880c08c0fc6670c0,0x9946219107848608646e041781,0x9946239103800628546e041b89,0xb28643020f09a188ce0207fc00,0x9946239107800608546e041b41,0x9946239107808608646e041b41,0x329c43f84031a188ce02667000,0x994622d113820608343c840fc0,0xb38453220019a1e8fb0801b300,0xb38453020f21a188cb08003fc0,0x998620d113820600bc05059ee0,0x998620d113820600bc05858fc0,0x998621d103800680bc45058ee0,0x339853f90019a188cb08603300,0x91e42cd103900388353990001e,0x998623110b8006285c2606328d,0x998623110b808608cc2606168d,0x998623110f800600dc26263284,0x998623110f808608cc260632c6,0x998623110f808608cc2606168c,0x998623110f808608cc22263684,0x998621510b800608cc2606168d,0xb6064c003f01a610cc0679b300,0x998621510b800628cc3606328c,0x986634100f80038e093187fc00,0x990e23110b808608cc2606b2c4,0x981e2a11038001634c80fa0ee0,0x98362c11238080ca8c80d81789,0x239c53f80039a18ccb00603300,0x981e2a11138001634c80f80ee0,0x981e2a11138001694cc0781ec0,0x98362c11278080ca8c80b81b81,0x98362451238000ca8c80d81789,0x307c54f8000fac1900cc667000,0x983c2b110382016b0c807a0ec0,0x9e060b1043801862a1d58e4484,0x9e060b104380186291a58e4846,0x9e060b104380186251a58e484c,0x9e060b1043809842c1a52e4846,0x239c53f80039a19c0301e03300,0x91e42cd1038805883e0189801e,0x9e060b1047809842c1a58ecc04,0x9c0e0b1043809842c1a58ec805,0x9e060b104f80180251a54e400c,0x9e060990678418025164cf6001,0x964609904780190251e4cb6009,0x964608d05382190231b46bf000,0x851e8614126004723c029c10f8,0x13182433b0019a180fc379e0000,0x10ce210e870c03a72300416401e,0x1099a2338c0a031f4c00e01b300,0x10f8083f0f161b87300c1860cc0,0x118383e3f001f87e38380e38000,0x109e220f430380e7b340980001e,0x4f0207f9e00030f87183039c00,0x10fc201e1e0c033f9f000039c00,0xfc207f9e0c030f87000039c00,0x98662c110226600a370981b3c0,0x98362c110223602a8708a41b89,0x981e0d110221e00a8748e40ee0,0x903e2d110221e00a8748640ee0,0x998623110238600834ce01b28e,0x9986231102386028a4cc2132c6,0x98c620d1022c608a043a901cf8,0x998623110e386008c4ce0032c6,0x998623110e386008c4ce00168c,0x9986039102386108546d009b89,0x88e608d1022e6009363d80401e,0x1099c233800b831f4c00e01b300,0x9986039106386108646d001789,0x103e480e5011e7184033e60001e,0x911e0e110221e009478c6210f8,0x911c2e110231e00947886210f8,0x239853e3c301a18ccb00603300,0x919c23d10239e008c4fe003300,0x10fc401f060f030f9f000039c00,0x1170007cde03f9ce07873000000,0x14f0007c7e30c30f87000039c00,0xa58643090320218a3c319833c0,0xa58641890720a0ca8c80d81789,0xa4364c09232406285c15031b89,0xa4364c092320a6086c15031789,0xa41e4c09332422883c05019ec0,0xa07e4c090321a608cc06663300,0xa49e47090320218a0e0189cc1e,0xa42e4c092324a6086c15031b81,0xa43c4d09232626083c05018ec0,0xa49c47090328218a0e0181cc1e,0x98370603006314cd8b803005a9,0x98670c0301e05063033187b300,0x981f060311e0540143807190f8,0x98370603046314cd8b801005a9,0x989f07030061946ccac210401e,0x98c71800198c53060e00c315a9,0x981f18006181d0644e030c50f8,0x9b0703020ca85c01c8c201cc1e,0x998730003d98466c0c31863300,0x98670c000ca651870b00618cde,0x98670c030ca651870b00000cde,0x981f03018089d061c8ca07fc00,0x9a2701c261b05c0038308c50f8,0x981f03028089c461c2c3f7c000,0x98670c020d8641e303379f8000,0x98360442818344a18383df0009,0x9e070300cce85401c2c071801e,0x9e0706009ce2540143807180f8,0x829d8324001794713c03964000,0x79ac3cccc7819ec0c00003300,0x81e6c012023001e4f9cc080cc0,0x2660c3c3cf98006c0c00003300,0x39c0fe1c1de398000000001df8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d0_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x0,[],[0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b0_0_0 : OK 0 L1 (d0_0_0.map (fun x => x.1)) := bat_ok (by decide) d0_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c0_0 : OK 0 L1 (d0_0_0.map (fun x => x.1)) :=
  b0_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d1_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x0,[],[0x800000001])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b1_0_0 : OK 1 L2 (d1_0_0.map (fun x => x.1)) := bat_ok (by decide) d1_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c1_0 : OK 1 L2 (d1_0_0.map (fun x => x.1)) :=
  b1_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d2_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1,[],[0x11000000001,0x20800000002])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b2_0_0 : OK 2 L3 (d2_0_0.map (fun x => x.1)) := bat_ok (by decide) d2_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c2_0 : OK 2 L3 (d2_0_0.map (fun x => x.1)) :=
  b2_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d3_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x6,[],[0x231000000003,0x620800040004])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b3_0_0 : OK 3 L4 (d3_0_0.map (fun x => x.1)) := bat_ok (by decide) d3_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c3_0 : OK 3 L4 (d3_0_0.map (fun x => x.1)) :=
  b3_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d4_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1e,[],[0x8241800000003,0x10620800080005,0x1062080000000c]),
(0x38,[],[0x10620800040008])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b4_0_0 : OK 4 L5 (d4_0_0.map (fun x => x.1)) := bat_ok (by decide) d4_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c4_0 : OK 4 L5 (d4_0_0.map (fun x => x.1)) :=
  b4_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d5_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1f8,[],[0x104a41800000007,0x290201880080009,0x2906208000c0018]),
(0x3c0,[],[0x290620800040010]),
(0x1a9,[],[0x184a22000080005,0x8ca41000080006,0x11464080008000a,0x288612000080011,0x290231000080018])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b5_0_0 : OK 5 L6 (d5_0_0.map (fun x => x.1)) := bat_ok (by decide) d5_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c5_0 : OK 5 L6 (d5_0_0.map (fun x => x.1)) :=
  b5_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d6_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1df8,[],[0x3104c52000000007,0x31182029000c0009,0x1010c311400c000b,0x61882021400c0019,0x6290620800000038]),
(0x7c00,[],[0x6290620800040020]),
(0x2de0,[],[0x6290231000100018,0x5304831000100024,0x6290620800080030]),
(0x3fc0,[],[0x62882020c0080011,0x6290620800140030])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b6_0_0 : OK 6 L7 (d6_0_0.map (fun x => x.1)) := bat_ok (by decide) d6_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c6_0 : OK 6 L7 (d6_0_0.map (fun x => x.1)) :=
  b6_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d7_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x7bfc0,[],[0x6209cc5200000000f,0x83388203140080011,0x62394810180100013,0xe4188202980080031,0xe6290620800180070]),
(0x1f8000,[],[0xe6290620800040040]),
(0xbbe00,[],[0xa63904100c00c0030,0xc521c4100c00c0048,0xe62906208001c0060]),
(0x9f01e,[],[0x27314831000100013,0xe6290620800140015,0xe130c45200010001c,0xe6094831000200060]),
(0xe3cc0,[],[0xe62906208000c0030,0xa63882418000c0060]),
(0xffc00,[],[0xe61882029001c0021,0xe6290620800240060])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b7_0_0 : OK 7 L8 (d7_0_0.map (fun x => x.1)) := bat_ok (by decide) d7_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c7_0 : OK 7 L8 (d7_0_0.map (fun x => x.1)) :=
  b7_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d8_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1e7bfc0,[],[0x10620a0e6280000000f,0x1483408203980080011,0x820418a419c0100013,0x820320a419c0080017,0x18a41882041c0100031,0x1cc520c410200200033,0x20a41882031c0080071,0x20e62906208000000f0]),
(0xfe00000,[],[0x20e62906208003c0080]),
(0x4fc01f8,[],[0x20e6290201880140029,0x20873144100c01c0038,0x20e43144100c02400c0]),
(0x70f9c00,[],[0x20e6290620800040060,0x20e6104a418000c00c0]),
(0xe01b31e,[],[0x20e6290620800180015,0x1d04198a208001c004c,0x1907110a100c0140054,0x50730c452000200070,0x202520c473000200083,0x20c1010a710c0140085,0x20e2098a418001c008c]),
(0x4dc05a9,[],[0xd06394022040180015,0x907314830040180025,0x4c8388851800140026,0x1c65120c4080014002a,0x204720cc50040180031,0x8a4020e33040180034,0x1828214e21800140038,0x18a7185022000140045,0x1d0608ca41000140046,0x180329d04104018004a,0xc3410a7104018008a,0x14c7408612000140091,0x20e6290231000140098,0x208111cc328001400c1,0x1c822990018401800c2,0x10e2400a618401800c8]),
(0x3effc00,[],[0x1488188203980280021,0x18a81040419c01c0023,0x20a41882031c0280061,0x20e62906208002c00e0]),
(0x5efc000,[],[0x18e828c410100040060,0x1cc540c410100040090,0x20e62906208003400c0]),
(0x1f9b300,[],[0x20e62906208003000c0]),
(0x7ff8000,[],[0x20e4188203140340041,0x20e62906208003800c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b8_0_0 : OK 8 L9 (d8_0_0.map (fun x => x.1)) := bat_ok (by decide) d8_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c8_0 : OK 8 L9 (d8_0_0.map (fun x => x.1)) :=
  b8_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d9_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1f3effc00,[],[0x20c414a0e6280004001f,0x314891882041c00c0021,0x10409290673200000023,0x10408398a41a40000027,0x398a4188204a001c0061,0x41cc5104041a40200063,0x498a4188203a000c00e1,0x4a0e62906208002c01e0]),
(0x707e78000,[],[0x4a0e62906208001800c0,0x4a0e628c410100100180]),
(0x47f001df8,[],[0x3a50520c410180000047,0x4a0e3118202900080049,0x4a0e3118a1010014004b,0x424e5080623100140059,0x49d02080a41980000078,0x4a0e520c410180280180]),
(0x477fc0000,[],[0x4a0e3104c520001000c0,0x3a126290620800100180]),
(0xe03039df8,[],[0x4a0e6290201880240029,0x3a1241882029801400a1,0x225073144100c02000e0,0x41c62490202980140109,0x490c541c4100c0200118]),
(0x4be022de0,[],[0x4a0e6290620800300025,0x4a0e62902310003c0058,0x290693040241c0300061,0x4950730c410100380064,0x48d07314810080440070,0x32122214e100c0340098,0x495063888100c0380118,0x3148748d010080440124,0x4950638c820800540130,0x2a467220c100803c0184,0x214e23212100c0340188,0x388864950100c0380190]),
(0xe00cc45a9,[],[0x4a0e629062080034002a,0x4a0e6290620800400034,0x4a0c7284432000340045,0x4a0c7284432000400052,0x42485388613000380091,0x424a4398231000380098,0xa4051988740803000a8,0xa4a01a0e430803000c1,0x90c22a4e340003400e0,0x484e41a0a03080300105,0x204e32a4c24000340106,0x4848719805408030010a,0x4a061388853000380111,0x4a023398a41000380118]),
(0x8730ffc00,[],[0x4a0e6290201880380029,0x4a0e61882029004400a1,0x4a0e6104a418004c00e0,0x491073144100c0500118,0x4a0e62904100c0540128,0x4a0e6290620800580160]),
(0x331e7b300,[],[0xa507314831000480033,0x21521018471a00340045,0x21847195210200340054,0x498a20a0e4180050010c,0x290e3124c102003c0144,0x4a0e4198a208005001c0]),
(0x1ff039c00,[],[0x4a0e6104a418005c0180]),
(0x4fe003fc0,[],[0x49506388201900540051,0x4950730c410100580070,0x4a0a730c410100640180]),
(0x3f7ff8000,[],[0x315241882041c0600041,0x39923104052200580043,0x498a4188203a006000c1,0x4a0e62906208006c01c0]),
(0x1fcec6000,[],[0x4a0e6290620800680180]),
(0x5f7f00000,[],[0x3a12620c4101401800c0,0x41cc920c410140180120,0x4a0e6290620800700180]),
(0x7ffe00000,[],[0x4a0a4188203980700081,0x4a0e6290620800740180]),
(0xff0000000,[],[0x4a0e6290620800780100])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b9_0_0 : OK 9 L10 (d9_0_0.map (fun x => x.1)) := bat_ok (by decide) d9_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c9_0 : OK 9 L10 (d9_0_0.map (fun x => x.1)) :=
  b9_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d10_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x138c00e39df8,[],[0xa4a0e3118202900040049,0xa48828398a41800100107,0x730403124a45200180109,0x638c4102145224018010b,0xa494881882039802c0119,0x75250520c410180340138,0xa424a2080833980200241,0xa49cc2080a41a003802c0]),
(0x1f1f3effc00,[],[0x520c415250730000c001f,0x73148a188204a00140021,0x31040a314883a401c0023,0x31040941cc522801c0027,0x31040851cc5224014002f,0x6291071882052401c0061,0x520d28104073280340063,0x520d28398410280380067,0x8398a4188204a801c00e1,0x7308202906942803800e3,0xa398a41882042401401e1,0xa4a0e62906208000c03e0]),
(0xa3cc209f01e,[],[0xa4a0e6290620800000015,0x731549410620800000085,0x8524c520c4101c0040093,0xa4a061010e23140000095,0xa424a62040311c004009c,0xa4a0e60948310002400e0,0xa4a0e628c410100280160,0x9520c7284031100280260,0x730549414831000240310,0x73154940c410100280320,0x63952a404031100280340]),
(0x8ff0007bfc0,[],[0xa4a083388203140080091,0xa4a0a438c410180180093,0xa4a0e41882031402000b1,0xa424c520c4101c03000f0,0xa4a0c520c4101c03c0300]),
(0xf07f1e00000,[],[0xa4a0e62906208005c0180,0xa4a06209cc52000780300]),
(0xa3cc21830de,[],[0xa4a0e6290610080400034,0xa4a0e62906100804400a4,0xa4a08638c4101402800b0,0x84a8c71948100802c00c3,0xa4a0e62906208004c00c5,0xa2a4e83040311002c00cc,0xa4a027314831000540130,0x629d0a484041880440241,0x629d0a484041880400301,0x73050a48c452000540310,0x63910a484031140280340]),
(0xe07f3e00000,[],[0xa4a0e6290620800680180,0xa4a0e620c4101405c0300]),
(0x1c0301e7bfc0,[],[0xa4a0e62882020c0480051,0x629d44188204a00200141,0x55250730c4101005001c0,0x531067508204a00200211,0xa29cc940c410100500230]),
(0x781f3e39c00,[],[0x9081462906241c02c0039,0x4525073144100c0580078,0x732420214625200280089,0x4395060806252406000a1,0x63a462080a45200540281,0xa4a0e6104a418006c0380]),
(0x1c030163ade0,[],[0xa4a0e6290231000600058,0xa4a0e6290620800640061,0xa4a0e6290620040640091,0xa49d053048310006000a4,0x84a8a41984101c0400148,0x849543208c101c0400184,0x121ca83292310006001c0,0x94106a2984101c0400218,0x940c85508c101c0400224,0x40a0c72a9231000600230]),
(0xc7f80001df8,[],[0x730405228624a002400c9,0xa48828398a41800700300]),
(0x3f3f7ff8000,[],[0x731544188204a00740041,0x629143104083a40300043,0x520d48398410240100047,0x8398a41882052408800c1,0x941cc31040522805000c3,0xa398a41882042407401c1,0xa4a0e62906208009803c0]),
(0x96e010aba09,[],[0xa4a0e62906208007c004a,0xa4a0e62906208008000c2,0xa088e4198a848007c00e0,0x742544198a110007c0221,0xa4a0e6094831000940248,0x742545218221800940260,0x742544198a11000800301,0x7105462906940007c0308]),
(0x1c00c611b2c6,[],[0xa4a0e6290620800840054,0xa4a0e62906100808c0068,0xa4a0e22906101808c00a4,0x9518a838c810080900130,0x85248638c4101407c0150,0x152507314831000a401c0,0x619527511010080a4020c,0xa40c463a48101407c0214,0xa48c88398a10080900230]),
(0x10b307738120,[],[0xa4a0e6290231000900058,0x751469408c101008c00a8,0x2510e54192100c07c0148,0xa4a0e6094831000a00184,0xa4a0e1314831000a801c0,0x7490464154100c07c0224,0x70a144299231000900230,0x749548308610100940250,0x72212628d410080a80284,0xa4a0e6290620800b002c0]),
(0x9ce006e3cc0,[],[0xa4a0e62906208009c00b0,0x22a887304034a007c00c1,0x62914710d2102007c00c4,0xa0a507314831000ac00e0,0x44a8a7404031180900130,0xa324e820c410140a00230,0x549d065082418009c0260,0xa39128304031140a40310,0x84954720c410180900320]),
(0x1c00c601968c,[],[0xa4a0e62906110008c0054,0xa4a0e530c8208008c0068,0xa41d21118a418008c0085,0xa41d22094c320008c008a,0xa3a1262844418008c0111,0xa3a1253082320008c0122,0x1394682094930008c01c0,0x7128294188518008c0203,0x70a8494146620008c020c,0x7504451a50620008c0230])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b10_0_0 : OK 10 L11 (d10_0_0.map (fun x => x.1)) := bat_ok (by decide) d10_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d10_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x1231c5efc000,[],[0x2510e61950102407c0064,0xa11c833040542407c0091,0xa4a0e6184052080ac0160,0x629d49404041880940181,0x9520e620c410140a80190,0xa4a0e6288241800b801c0,0x5328e8490610080940244,0xa49d04304031140a80260,0x951d03314810080ac0290,0x951d05310620800b802c0]),
(0x3c3c679801e,[],[0x62882a490683800580033,0x311481019493a002c0035,0x2098aa4a0e4180058003c,0x312921020e62900b40045,0x1018aa48c483900b40051,0x1020e550c891180440055,0x5219493840312002c005c,0x41a9262a0e208005800cc,0xa48c41018a83900b40105,0x65148938c4102002c0113,0x62840a4a0e31100b40114,0x838405524432180440115,0x550c81020e91180440145,0xa4a0e6284031100b40150,0x552448384032180440151,0x91154838c810180440154,0x650403124e522002c01c4,0xa49066288283800580303,0x101943114893a002c0341,0xa4a0e2098a418005803c0]),
(0x138077ff8000,[],[0x9520e1018622900a80049,0xa4a0e4198410140b80148,0xa4a0e6290620800bc01c0,0x9520e2080833140b80241,0x9520e3104c52000bc02c0]),
(0x1f67cec6000,[],[0x7428850806232409000a1,0x538cca4104102408400a8,0xa4a0e6104a41800c00260,0x62a14720c4102409c02a0,0xa4a0e6290620800c40380]),
(0x10f306f78200,[],[0x7495483102010c0940051,0x7514694184101008400a8,0x531d444a02010c0940141,0xa49d06190410140b00150,0x5399092284100c09c0188,0x9520e43144100c0b801c0,0x541c66524410100840228,0x62150a3a44100c09c0230,0x8324e55104100c0b80250,0xa4a0e628c410100b00288,0x82a8e3498410100b002a0,0xa418e9214620800cc02c0]),
(0x10f307ff8000,[],[0xa4a0e62882020c0b00051,0x951d04188202980b80141,0x9520e628c410100bc01c0,0xa2a50730c410100c40230,0xa418e920c410140cc0250,0xa4a0e6290620800d402c0]),
(0x3fc771c0000,[],[0xa4a0e6290620800c80300]),
(0x9fe000ffc00,[],[0xa4a0e6188202900cc00a1,0xa3250720c410140d400e0,0xa4990720c410140dc0300]),
(0x3ff01e78000,[],[0xa4a0e628c410100d00300]),
(0x3fcf6180000,[],[0xa4a0e6290620800d80300]),
(0x7f7ffe00000,[],[0x7328a4188204a00e00081,0x83a883104062a40d40083,0xa398a4188204240e00181,0xa4a0e6290620800e80380]),
(0xbf7f8000000,[],[0x84a8e520c410180680180,0x941d4520c410180680240,0xa4a0e6290620800e40300]),
(0xffff0000000,[],[0xa498a41882041c0e40101,0xa4a0e6290620800ec0300]),
(0x1ff000000000,[0xa70904648068],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b10_0_1 : OK 10 L11 (d10_0_1.map (fun x => x.1)) := bat_ok (by decide) d10_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c10_0 : OK 10 L11 (d10_0_0.map (fun x => x.1) ++ (d10_0_1.map (fun x => x.1))) :=
  (ok_append b10_0_0 b10_0_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x28d98204dc05a9,[],[0x16a4a0e629062080004002a,0x16a4a0e6290620800100034,0x16a4a0e629062080014010a,0x16a4a0e62906208001c0115,0x12b51cc520c410200080125,0x169518e5104830200080131,0x16a4a0e6290620800340145,0x14b49d06188a40800340191,0x16a4a0e13148310004401c1,0x820a0e62ac6a4800140601,0x820a0e62ac6a4800040620]),
(0x4998023269f01e,[],[0x16a4a0e6290620800080085,0x16a4a0e60948310001800e0,0x16a4a0e6284041880280141,0x16a48507314831000380213,0x14958082095033980340215,0x16a4a0e628c4101004c021c,0x16a4a0e628c410100540260,0x16a4a0e628c4101006004a0,0xc53a12b50c410100540510,0xc13a12b514831000180580]),
(0x28f98204fc01f8,[],[0x16a4a0e6290201880000029,0x10732d49290201880000109,0x16a490622a0203980000129,0x16a4a0e620c410140240138,0x16a4a0e43144100c03001c0,0x16a4a0e620c4101404002c0,0x16a4a0e620c4101404804c0,0x10722d493144100c0300620,0x10732d4920c410140400640,0x10732d4920c410140480680]),
(0x7e3f3f7ff8000,[],[0xa41882b5250730000c003f,0x10731564188205240200041,0xe6291631040942802c0043,0x620816941cc522803c0047,0xe62914940c4102c02c004f,0xe62a504188205a805000c1,0xc522923104083ac05800c3,0x1073292520c4102c06400c7,0x128398a41882052c05001c1,0x14931483104083ac07801c3,0x168398a4188204a802003c1,0x16a4a0e62906208009c07c0]),
(0x780073871c1df8,[],[0x16a291231202039805c0049,0x14b081231190521c038004b,0x16a29128188203980680059,0x14b4840311ca441803800c9,0x16a4a0e6290620800700238,0x16a315241a04101c07c0248,0x16a3152820c4101c0880258,0x16a498a41a04101c09402c8,0x14b290683984102406403c0,0x16a10408398a41a40640407,0x14b104041a0c549c07c0409,0x14b104041a12629c094040b,0x14b1040820cc549c0880419,0x14b18826291283800700438]),
(0x21ff0001e7bfc0,[],[0x12b50c4101cc522002c010f,0x16a494834082039806c0111,0x16a48820418a419c0740113,0x16a4948341c410180800117,0x14b498a41882041c0740131,0x16a49cc520c410200900133,0x14b49c41014834180800171,0x16951cc520c4102002c01f0,0x16a49cc520c410200a80600]),
(0x21fb040981bfc0,[],[0x16a4a0e6290610080840054,0x16a4a0e62906100808c0114,0xe830823515640240340115,0x16a4a0e628c41010098011c,0x16a4a0e3118a10100a00134,0x16a4a0e520c410180ac014c,0xa3120e65914102408c0154,0x10932d431148101c05c0170,0x16a4a027314831000c00183,0x16a49048284033980b40191,0x16152507314831000d001b0,0x10522d231040a31c0bc0481,0xc722d4100c494140540601,0x16a0a507314831000f40640,0x1064a9631040521c0680680]),
(0x4e1800f1e7bfc0,[],[0x16a4a083388203140a40091,0x10720cc5508205a40740211,0x16a398a448c410200b00213,0x16a315241882041c0b80231,0x10b524c520c4101c0580270,0x149598a4188203a00800481,0x168524c520c4101c0780580]),
(0x28f98208f061f8,[],[0x169518880806239406000a1,0x16a4a0e6290201880b40149,0x1495a0e620c410140940158,0x16a4a0e6188202900bc0181,0x16a4a0a720c4101804801a0,0x16a4a0e62904100c0cc0248,0x16a4a0873144100c0d404a0,0x16a4a0e62904100c0e00608,0x16a225073144100c0e40620,0x1072ad2a20c410180400640]),
(0x299b0031f9b300,[],[0x16a4a0e6290610080440017,0x1073104558d410240040114,0x16a4a0e6290620800c401c0,0x16a4a0e520c410180c802c0,0x14b49d03114810180c804c0,0x16a0a507314831000d80603,0x16a4a0e520c410180dc0640,0x14b49d03114810180dc0680]),
(0x2871c2067e001e,[],[0x16a4a0e1314831000c801c0,0x16a4a0e6094831000ec02c0,0x16a4a0e628c410100f80450,0x1070ad49314831000dc0620,0x16a4a0e628c410101040680]),
(0x6187083e060cde,[],[0x16a4a0e6290620800e80015,0x16a4a0e6290620800f00095,0x12a315045840311c04c009c,0x16a4a0e530c820040e80115,0x16a4a0e3104062900fc0141,0x16a4a0e520c410181000143,0x12a591053040710c0440151,0x12a59507304031100c00170,0x14b49cc5204031200380243,0x16a4a0e2098a41800940283,0x12b520e10184428c0b40285,0x16a4a02731483100110028c,0x1074ad4100c462900fc0301,0x1074ad43114810181000303,0x885a541014c710c0440305,0xa85a54101cc31100c0030c,0x14b41cc520c410241080340,0xa4520e3104065a40980341,0x1074ad44198a20800f00415,0x14859ca1010c312404c0434,0x1074ad46288241800940443,0x107525661040428c0b40451,0x1475a503104052181100470,0x16a2a50100c473100d00483,0x10732d21028831140a00484,0x10722d210284530c08c0485,0x12b31d4311481020100048c,0x169320ea204031140a00490,0x169220ea1040530c08c0491,0x12a59d052184100c1280494,0xea3256520c4102010004b0]),
(0x41f8070e07bfc0,[],[0x16951483408203980240091,0x14b31483408203a40880211,0x16a080e6494831200d00213,0x14b31504188203a407c0231,0x14b4a0c520c4101c0700270,0x16a4a0a438c4101810c0490,0x168524c520c4101c1140580])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_0 : OK 11 L12 (d11_0_0.map (fun x => x.1)) := bat_ok (by decide) d11_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x780070771c1df8,[],[0xe1020c3128a45a40ac0049,0xe101903125652280ac004b,0x16522928188203981080059,0xe83040522c625240ac0109,0x16a4948101d03118108010b,0xe64040b290624a80ac0119,0x14942c8311c2031404c0149,0x14b398a2080834a00b801c1,0x1462ace41a4410200b80348,0x16941cc2080a41a811803c0,0x1620a92520d073000640407,0x1052040732c625240900409,0x10520403125673280c0040b,0x1010148b398624a80c00419,0x16a48828398a41800640438]),
(0x60ec0c071c1df8,[],[0xc101d0312ca44a80180049,0x10531d441ac410240400148,0xeb5250520c410181180307,0x10100c4732ca45240c00309,0x1641a8e62a4410200e40448,0x1620a928398a418011c04c0]),
(0x31ff000007bfc0,[],[0x10720cc5588205240300191,0x16a3152838c410101200600]),
(0x2879820c0a1cf8,[],[0x16a4a0e62902310012c0068,0x16a4a0e62904100c1240148,0x12359947408a10100440194,0x16a485073148310013c0260,0x87121462ad2100c1240604,0x870a1462ad2310012c0620]),
(0x2879824c0a0cf8,[],[0x16a4a0e6290610081240068,0x16a4a0e6290610081280087,0x16a4a0e6290620801300095,0x16a4a0e6290231001340148,0xa9504e4599031001340260,0x16a490432a0c70041300485,0x16a49424320e31000980494]),
(0x70060171ebbe00,[],[0x16a4a0e62904100c13800b0,0x16a4a0e62902018814000c1,0x16a4a0e62902010c1400121,0x16a424c72144100c1380148,0xe642ca450c410240e00290,0x6a59105398410240e00308,0x85419275a84100c1380380,0xc72910b50c410240e00430,0x14341564398410240e00448,0xa449d065a84100c1380460]),
(0x28d9821c2c19a9,[],[0xe12250b019431140f00015,0x1043ad2a088c01940f0002a,0x14132568010e510c0e80055,0x16849942380640940f00068,0x10232ce92914008c130006a,0x122595470a0c01900340071,0x2a3140259c8940c0e80078,0x1274296620c410140f00085,0xc511d0b0292120c1300095,0x16652127104830140f00111,0x10b388c54840a20c1300115,0x149584c0408a720c0e8012a,0x25028cb1212438c0e80131,0x1255096138c064100340138,0xa9518e8580620900340145,0x222256a19d053000b40146,0xa63a54b40443010034014a,0xc312d4901d012140f00150,0x16a4a0e62144100c1300151,0x85120e90296130c0e80154,0xa4104063ad4848c0e80158,0xcb50c40490283940f00160,0xa1010473250a58c0e80161,0x88394404982b50c0e80162,0x1683a9243002228c1300168,0x14b48480388a830c1300170,0x12a59d043144100c0e80185,0x14742d21308851800b40186,0xc32a0ea12d240800b4018a,0x1043ad2a104c500c0e80191,0xc538d00508295900340194,0x1215a147214c21800b40198,0x12a59d04300221940f0020a,0x402a0c70a56450c130022a,0xe532909185622000b40245,0x14b49d0608ca41000b40246,0x127429662002228c0e8024a,0x1285056438c462800b40261,0x107300612ac4a4900340262,0x10b490e2500a608c0e80268,0xcb500254904838c0e80285,0x16112925018e34100340286,0xc00ad4929d0220c0e8028a,0x168499413940410c0e80415,0x166521270888028c0e8042a,0x109518e5588612000b40431,0x1063a54b290231000b40438,0x149588c3404072140f00484,0xe64256a1048500c1300485,0x6088a4520eb48c0e80486,0x14b49ca610d01010034048a,0xe8328a9189600900340491,0xe9408855840a30c0e80494,0x16a49022414673000b40498,0x14232568190e00940f00602,0x1472ad22300281900340605,0x22982a2256740c0e80606,0xe959902500a408c130060a,0x1640a928118e32800b40621,0xe22250b2994008c0e80622,0xea2a0c34840b1100340628,0x401a8cb0a1243940f00680,0x47200a1428c958c0e80681,0x12451d68088c028c1300682,0x127591414140610c1300684,0x4029c880ad2650c0e80688]),
(0x1e03f3f1e78000,[],[0xe41a146288204ac0940071,0xab5250730c4101014400f0,0xe859065308205240480111,0xa8324e4188205a81380141,0xe8598a4188205240d40501,0x16a4a0e628c410101480700]),
(0x3193340667b300,[],[0x16a4a0e628c4101013c00d0,0xa951c8b30c410201340190,0x16a49d0520c410180ec01c0,0x16a4a0e62906208014c02c0,0xe82ad4100c444981040601,0x146410e31156102412c0604,0x16a0a507314831001580640]),
(0xce671f3ec6000,[],[0x203aca4520623241000089,0x203a4a4428c312c100008b,0x835a9283984101415000a8,0x6259c8a494203200a000a9,0xa452062398205a411000e1,0x16a4a0e6104a418015401e0,0x148290e6188205a41100219,0xeb08148290623241000221,0xe90810a290c312c1000223,0x16a20ce64a0410141500228,0x16718925228203200a00229,0x16a4a0a41882039815c0281,0x16a4a0a4188e10181600283,0xa63ac62520202240fc0289,0xeb29948188202240fc02a1,0x168214e930c410280cc02a8,0x14820ceb3144102409403a0,0x1285a841398a41801540618,0x83520c53ac410240940688,0x16a4a0e6290620801440780]),
(0x3c0ff1f0000000,[0x433902501968],[]),
(0x700601c1ee3cc0,[],[0x16a4a0e62906208016400b0,0x16a4a0e62906100816800c4,0x16a4a0e62904100c1680124,0x12a598a438c4102012c0290,0x2b525073148310016c0380,0x1492916638c4102012c0430,0x16141d493148310016c0460]),
(0x70060161aaba01,[],[0x16a4a0e62848310016800b0,0x16a4a0c71888508016800c2,0x16a424e610c812801680121,0x16a424c7094821801680148,0x25419275a8821801680380,0xa149d065a8831001680460])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_1 : OK 11 L12 (d11_0_1.map (fun x => x.1)) := bat_ok (by decide) d11_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x380ff3f0000000,[0xc20946442c07],[]),
(0x18e3f3f71c0000,[],[0x10750c4522c203240ec0109,0xa8324e41ac410281640148,0xe8510662ac4102414c0508,0x16a4a0e6290620801700700]),
(0x7fc73871c0000,[],[0x16a4a0e6290620801780600]),
(0x23fe0003effc00,[],[0x16a49488188203981740121,0x1074906a104062ac0880123,0x16951ca41882032010c0161,0x16951cc520c4102017c01e0,0x16a49cc520c410201800600]),
(0x21efff00000000,[0x10629c4400c2b,0x811010649ca3],[]),
(0x259c01056e40c6,[],[0x16a4a0e6290620801840094,0x16a4a0e6290610081880184,0x161525073148310018c01c0,0x16a4a0e1314831001900490,0x16a4a0e62848310019404c0,0x16a0a507314831001980610]),
(0x259c01156e4086,[],[0x16a4a0e6290611001880094,0xe62a16a490620801880184,0x1212a06a3896430018801c0,0x6a3a121289662001880490,0x665a0a2484ea20018804c0]),
(0x70018608ec5c38,[],[0x16a4a0e62906208019c00a8,0x16a4a0e62904100c1a000d0,0x16a4a0662904101c1a00148,0x16a4a0e62144100c1a40260,0x12b514e820c4101818402a0,0x8b525073144100c1a80380,0x164315075244100c1a80418,0x16920ce8514410181840428,0x14b214e64a04100c1a40460]),
(0x700601f3effc00,[],[0x16a4a0e6188202901ac00a1,0xc83aca4188204a810c0281,0xcb5250720c410141b00380,0x106290eb188204a810c0421,0x16641d4920c410141b00460]),
(0x70018600e64d18,[],[0x16a4a0e6290620801a000a8,0x16a4a0e6290231001b400d0,0x14b290264a0e31001b4010c,0x14559128098e31001b40224,0x272a146491631001b40380,0xa1519643a1231001b40418,0xaa098e8591231001b40460]),
(0x438607c9e00cc0,[],[0x14b39928290620801a400b0,0x8a3216538c410241b40150,0x8b324ea40c4101418c0290,0x16a4a027314831001b80380,0x16152507314831001bc0460,0x1693a1452040311819404a0,0x16a4a0e6288241801c80580]),
(0x237c0202fc1c20,[],[0x16a4a0e62906100819000a8,0x6a3a12512cc10101880188,0x163220a73254100819401c0,0x10952ca730c810081940444,0x16a4a0e6290620801c004a0,0x16a4a0e6094831001c404c0,0x10b30d25128e10101880604,0x1041ace62a9210081900620]),
(0xfe7f7ffe00000,[],[0x10732ca4188205241d00081,0xe62ac831040942817c0083,0xc522862081283ac0700087,0x128398a4188205a81d80181,0x14941c83104062ac1b00183,0x168398a4188204a81d00381,0x16a4a0e6290620801e40780]),
(0x271c00770f9c00,[],[0x16a4a0e6290620801cc0160,0x8659507188205241940181,0xe62ad03228410241840188,0x164525073144100c1d401c0,0xaa5990920c4101c1c80260,0x16a4a0e620c410141dc0460,0x16a4a0e6104a41801e004c0,0x1682a92720c410181a80620,0xeb428c520c410241a40640]),
(0x458436fb8040c0,[],[0xc54114938c4102c1b40160,0x14932ce82040311419802a0,0x1693a145310620801dc0310,0x16a4a027314831001e80380,0x16432907484031141980450,0x14b498e140c452001e80510,0x12b398aa408241801dc0580]),
(0x66c38f6160300,[],[0x16a4a0e6288241801a80150,0xe5428c920c4102c1b401a0,0xa742c8a30c410241b40290,0x1683a92530c410101bc04c0,0x16a3212520c4101c1980540,0xe54a166510620801a80700]),
(0x458436f3e84000,[],[0x16a4a0e6194810081b800e0,0x8b3212750c4101419002a0,0x16a4a067314810081e80310,0x16a4a0e6290620801ec0380,0x164320e95040311419004c0,0x14b4a0e3304052081e80510,0x14b4a0c7288241801ec0580]),
(0x4e00f737e60000,[],[0x8b2a0e3104064a819400c1,0x16a4a0e6288241801d402c0,0x8b320e3115410241900304,0xe65a08550c410241900310,0x16a4a0e6290620801f00380,0xe55a08100c464a81940481,0x16a424c520c4101c1e804c0,0xe952162098a41801d40580]),
(0x42e60779e02200,[],[0x16a4a0e62904100c1c800b0,0x10b3114919c410141a00150,0x6b2a0c93a8410101840290,0x12b398a45204100c1dc0308,0x14b4a0863944100c1ec0380,0x10a28ce932c410101840448,0x1044aca63a84100c1c80460,0x10a32d27190410141c004a0,0x1054a8e622c4100c1ec0508,0x16a4a0e6290620801f40580]),
(0xc6536cb80401e,[],[0x14b424e608c4520016002a0,0x1475a0a9304031100f80340,0x16851ca930c410100f804c0,0x16a4a0e130c452001600510])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_2 : OK 11 L12 (d11_0_2.map (fun x => x.1)) := bat_ok (by decide) d11_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x4b0275f7f00000,[],[0x8b320e5188204a819000c1,0x16341487324410281840128,0x16a4a0e43144100c1f002c0,0xe642d492904100c1c00308,0x16a4a0c520c4101c1ec0320,0x16a4a0e6290620801f80380,0xc75a12a188202901c40481,0x16a424a720c410181ec04c0,0x127428cb20c410141d40520,0x14b4a0e6104a41802000580]),
(0x4e00f7ffe00000,[],[0x16a4a083308203941ec0091,0x16a4a0a438c410181f80290,0x16a4a0e6290620801fc0380,0x16a4a0a4188203982000481,0x16a4a06209cc52002040580]),
(0x7ef8f80e38000,[],[0xc541d42080834ac1a40141,0xc7515041a44102c1a40148,0x16a4a0e62906208020804c0,0xe64ad0520c410281e00540,0x1683a923104c52002080700]),
(0x7ecfcf6180000,[],[0x109594c4188203a81c80141,0xc821d6928c4102819c0150,0x1683a92628c4101020804c0,0xe64ad0520c410281cc0540,0x16a4a0e62906208020c0700]),
(0xff8f70e000000,[0x6220025418e9],[]),
(0x25fc0105efc000,[],[0x10952cc5388201901c00091,0xca424eb28c410101cc0160,0xc53ad09508201901c00181,0x1675250520c410181f40190,0x1455a12638c410101f801c0,0x10a590c748c4101419c0260,0x1675212430c410141f40460,0x1263a14558c410101f80490,0x16a4a0e62906208021004c0,0xeb2a4ca40c410101cc0610,0xc74910a58c4101419c0620,0x1243216750c410141f40640]),
(0xfff00f1e00000,[0x73146440449],[]),
(0x43e607ffe00000,[],[0x16a4a0e6188202901f400a1,0x14b424a41882031c1f80281,0x14b4a0e620c410141fc0380,0x1665250720c4101420c0460,0x1693a14520c4101821004a0,0x16a4a0e6290620802140580]),
(0xff9f60c000000,[0x2224e1198a8],[]),
(0xffe01f3e00000,[],[0x16a4a0e620c410142180600]),
(0x27fc0007ff8000,[],[0x16a4a0e4188203142100141,0x1675250520c4101821401c0,0x16a3a50520c410182200600]),
(0x2feff800000000,[0x85088c71a500],[]),
(0x1feffff0000000,[],[0x107598a41882052421c0101,0x12859483104073282140103,0x168398a4188204a821c0301,0x16a4a0e6290620802240700]),
(0x3ffff000000000,[0x6438405124c8],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_3 : OK 11 L12 (d11_0_3.map (fun x => x.1)) := bat_ok (by decide) d11_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c11_0 : OK 11 L12 (d11_0_0.map (fun x => x.1) ++ (d11_0_1.map (fun x => x.1) ++ (d11_0_2.map (fun x => x.1) ++ (d11_0_3.map (fun x => x.1))))) :=
  (ok_append b11_0_0 (ok_append b11_0_1 (ok_append b11_0_2 b11_0_3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x145e60404be022de0,[],[0x316a4a0e6290231000080058,0x316a4a0e6290620800180061,0x316a4a0e6290610080280218,0x316a4a0e62906208002c0225,0x316a4a0e6290610080380264,0x316a4a0e6290610080440324,0x316a4a027314831000480384,0x14834a0e662d410080280c04,0x14814a0e662d431000080c40]),
(0x146660404ce01b2c6,[0x220248862d46],[0x316a4a0e6290610080300068,0x316152507314831000a00c40]),
(0x24c60046254dc01a9,[],[0x316a4a0e629062080000010a,0x316a4a0e62906208000c0114,0x316a490412a06730000001c0,0x316a0a5073148310001c0425,0x316a4a0e6290620800240431,0x8244a98b2a0673000000b00]),
(0x1f87e3f3f7ff8000,[],[0x18a41882c5a928380004003f,0x250731584188205a80100041,0x106208188398aa4ac0140043,0x10620818a4a0e62ac0200047,0x10620816a4a0e62b0014004f,0x10620814c4a0e62ac010005f,0x20e62a9241882062c01400c1,0x1cc522d431040943003400c3,0xc4102d4941cc523003c00c7,0x1cc522d4940c4103004000cf,0x2928398a41882062c02001c1,0x2507314831040b53003c01c3,0x2d4941cc520c4103004c01c7,0x2928398a4188205b001403c1,0x2503104073148b53004003c3,0x3128398a41882052c01007c1,0x316a4a0e6290620800040fc0]),
(0x146660404ce01968c,[],[0x316a4a0e6290611000300054,0x316a4a0e530c820800300068,0x298b28d24408e608000c01c0,0x298b41cc520c4102400c0243,0x14614a0e66116a1000300c40]),
(0x146660414ce0132c6,[0x400a0c95b144,0x11308b320e9],[0x316a4a0e629062080050002b,0x316a4a0e6290620800680183,0x250762d46290611000680c03]),
(0x2586004c0f1f9b300,[],[0x316a4904540ce10180000114,0x316a4a0e62906208006001c0,0x316a4a0e3118a10100640284,0x316a4a0e520c4101806c04c0,0x316a4a0e520c410180700940,0x302b52507314831000740b00]),
(0x146660414ce01168d,[],[0x316a4a0e6290611000540055,0x316a4a0e629062080058005c,0x316a4a0e62906208005c0068,0x250762d4530c80104050006a,0x18e812caa48c04604050006c,0x506608653a8895800580074,0x1cc8588a3029246040500078,0x202651562230e91800580095,0x5062a96c388891800580115,0x286c31d091056520005c0181,0x250728c4c32c805040500183,0x10e951562430061840500185,0x1c892a96c009061840500191,0x250762d4530c8110005c0214,0x316a4a0e6290620040500215,0x96531d095006c204050021c,0x250762d4530c82080054022a,0x250762d4530c81100058022c,0x2c45399001a54c2040500234,0x30430a0c72914b4800580238,0x298b41cc520c4102400c0243,0x9654848651c6c400058024c,0x316a310092a0623840500254,0x188062d4548d071040500268,0x2c450a4871994c4000580270,0x96531d095046c2000580285,0x114c399005a46508802c028a,0x58321d28508ab300054028c,0x9654808651c6c4040500294,0x2c45399011a54c2000580311,0x3043020c72914b4840500314,0x288c31d091816508802c0322,0x3023391222a14b3000540330,0x188028c4c4ad075040500381,0x250728c2c32c825000540382,0x250728c4c32c815000580384,0x21271944b230c15000580390,0x28ab404c411d83480058042a,0x1cc82298b00d2128802c0445,0x18e812caa48c24600058044a,0x10e90b06a41446580054044c,0x240412caa30ce86040500468,0x286c31d09105652000580483,0x10e951561430461800540485,0x286c31d0908965200054048a,0x2d8a424e1218a300802c048c,0xd6a310e16200512400c0524,0x200651562230e91840500581,0x28ab21d28105833000580582,0x154b0a0c761043480058082a,0x18e8511834ac0128802c0851,0x1cc8588a30a9246000580862,0x106608653a8895840500868,0x1c8960465129065800540870,0x2c4a298e8081841a400c0898,0xd4c399015a4452000580903,0x1c892a96c105061800540911,0xd4c399025a4252000540922,0x316a4a0e62848300802c0930,0x1062a96c388891840500981,0x154b39121620433000580982,0x18e850d824ac2428005c0c02,0x14624a0e66116a0040500c03,0x286c31d09101652040500c0a,0xd4c399005a4452040500c22,0x14614a0e66116a1000540c41,0x1462310096216a3840500c42,0x14624a0e66116a0800580c48,0xca2424e45998a0800580c60,0x10e951562430261800580c81,0x28ab400c411d834840500c82,0x1c892a96c089061800580d01,0x154b020c7610434840500d02]),
(0x10ffc0001f3effc00,[],[0x316a314891882041c0780221,0x316a290691040732007c0223,0x316a29069398410200800227,0x316a398a4188204a00880261,0x316a41cc5104041a408c0263,0x316a498a41882041c09802e1,0x314b41cc520c410240a403e0,0x316a41cc520c410240ac0c00]),
(0x143e302047b1061f8,[],[0x316a4a0e23142020c0380029,0x316a4a0873144100c08401a0,0x316a290623242041c0440249,0x316a4a0e43144100c0900258,0x316a4a0e620c410140940380,0x316a4a0e62904100c09c0488,0x316a4a0e620c410140a80920,0x250462d473144100c0840c20,0x250762d4620c410140940c40]),
(0x241e00543869180f8,[],[0x316a4a0e13148310006401c0,0x3169520a431c231000640288,0x2d892a8e82086101801c0434,0x1c284a98b314831000640b00]),
(0x207e00f0f01e7bfc0,[],[0x316a49483408203980b00111,0x258b50c4101cc5220034040f,0x250731483608205a807c0411,0x316838820518a41a40b40413,0x316731483524410200bc0417,0x3168398a4188205240c80431,0x316941cc520c410280d40433,0x2127330a41882052c0800471,0x316a49cc520c410200e404f0,0x314b398a448c410200980910,0x316941cc520c410280400b00]),
(0x143ec0181ff039c00,[],[0x316a4a0e6080622900480039,0x2507290cc080625a80080221,0x316a4a0e6104a41800c00380,0x316a4a0c520c4101c0cc0580,0x316a4a0c520c4101c0d80980,0x3164525073144100c0e00c18,0x316a4a0c520c4101c0ec0c80,0x316a4a0c520c4101c0f40d00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_0 : OK 12 L13 (d12_0_0.map (fun x => x.1)) := bat_ok (by decide) d12_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x146660414ce21328d,[],[0x316a4a0e6290611000b80055,0x316a4a0e6290620800c4005c,0x316a4a0e6290620800d00068,0x96531d0a48c24030058006a,0x316a4a0e6290620800dc0078,0x316a4a0e6290620800e80095,0x316a4a0e6290620800f00115,0x154b39121620433000d00181,0x24ab40cc011c815300580185,0x3043391212a14b3000dc0191,0x316a4a0e6290620801040214,0x316a4a0e629062080114021c,0x114c399005a46510402c022a,0x242450d8202ce83140e80238,0x298b28c06491071040f8024a,0x316a4a0e629062080120024c,0x316a4a0e6290620801280254,0x316a4a0e6290620801300262,0x96550d8649c240200580268,0x3043391212a14b3000f00270,0x114c399025a465080044028a,0x58b525073148310014c028c,0x3043391212a14b3001140294,0x3043391212a14b3001280314,0x316a4a0e62906208015c0322,0x3023391222a14b3000b80330,0x316a4a027314831001640382,0x30e8110a048d4b3041200384,0x3043391212a14b3000c40390,0x154b391216204330015c0445,0x10708c4c3114b494120044a,0x194b0952262064380164044c,0x2d8a424e2218a300402c0485,0x196c415420a46438014c048a,0x2d8a424e1218a3100044048c,0x154b39121620433001300505,0x24ab61d4010c813200580581,0x154b39121620433001200582,0x28e8010a248d6c3040f80584,0x154b39121620433000e8082a,0x96a49460618243a00240858,0x154b39121620433000f00862,0x14624a0e66116a0800dc0868,0x316a4a0e62906208019c0898,0x154b39122620233000b80922,0x154b39121620433000dc0981,0x154b39121620433000c40982,0x314b19927114810200240990,0x154b39121620433001040c02,0x14624a0e66116a0801140c0a,0x14614a0e66116a1000b80c41,0x14624a0e66116a0801280c42,0x288131d0900d651300c40c48,0x8162d4648d071140e80c81,0x154b39121620433001140c82,0x14624a0e66116a0800f00d01,0x154b39121620433001280d02]),
(0x2984068c4ce01b31e,[],[0x316a4a0e6290620800f80015,0x316a4a0e62906100801c0017,0x2d8951d010106628801c0035,0x316a4a0e6290620801080115,0x316a4a027314831001100183,0x316a4a0e1018a41881180185,0x20e953166290620801080215,0x2d8951d04198a10081180254,0x2d8950503114873001100270,0x316a4a0e3118a101011c0304,0x2d8951d010104530c01c0305,0x316a4a0e520c41018124030c,0x316a4a0e53104100c01c0314,0x298859d24198a2080090044c,0x298458ca23a4c10200440454,0x316a4a0e520c410181380470,0x31615250731483100144048c,0x1d0a4ad84198a10081180514,0x50a4ad83114873001100530,0x316a4a0e520c410181500580,0x316a4a0e3118a10101580584,0x2d8a0a12311487300144084c,0x2d8951d0100c452181380883,0x314b21461024c23a00440885,0x314b424e2098a4180090088c,0x202953167314831001100a03,0x20e953161018a41881180a05,0x2d8951d0100c452181500a40,0x2d8951d01018a31101580a44]),
(0x3c00e00f0f1e7bfc0,[],[0x31662a8834882041c0fc0091,0x3167328a448c410201000093,0x31662a9241882041c10c00b1,0x316a31483488203a010c0191,0x250732c41014836280800481,0x2d883a441010662a80c80483,0x2909398410148362c0bc0581,0x2d8941cc520c4102803c0780,0x2122080e6594836280800811,0x316208107490662a80c80813,0x2142081273148362c0bc0831,0x31662912838c4102803c0870]),
(0x143c704067f0001f8,[],[0x316a4a0873144100c0cc0380,0x316a4a0e43144100c12c0580,0x316a4a0e620c4101413408a0,0x250462d473144100c0ec0c40,0x316a4a0e620c4101413c0d00]),
(0x14c6c0031bc6c5026,[],[0x316a4a0e629023100140002b,0x316a4a0e6290610081480053,0x188028d895a0e20a80500055,0x154b3902c408690180d00215,0x316a28cc9220e01041280219,0x316a4a0e6290610081600228,0x316a4a0c520c470040680229,0x28ab21d020b0690180d00245,0x250728d86590020a80500251,0x250728d86590410280540254,0x2d8a19488324e01041280261,0x316a4a0e6290610081640294,0x58b52507314831001700298,0x316a4a0e62906100817802a8,0x2d8a424a4398610081780328,0x2d8a424a4398610081640344,0x302b4a8c541c831001700360,0x316a4a0e62906208018c0384,0x1045418693ad810281180388,0x885320eb1a58102811803a0,0x250728ccc22d401041280415,0x1ca452501331631001700494,0x2d8a42465398810080480498,0x256c41864388a10281180584,0x298b110c91a0e101401c0588,0x21271948b331401041280845,0x14e44a8cc405631001700944,0x316a4a0e6194810080480960,0x2d2c320e2190a10281180984,0x314b20868324e101401c09a0,0x18814a0ec2ad431001400c03,0x18834a0ec2ad410081600c04,0x14624a0cc22d470040680c05,0x18834a0ec2ad410081780c84,0x10c3424ab3b1410081780d04]),
(0x113e304067f0001f8,[],[0x316a4a0873144100c0d80380,0x316a4a0e520c410181340520,0x316a4a0e43144100c1540980,0x250462d473144100c0f40c40,0x250762d4520c4101813c0c80]),
(0x2466204323476431e,[],[0x2d4c094620192441c1300015,0x29653304349c280100dc0095,0x316a4a0e62840418816800d1,0x314b00ca20910649c1300105,0x316a4a0e6014831040240115,0x156a48983320070900dc0145,0x296c29d064906100816801c4,0x316a4a0e13148310016c01d0,0x86c3154b49c280100dc0215,0x54b008c3620853a41280225,0x316a4a0273148310017c022c,0x314b00ca20a0863a41300285,0x29663b064484081141480291,0x316a4a0e628c410101800390,0x316a0a507314831001380423,0x2d4c094620192441c15c0425,0x296c3212708c45200138042c,0x20e13314b48c4520017c0443,0x8666056a014e82241280445,0x186202c2a620853a41280485,0x4e84a98b3148310017c048c,0x316a4a0e628c4101019404c0,0x316a4a0e62840418819804c1,0x296c29d064906100819804c4,0x296c3050748c4520017c0823,0x2d4161843014e82241280825,0x2d4c09462018e82241300845,0x30624a8ab320070900dc0905,0x196a48d843a0410141480944,0x296c29d06484031101800950,0x1cc84a98b284041881680a11,0x1cc84a98b28c410101940a20,0x1cc84a98b284041881980a21,0x20c72b14b490610081980a24,0x20c72b14b490610081680b04,0x1c284a98b3148310016c0b10]),
(0x2706001f1f3effc00,[],[0x316a49488188203981740121,0x250521ccc188205a80880421,0x2924198ac104083ac0c80423,0x3167328a4188204a01840461,0x258b51cc520c4102018804e0,0x1d09618a4188205a80980901,0x312b51cc520c410201900b00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_1 : OK 12 L13 (d12_0_1.map (fun x => x.1)) := bat_ok (by decide) d12_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x246620432367e001e,[0xa03308a08d22],[0x2d4c094620192441c1280035,0x316a4a0e13148310006c01c0,0x316a4a0e628c410101b40940,0x1188524cb2840311c1400a30]),
(0x3c001e0f70e07bfc0,[],[0x30c55a8834882041c1a00091,0x20205246261cc522c1000093,0x30c55a9241882041c1a400b1,0x316a314834882041c1a80211,0x316a398a448c410201ac0213,0x314b31524188203a01a80231,0x316a4a083388203141b00291,0x2d88398a4188204a80bc0381,0x2ce6620a450c410241840690,0x218b524c520c4101c1b80780,0x24c520d07608205a808c0811,0x28a4080e660c4942c0d40813,0x310731564188205241c00831,0x316a3152838c410101cc0870]),
(0x3181064c73980331e,[],[0x2960424ec090662881200055,0x316a4a0e6290610081bc0094,0x2d884a8e1010662881bc0205,0x316a4a027314831001c40380,0x316a48d0731481008144044c,0xc8659d82424a102814c0454,0x20ec519631148102417c0470,0x316a4a0e520c410181d40700,0x1d06531610148312417c0843,0x106759981024a242814c0845,0x2d834a90101487308144084c,0x2d884a8e100c452181d40980]),
(0x24e600433347e001e,[0x55990408d42],[0x316a4a0e13148310007001c0,0x316a4a0e620c410141b404c0,0x1cc84a98b20c410141b40a20,0x1c284a98b314831000700b00]),
(0x303870383f7ff8000,[],[0x30e629163128204a01c80049,0x20202916312547330110004b,0x202029189188e652c1100059,0x30e659483128204a01d800c9,0x316a315241a04101c1e00248,0x1d09291431302032c17c0249,0x316a3152820c4101c1e80258,0x314b498a419c410201e002c8,0x298b41cc520c410241f40607,0x310720d62080c54a81c00641,0x30412906b5250730004c0838,0x3107315641a8410242040848,0x31073156a20c4102420c0858,0x3107598a41a84102421408c8,0x316a4a0e62906208022809c0]),
(0x31810740b3806331e,[],[0x316930c410150a21c1180285,0x316a4a027314831001d0028c,0x2d833244a2150101c1180294,0x316a48507314831001dc0540,0x2d814a903114873001dc0940]),
(0x143e704047f001df8,[],[0x316a4a0e3118202901e40049,0x250762d43118202901e40209,0x298b3a0c2080a41a40b00247,0x316a314831242041c1e40249,0x316a4a0e3118a10101f0024b,0x2d8a424e5080623101f00259,0x314b41cc520c410240b00278,0x316a4a0e520c410181fc0380,0x316a4a0e520c410182000580,0x2d8a424e2080a41982000980,0x250762d4520c410181fc0c40,0x250762d4520c410182000c80,0x21275b142080a41982000d00]),
(0x3c001e7070e07bfc0,[],[0x31662a8834882041c1ec0091,0x3167328a4484031201440093,0x31662a9241882041c1f800b1,0x298b20cc54882041c0900191,0x316a4a0e6290620802080470,0x3167328a448c410202100490,0x31673292520c4102022004b0,0x316a398a448c410202300590,0x2d862912838c410282280780,0x316520ce6508204a02400811,0x316208107518a41a424c0813,0x2d8208147314834242400831,0x31631054941cc52002600870]),
(0x13c60e80e03039df8,[],[0x316a310a80806249c1f000a1,0x316a4a0e6188202902180221,0x316a4a0e6188a101021c0223,0x316a4a0e6290201882240229,0x316a4a0a41882039822c0261,0x14c44a0eb1882062821802a1,0x21275b083314410281a002e0,0x316a4a062398202902380309,0x29696188341c410142340318,0x316a4a083398410142440908,0x316a4a083398410142480c08,0x3164525073144100c2500c80,0x316a4a0c520c4101c2580d00]),
(0xf831f8f00007bfc0,[],[0x310731483588205242340191,0x28e6080a45a5031300d40193,0x3107315641882052423c01b1,0x298b41cc520c410241b801f0,0x316a314834882041c2540211,0x250b31c41014836282000281,0x316a398a4188204a02640a01,0x316a3152838c410102800e00]),
(0x33010e98e700c61f8,[],[0x316a4a0e62904100c25c00a8,0x316a4a0e62902010c14c00a9,0x316a4a0e620c4101426c00b8,0x316a4a0833984101427400e8,0x316a498a41882041c1d40301,0x316a4a0e62904100c2840428,0x316a49cc520c410201ec0498,0x316620cea2a44102025c04a8,0x2d8849c83314410281e004e0,0x316a491073144100c2940700,0x316a4a062398202902980889,0x2d84524c541c4100c24c0898,0x316a4a0a4188203982a00901,0x31674a0c520c410281f80b00]),
(0x143e7040c07039df8,[],[0x316a4a0e41984101426800c8,0x1d282b0c41ac410282440288,0x316a3212520c4101c20002c0,0x250a5b0e2080a41980bc0307,0x14c441d21030625a82380309,0x316a4a0e3118a101028c030b,0x20e9531650806231028c0319,0x30eb5250520c410180bc0338,0x25483ad82080a419826404c0,0x30c541d22080835a82440901,0x20e953162080833142680c01,0x2d874254520c410182640c40,0x212653162080a419c2000d00]),
(0x10dec080980eddc20,[],[0x316a4a0e62902310027000a8,0x316a4a0e62906100827800d0,0x316a4a0e62906100827c0228,0x1c8960ca2520c102c0540254,0x316a4a0e6290610082880294,0x254762c83314410201bc02c4,0x28cb2a5031308101c1640344,0x18834a0ec2ad4100827c0c04,0x18814a0ec2ad431002700c80]),
(0x33010f806730c61f8,[],[0x29854a16620c4101c09401a0,0x316a4a062398202902900209,0x3169310622a14101c158020b,0x316a4a0a41882039829c0219,0x29874a1623142020c0440229,0x316a4a0e620c410142a80520,0x316a49cc520c410201f80580,0x316a491073144100c2c40618,0x316a4a0e62904100c2cc0628,0x218a5a4833144101c2140660,0x316a4a062398202902e00809,0x3164525073144100c2f00980,0x3164314623a4204282900a09,0x31674a0c520c410281ec0a18])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_2 : OK 12 L13 (d12_0_2.map (fun x => x.1)) := bat_ok (by decide) d12_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x10dec0849806ddc20,[],[0x1cc8594234a9820100580055,0x316a4a0e62904100c27c00a8,0x1c8960c454296101805400d4,0x10485b067524c10141980107,0x20051888a619613a41140145,0x316a4a0e6290231002a40228,0x316a4a0e6290610082ac0250,0x316a4a0e6290610082880294,0x254762c83314410201bc02c4,0x1c8960c45429610180b80494,0x254862ca43986100814c08c4,0x200552c836044649c1140905,0x18895b0a8504e31001580944,0xca05a888324ec0881280c05,0x254362cc541c810081700c84,0x18495b0a8510e100c1180d04]),
(0x107de100331e7b300,[],[0x316a4a0e3118a10102b00144,0x316a0a507314831002b40233,0x316a4a0e3118a10102b80244,0x10e91a141008ac32c0b80245,0x316a4a0e520c410182c0024c,0x1c89188ac3214102c0b80254,0x2d8a48c41020e52182c002c4,0x296860c41014873241c8030c,0x1ca44a183119610282b80344,0x2d486148730c410241c803c0,0x316a49483104083982d00c01,0x2d8a48408394831182d00c10,0x316152507314831002e40d00]),
(0x33010f1887c0c61f8,[],[0x316a4a0e6290201882bc0029,0x1d042886932d41030118002b,0x316a4a0e6290201882c80129,0x3169398a4188205201380161,0x1d04289233302052c1180229,0x316a4a083398410142dc0288,0x10a7328624ac204301700289,0x316a4a0c520c4101c2e80298,0x298b49c83314410200900498,0x316a4a0e6290620802300518,0x29282986c5904101c2cc0528,0x316a491073144100c3040560,0x316a4a083398410143080608,0x316a4a0c520c4101c3100618,0x152c52cc740c4101018c0628,0x218a5a4833144101c20c0660,0x2d8849c83314410281e80680,0x316a314833a4410202740688,0x316a4a0e6290201883240829,0x316a4a062398202903280889,0x316a4a041398a41803300898,0x316a4a0a4188203983400901,0x31474a0622916101830c0903,0x316a4a0623982029034c0909,0x2d865248341c4101424c0918,0x31674a14520c4101826c0920,0x250762965188202182fc0921,0x31674a1432144101825c0928,0x29275a0c520c410303100960]),
(0x107ec0908c067cf00,[],[0x316a4a0e628c410102d400ac,0x316a4a0e6290610082d800e4,0x1d4b42585304031102d40113,0x316a314e9404041882d80151,0x214b31d8928c410102c0022c,0x21275a864018ac0880dc0245,0x244430d483aca10301780264,0x154441ccb60c4102411c02d0,0x214b49586384031102c00303,0x244441d461840b2b01780341,0x302b52507314831002f40360,0x316a39905484031102c00413,0x316a2a50730c410102c0048c,0x1d4b29988490610082d808a4,0x152462cc740c4102815808d0,0x254862ce62906208027408e0,0x1d4b42585304041882d80911,0x1d0a5b125308241802740950,0x18895b0a8384031281580960,0xce90110a598ac0880dc0c05,0x2882199274040b2b01780c11,0x28823a12332ca10301780c84,0x21614a98638c452002f40c90,0x188a62ca740c4102411c0d20,0xd4941c4b614810181240e40]),
(0x3f8fe7f7ffe00000,[],[0x2507330a4188205a82ec0081,0x20e62b0831040a4ac0a40083,0x1cc5230620814942c0e40087,0x1cc522d4940c410300e4008f,0x20e6524a41882062c2f80181,0x1cc55a883104094301880183,0x25075a862080c52301cc0187,0x2928398a4188205b02f80381,0x2d4731483104094301900383,0x3128398a41882052c2ec0781,0x316a4a0e6290620803140f80]),
(0x131e1890e0066431e,[],[0x316a4a0e628c410102fc00ac,0x316a4a0e62906100830000e4,0x21275a8c50106c0880c40225,0x316a4a0e60948310030c022c,0x244430d656290101c1780264,0x1cc85952a60c801040580425,0x20aa1b049598e10102d804a4,0x2d8a0a50730c452002c004e0,0x316a4a0e1314831003200910]),
(0x24c60047274fc01f8,[],[0x316a4a0e6290201883180109,0x20e952d8620c4101425401c0,0x316a4a0e61882029031c0281,0x2505218623ac206282240429,0x258b51cc520c410201b00438,0x250732d8520c4102824804c0,0x2d4c3990520c410242680940,0x30ab31d2820c410282480a20,0x30cb5250720c410142540b00]),
(0x187fe000001e7bfc0,[],[0x250731483608205a81fc0311,0x316418820520e62a42500313,0x2d841a0e6288205242500331,0x316a49cc520c4102032c0c00]),
(0x107e60408c8663fc0,[],[0x316a4a0473148100c2880054,0x154b60cc13a0820240f00215,0x256c520e311481018110028c,0x154b60cc23a0810240b80294,0x298b41d2520c4101817c02b0,0x216c498e52040312833c0303,0x154b22187184023241680311,0x316a4a0e6290610083480314,0x2cec4a14520c410181ac0330,0x316a4a0e3118a10103500904,0x316152507314831003580c40,0x2d86424e1014831282d00c80]),
(0x3183810c031e7bfc0,[],[0x2967494c16204400c0f00055,0x316a48c48398a10103340114,0x316a4948838c4101833c011c,0x212a59483130c101c22c0134,0x212a598e42b04100c2240154,0x2d89520e3104062903340241,0x2d89520e52040311833c0243,0x250b510a63840c10c2240251,0x250b50c452040c31c22c02c1,0x292c584062a0e31103340414,0x29684840c110a638c2240415,0x29684840c30c4521c22c041c,0x292c58403120e521833c0434,0x316a4148730c41024100050c,0x18894040561d6312821c0514,0x290c5840311cc52241000530,0x2d8a08c49414873000d40603,0x188b5040540c4c3a428c0611,0x54c5948730c494000d40630,0x254b618a100c483903340841,0x2d49430c10148311c22c0843,0x2d4943041018e428c2240845,0x254b60c410148839833c08c1,0x31615250311cc52000d4090c,0x10ca59501030e312428c0944,0x282b61cc5225031000d409c0,0x2d8851cc5204031241000a03,0x10c84958100c475a821c0a41,0x214b60c41014873241000ac0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_3 : OK 12 L13 (d12_0_3.map (fun x => x.1)) := bat_ok (by decide) d12_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x145e60448b8982de0,[],[0x316a4a0e6290620803380025,0x2167530a64888100c1780027,0x316a4a0e6290610083440058,0x2d4c4a0e520c4101832400a4,0xc22224ea400ac32c11400a5,0x19074ad4c188a40043380125,0x286c1048931d0059415c0145,0x316a4a0e6290610083540148,0xc22500a4424ec32c1280149,0x304339128328a102c2d80158,0x154b39923209010301680207,0xc22224e85196c0141140225,0x316a4a0e62906100835c0258,0x316a4a0e6290231003640298,0x18e84902a12ca01b015c02a1,0x2d4c4a0e520c410182bc02a4,0x2d4c4a0673148100832802b0,0x148331d0962d420803380301,0x24443158a42ce100c1780303,0x28cb41d241844c0141140305,0x1cc85a983208290140c40309,0x24451918a42ce10181640318,0xc4562969320e40043380321,0x2cec4a1452086101814c0324,0x2c6c4a147314810082980330,0x106229d095a9810183240340,0x200551d241844c32c1140341,0x106229d095a9810182bc0344,0x304342967310a10242d80348,0x316a4a0e6290610083780350,0x10411b14b399090140c40425,0x146232d4c4112101c3480458,0x154b111271a0c10300b80498,0x148331d0962d4100835404a0,0x21272140a1844c32c12804a1,0x18853ad48608610242d804a4,0x316a4a0e62906100838404b0,0x2d4c4a0e4288c100c2c80818,0x3043390a642d210282d80858,0x314b41c85308610241180898,0x148331d0962d4100837808a4,0x316a28c464a0e101004408b0,0x2d4c4a0e4288c100c2bc0918,0x254839486605631002980924,0x2cec20cc54a1420802cc0930,0x1c853056c429231003280944,0x148331d0962d410083840948,0x25073086562d410100440950,0x144621d095a98100c2c80c10,0x2169188e4614c10283000c18,0x216753083488a10181640c24,0x144621d095a98100c2bc0c30,0x158352d2821cc10083640c44,0xd063a4822a9610300b80c48,0x1843290e8629610241180c50,0x148331d0962d410083440c80,0x148331d0962d4100835c0c84,0x20896296628c4101c3480c88,0x216931487608610282d80c90,0x1945424876086102c2d80ca0]),
(0x30c1c107e03039df8,[],[0x316a4a0e6290201883600029,0xc465a8a961c81020348002b,0x2967324ac190201201680129,0x25872a14b20c410181b00138,0x316a4a0c72142010c3600229,0x316a4a0a4188203983680281,0x1ccc524620810522c33c0283,0x3168215491882039818002a1,0x292b3308341c410141c002e0,0x296c424623902029828c0509,0x292b6188341c4101423c0518,0x250a62c62290203983680601,0x292c398201890522c33c0603,0x10a862c62524203981800609,0x198b5250720c410141c00618,0x2d8941cc520c410281a40680,0x250b398622902062822c0681,0x192752c642b0201201680829,0x310b3148351c410241b00868,0x212c52ce41882029828c08a1,0x30cb5250720c4101423c08e0,0x316a4a083398410143900908,0x2507628625902029821c0909,0x316a4a0c520c4101c39c0918,0x250a62ce620c410143900920,0x31474a1641882029821c0921,0x316a4a0e62904100c3a40928,0x250a62c833144101c39c0960]),
(0x151e185093806701e,[],[0x28cb41d202906c0881140095,0x20e96296430c410142fc009c,0x314b39128284031181b40160,0x316a4a0e60948310036c0320,0x20896296219cc10142d80494,0x316a48507314831003740940]),
(0x11e780033379e001e,[],[0x316a2a4c10110311c35c0045,0x216c2a5443040311c1800053,0x212719166614220281280055,0x216c4948100c4a31c33c0231,0x316a2a4c10110311c3440245,0x316a4a0e628c410103700250,0x104858cea4840c2981980251,0x212719166614410280b80254,0x214b4b0c100c4521c2c00270,0x28cb3948100c4943017c02c1,0x316a4948838c4101837c02d0,0x292b61068398a208020c030c,0x316a2a4c31110101c3640344,0x302b525073148310038003c0,0x256c40c4101487328110050c,0x316a29921010e21a035c0845,0x316a49483120e10183880904,0x316a49cc520c4102038c090c,0x316a498e3120810140480944,0x2d2a618a20906838021409c0,0x316152507314831003940c03,0x316a49483120e10183980c04,0x192520c410214c3ac1400c05,0x316a49cc520c410203a00c0c,0x2d0a6148100c473241d80d00,0x2cc748c45221810282c00d04]),
(0x14c6c0071fcec6000,[0x23130ab39006,0x2202cc329d84,0x220308331567],[0x316a4a0c520c4101c3c40c80,0x2d8a424833144101c3c40d00]),
(0x1464e0034fe603300,[0x413b06031165],[0x316a4a027314831003b00580,0x316a4a0e520c410183b408c0,0x316a4a0e520c410183b80d00]),
(0x143e5040879181fc0,[],[0x18853ad4c4242010c2d80229,0x2089629673142010c2d80309,0x2c8c4a1473144100c2740328,0x316a4a0e62904100c3a80490,0x316a4a0e62904100c3ac0c10,0x156431d096284100c3a80c40]),
(0x21e207330c7ff8000,[],[0x31451a4c10110b11c3780045,0x20e31114c304a04ac1200055,0x250c598ea2040311434c0150,0x29654a062604063901640151,0x292c5a0e5204031182f40170,0x250c58c4a3040521c34001d0,0x29674948100c4662017c020d,0x104b61521028e33203240245,0x3169418ea20c4101434c0450,0x152a5a062618e10101640454,0x316a4a0e520c410182f40470,0x316940c4a3148101c34004d0,0x2d8941483104073281ac0530,0x2d88394ca204031241580550,0x2d894148100c4732814405c0,0x316a1a50731481008380060c,0x3169418e3128810142980644,0x2d8a4a0e62906208024c06c0,0x1d2a594810198312017c0807,0x2d841152100cca3a03240845,0x286c5a507304052083800903,0x250c598e31040a2142980941,0x292b620e62882418024c09c0,0x254b60c410148831c29c0a01,0x254b6148311cc10201d00a03,0x2d8950c41020c521c29c0a04,0x30c848c4101d642a82fc0a05,0x2d8951483104073201d00a0c,0x254b618e100c482142900a41,0x2d89518e1020831142900a44,0x2d89518a2090683802c40ac0]),
(0x10fec0801ff039c00,[0x855002338966],[0x316a4a0a4080623983740301,0x316a4a0c520c4101c1540380,0x250662c832a84101c13c0c08,0x316a4a0e620c410143cc0c20,0x31665250720c410143d80c80]),
(0x99d863ccc618001e,[],[0x24c82040311d855a81400035,0x250621d85584031281400053,0x146941984580e20a80680055,0x188941d8558c41028140005c,0x192440c4101d855a814000c5,0x2d2c518a4188283800e00303,0x2d8950828398a41800e00530,0x316a49cc520c410203bc0700,0x316a4a0e2098a41800e00ac0,0x2d895148730c410203bc0b00,0x314b498a41a0e20800e00c0c,0x2d2c50c41014873203bc0d00,0x256a60403114873203bc0e00,0x316a49cc520c410203c00f00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_4 : OK 12 L13 (d12_0_4.map (fun x => x.1)) := bat_ok (by decide) d12_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x1266e0030fe603300,[],[0x316a4a0e6290620803c40380,0x316a4a0c520c4101c3b40540,0x2d8a424c31148101c3b80980,0x316a4a027314831003c80c80]),
(0x147e5040878181fc0,[],[0x30ea28d664a0410103ac0148,0x2167530891984101418c02a8,0x316a4a0e628c410103ac0490,0x316a491073144100c3cc0940,0x310a315674904100c3cc0c10,0x3164525073144100c3d00c40]),
(0x8fcf10780f039c00,[],[0x1d0c32462080a452c0700281,0x250c2ac8331c4102813c0288,0x15663a12c20c410283a80520,0x316a225073144100c3d80a80,0x316a4a0e620c410143d00c20,0x316a4a0e6104a41803dc0c80,0x250c52cc520c4101c12c0d00]),
(0x30c1c106e030315a9,[],[0x316a4a0e6290620803d4002a,0x1d09204c01296361419c0034,0x20c7491630804a61419c004c,0x4821b009428e55980dc0151,0xc465a8a961c814003480251,0x2caa09040498674300e80285,0x1d2830c8b100a153012802c1,0xc0662ca9508883841080485,0x1d04289411a4cb6001180505,0x4821b009428e55980c40511,0x48a59526100674300e80605,0x18683a44022ca15301280611,0x8752c2c299021a40dc0681,0xd820910a024e55980dc0851,0x14443a069504cb6001180885,0xd820910a024e55980c408c1,0x20ec188090948a5981200905,0x2ca93a002618640a80580911,0x1d0959586008640a80580941]),
(0x146466404fe603300,[0x413988028d4c],[0x316a4a067314810083b00380,0x250362d47314810083c80c40]),
(0x30c1c106c130315a9,[],[0x18683a44c22c0151419c004c,0x2d4641d81494830080e800aa,0x14cc52c433a488080178012a,0x5421b00b410a74981280138,0x15621992a020e46040dc022a,0x18683a44c22ca150019c0234,0x865952c1046752005002a2,0x1d2860c8b100a151812802e0,0x316a4a0e1314831003e00405,0x118030d0a124e55840dc0870,0x112110ceb6014829811408a2,0x20275a9236088530017808e0,0x20ac1880b09d444981140922,0x1d422ac2c324602200500930,0x10ac52c02324683840e80960]),
(0x1fd87300f79e0000,[0x41028a441867],[0x254c598a8384031101700053,0x188941d8558c410282700150,0x24cc5148312ce102036c0a04,0x250c5948730c410281dc0e00]),
(0x109c584063b80401e,[],[0x316a4a027314831003b40380,0x31064ace1514831003b40510,0x2567620ca094831003b408a0,0x250162d46394831003b40c40]),
(0x301919508c267fc00,[],[0x2caa090e3608093200e80055,0x316a4a0e6094831003e402a0,0x2d8a41cc520c4102411c04d0,0x10a73292b604031201700550,0x316a4a0e628c410103e80620,0x188b4a0ec50c410142d4081c,0xc4b4a08c51cc10143000854,0x186b49148384026141780911,0x31474a08312ca10183000914,0x292562d0730c410102f40950]),
(0x30616140b09818cde,[],[0x2caa091801192341c0e80215,0x314b4246101cc52081d00283,0x312b19942384082901180291,0x296c2a5073040311038c02b0,0x2d8a41cc52040312412404c0,0x1989429631040521c30c0603,0x152619041030e852c1780605,0x152c52d0101cc31103a0060c,0x316152507314831003ec0940]),
(0x149c784073d80001e,[0xc038c452054c,0x53282221d03],[0x316a4a027314831003b80380,0x21215b14638c452003b80c40]),
(0x3182194083e060cde,[],[0x10093a961614c810c0dc0215,0x21272314102c4530c3480285,0x310a5a42520c473003a0028c,0x20ea4b165204031181240303,0x20ea33165204031241240580,0x29872250b1040530c3480611,0x52a5a183114873003a00630,0x316152507314831003f00940]),
(0x227e00b0709e03fc0,[],[0x314b324a41882041c0a80181,0x316a4a0e628c410103f40250,0x2d8731065488204282cc0451,0x2d8a3a50520c410182300470,0x2d87324a4188204282a80481,0x316a4a0e520c410183f80580,0x316a4a0a730c410103fc0980,0x316a4a0e628c410104000a10,0x316a4a0e520c410184040a40,0x30ab5250730c410104080b00]),
(0x3181870cc31863fc0,[],[0xca4304085312712c3840015,0x10c329c4c4a14102c3840054,0x4821812851cac32c0c40055,0x2d2a6204531c610103540154,0x296839983114810241380170,0x310b48405218e312816c0207,0x1d0b504042a46c1181780215,0x10c3288e9621610283840254,0x31693840520c46428138040d,0x298b48407194c81103540415,0x316a48828398a4180304050c,0x10c53840862d231283280514,0x292c590662a0e20803040530,0x212c5040520c4b31c37c0601,0x218b4948311cc10283a00603,0x316a49483120e10184100604,0x250b3040311d842a82d40605,0x316a49cc520c41020414060c,0x192c5040740c4b2143700611,0x212c58c453288101c1700614,0x1d4c58c49414810183800630,0xca4304085a5823a83840815,0x2d4743049190a10181780854,0x2d2c40c463948102816c08d0,0x31675040522503118380090c,0x292c5840838c452184100910,0x31684840a214c311c1700914,0x292c58403114873204140930,0x31484acc31148101c37c0940,0x31464ac8311d010143700944,0x29053112c38c4102c2d40950,0x2d286040730c452283a009c0]),
(0xc7be1f000007bfc0,[],[0x308341cc5588204a82140191,0x250720cc5608205a80840211,0x3149598a440c4101c4040290,0x316a290e648c410204080a10,0x316a3152838c4101041c0e00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_5 : OK 12 L13 (d12_0_5.map (fun x => x.1)) := bat_ok (by decide) d12_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x1e078038380e39df8,[],[0x1cc523163128204a040c0049,0x40312547321652303a0004b,0x1cc522d8a1882042440c0059,0x1ccc594810246252040c0109,0x1ccb614810214312440c010b,0x40950c4b290e64303a00119,0x40849cc3130a452c16c0149,0x18ac4a0e41ac4102823c01c8,0x18a83b122080835a823c0341,0x82c5a928398a418041803c0,0x20e41a562080c553039c0441,0x1d041a582081462ac39c0443,0x1943124e5220205b033c0449,0x20e9590662a84103039c0508,0x194938c4102ca443033c0509,0x1d096106a3144102c39c0518,0x316a4a0e520c410184200540,0x20a63a562080835303900541,0x20a9598e41a8410303900548,0x292c5882520d073001f40c07,0x40311cc9430a45a82b40c09,0x1cc1014831298942c2b40c0b,0x1cc52040c4a06252c2b40c19,0x29220b168398a41801f40c38]),
(0x1fb8fc73871c0000,[],[0x250b31582080833a812c0241,0x1d0920d862a84102c0600248,0x31683994520c410243dc0a40,0x316a4a0e6290620804240e00]),
(0x3ffe00f0f1e00000,[0xc70148140c49],[]),
(0x141e6048c05838fc0,[0x3208c95b141,0x41accc0a4e2,0x1201a986110a1],[]),
(0x141e6048c45018ee6,[],[0x18e852d89114230100500069,0x94759521620c301005000d1,0x30c84ac853886102819800d4,0x2cc9628e5220231002fc010b,0x24ab41cc2029832041140129,0x96551c29321830100500225,0x144b419871a4810281980234,0x528330875a8a31002fc0283,0x316a2a00649c432041140285,0x30a85a8c011d232041140291,0x114859925604e31002d40294,0x1d4c4242b298831002fc0303,0x18e852d89114032041140311,0xea415824acc32041140321,0x242832c87628a31002d40330,0x2d8a324a70a0831002fc040b,0x25072ac46628032041140449,0x1d0953161218a31002fc0483,0x194b3a12c014432041140485,0x1053a84c32d2320411404c1,0x150a099844ace31002d404c4,0xd02324e462ca10281980868,0x96551c09321832041140909,0x25072ac46628230100500911,0x1d4b4052c298831002d40928,0x10485a583398a10281980930,0x24ab41cc20a9830100500c05,0x94759520620c32041140c09,0x1d6249865620810281980c44,0x1d0152d89218a31002d40c48]),
(0x14666040c0467b3c0,[0x4148d8051964,0x90a986188a4],[0x3161525073148310043c0c40]),
(0x14366048c15031789,[],[0x5062896760d44024058006a,0x194b3a1216148310019c009c,0x96530d09500e123011400d1,0x316a4a0e62906208042800e2,0x158852ce4198020a405800f0,0x24ab41cc2028640b0114010e,0xd6938886520ac0802d8012a,0x286c32d09114e120019c0249,0x56a490e6281021b01140285,0x5281b0445a8e62802d80286,0x1d4c290cb405221803000291,0x147595216208330805802a2,0x158452c281a4023980e802b0,0x25072ac06628640880580305,0x94860c255a4c72002d80306,0x5245a8a71b0404180e80311,0x1c0a224232ac483301140322,0x24281ac44628e62803000330,0x2d8a324a70a083100300040e,0x1c892896160d480180e8044a,0x110911c6152d853002d80485,0x194b3a121014831301140486,0x150a099824ac643802d804c1,0x18e800ca95316120805804c2,0x258341cca2896408019c0512,0x192b214e3428416002d80851,0x10a0104685a8c93b01140868,0x1d4b290cc424221802d80870,0x194b38d2c215011004280905,0x110c3814530d61124058090c,0x1cc85a8a11b0402240580911,0x316a304a74a0831002d80928,0x20051984452c274b01140930,0x4ea49160430a61880580c05,0x2c69114e06110a0980e80c0c,0xd4008887595264301140c41,0x110111c69531653003000c48,0x21851984452c2748019c0e20]),
(0x14666043c046633c0,[0x2202ccc224e3],[0x316a0a5073148310043804c0]),
(0x380180271f4efe000,[],[0x316a4a0e6104a418042c0160,0x316a4a0e6188202904300181,0x316a4a0e6188202144300241,0x156661d2820c410283cc0520,0x118b525073144100c4340700,0x2ca74998820c410283cc0860,0x308942d473144100c43408c0]),
(0x1864c680533e67000,[0x222a987200c3,0x41514c718184],[]),
(0x3801802b174edc020,[],[0x316a4a0e6194810084300160,0x316a49d05218610084300188,0x3169520e428cc10084300244,0x316951d03310a10084300290,0xcc93a90c590a10084300700,0x186a424ec5948100843008c0]),
(0x6799e3f3f6180000,[],[0x106b498a8608203a83100111,0x14896040a41cc312c1d00113,0x148c5a92838c410184400150,0x106959548308203b026c0151,0x18a95a0e41882053030401c1,0x316a4a0e628c4101044403c0,0x256629068388205303040431,0x2d241a186288203a83100441,0x25852290101cc312c1d00443,0x3165220ea48c410184400450,0x25641a0c5508203b026c0451,0x316a498a41882041c4480501,0x316a49cc520c4102044c0503,0x18eb49068608202a83080511,0x2d263a184188202a83080541,0x310531d6920c410283f40550,0x2d252218730c410282300740,0x292c598a838c410104440c30,0x148b49cc860c410282300d10,0x316a4a0e6290620804500f00]),
(0xf80fe7f0f1e00000,[0xa70188340829],[0x212c31483388205a81540211,0x1927520410148362c42c0281]),
(0x18c4ce80673ec6000,[0x6209caa3100c,0x2312987200c5],[]),
(0x6394ed8b801001f8,[],[0x316a4a0e43144100c4540540,0x312b4154720c410181340680,0x312b4194720c410141340980,0x2d89520873144100c4540a20])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_6 : OK 12 L13 (d12_0_6.map (fun x => x.1)) := bat_ok (by decide) d12_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x7c1f03f3f0e38000,[],[0x148b48c41030e64284140109,0x1cc960c4522d0102838c010b,0x1cc950c4b2902043038c0119,0x18ac5a9220808341c4580141,0x18ab625420810419c4540143,0xc4b49d01030a43284100149,0x20eb498a41b04102830401c8,0x20ea4b1662906208044403c0,0x2d241a182080c53a82e80441,0x25641a142080e62b02e80443,0x21841ad2629c410282e80448,0x28c52310102c623a430c0449,0x21441a567314410302e80458,0x292c598a41a04101c4580508,0x1d0b48c45218206284100509,0x254b618a820c4101c4540518,0x2d263a182080832a82dc0541,0x21863ad24194410282dc0548,0x218732d22080a41a83300740,0x18ab4a0e2080836283040d01,0x316a4a0e3104c52004440f00]),
(0x11999ecc3f6180000,[0x83100e830585,0x41200a640d47],[]),
(0x598e68f4f8003300,[],[0x2d89520273148310044c0580,0x316a4a0e31040629045c0601,0x316a4a0e31040621445c0901,0x316a485073148310044c0a40]),
(0x599e08fcc001b300,[],[0x316a4a0e100c452183c00503,0x258859d43114810183b40680,0x2588599431148101c3b40980,0x316a4a0e6290620804600a40]),
(0x380180381f70f9c00,[0x22015432216c,0x22015032298b,0x231100b628a8,0x221808b628a8],[0x118b525073144100c4680700,0x308942d473144100c46808c0]),
(0x380180381768d8c20,[0x2010c8c5a0aa],[0x316a4a0e6290231004640188,0x2d883a926284831004640244,0xcc74a9042ad810084640700,0x186a41d242b16100846408c0]),
(0xc18e63f707860000,[],[0x316a4a0e62882418046802c0,0x18e952085584031304640310,0x18e9520856040312c4640490,0x2d883992520c4102843c0a40,0x1d0a4ad86290620804680e00]),
(0xc78fe7f70e000000,[0x64088e649408],[]),
(0x147e60404fe003fc0,[],[0x316a4a0e62882020c46c0051,0x250762d462882020c46c0211,0x316a290664882041c46c0251,0x316a4a0e520c410184700270,0x316a4a0a730c410104740380,0x2127628c520c4102c4040580,0x314b424c520c4101c3f80980,0x250562d4730c410104740c40,0x3146424e520c4102c4040c80,0x21266296520c4101c3f80d00]),
(0x3ff1e7070e000000,[0x43090c741409],[]),
(0x20fe00e0e03effc00,[],[0x314b314891882041c4700121,0x2d8731489188204282200421,0x2d88398a9104041a82c40423,0x2d87324a4188204282100461,0x2d8a49cc520c4102020804e0,0x316a498a820c4101c4780920,0x312b51cc520c410204800b00]),
(0x18ffc000003effc00,[],[0x250521ccc188205a84740321,0x31673292820c4101447c0c00]),
(0x12c70020577101c38,[0x223ad032a980,0x413a16351580],[]),
(0x12c70024577100c38,[0x413a16351580,0x600b0ab41cc2],[0x302b52507314831004840380,0x150c51c8b1a4c10084840980]),
(0x258086af738060300,[0x644004159989,0x1310e241583,0x81ac26208a9,0x60946811167],[0x316a4a0e628c410104840610]),
(0x119f00402fe078300,[0x221a966400a4,0x221a966410a0],[]),
(0x129f00204f6703300,[0x41014673114b,0x643ad0012981,0xe0510a240563],[0x150c51c8b484031184840310,0x316152507314831004880c20]),
(0x59e06ac708078300,[0x804256309982,0x1002056648ca2,0x2424a121943],[0x316a4a0e3314810084880b00]),
(0x380060c08f61783c0,[0x6112d840190a,0x441996162140],[]),
(0x380060c00f313a1c0,[0x430a14061166,0x6112cc053104,0x430988062d48,0x430b16442806,0x411a9862200b,0x43091005998a],[]),
(0x380070c08770f9c00,[0x23100a45b148,0x430a984580a8,0x8050cc50a582,0x430290123165],[0x198b5250720c4101448c0700,0x2d84429273144100c4a008c0]),
(0x3c3311f608e01c00,[0x230256229d84,0x221812561c8b,0x620a4e4580ac],[0x316a4a0873144100c48c0980,0x316a4a0e6104a41804900e00]),
(0x3801802f1f5efc000,[],[0x316a4a0e628c410104940160,0x316a4a0e62882020c4980181,0x316a4a0e6288201904980241,0x316951d0530c410104940290,0x1d28618aa20c4102c4000520,0x114c2a0c748c4102c4000610,0x14c93a90c58c410104940700,0x24e62a18a20c4102c4000860,0x2888330a748c4102c4000890,0x18aa424ec58c4101049408c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_7 : OK 12 L13 (d12_0_7.map (fun x => x.1)) := bat_ok (by decide) d12_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0xf00fe7f1f3e00000,[],[0x20a44ace61882053023000e1,0x198b5250720c4101445001e0,0x250c290e61882052c3f80221,0x1927520a41882062c4940281,0x250c398a41882052c3fc0a01,0x316a4a0e620c4101449c0e00]),
(0x380060c00f2760f00,[0x32314132c48,0x20131643a865],[0x58b52507314831004a80700,0x2ca6424ec50c410104a40830,0x2cc54314938c410104a408c0]),
(0x238106f33f1860000,[0x222a06031187,0xa609c6041162],[0x316a4a0e6288241804a001c0]),
(0x39be13c031e60000,[0x62a42340887],[0x31285a8e41882628048c02c0,0x316a4a0e520c410184a40540,0x212c3a964198a208048c0980,0x312a59cc3114810204880a80]),
(0x11bf00402fe078200,[0x620a966200a8,0x61510a640162],[]),
(0x117f00401fc6e4000,[0x83128050ad06,0x4132c64028a7,0x641140a0990b],[]),
(0x213980e79f00c6000,[0x23120a432c07,0x430a16530087],[]),
(0x1387000f707e78000,[0x641158132560,0x241b0cb49402],[]),
(0x11ff80003f7ff8000,[],[0x316a315241882041c4ac0241,0x250a29163104073302200243,0x314b418a4188203a447802c1,0x314b41cc520c410244b003c0,0x316a41cc520c410244b40c00]),
(0x27003ef87f0e00000,[0x622818131147,0xa4180c760502],[0x316a4a041398a41804d00b00]),
(0x3801803f3f7ff8000,[],[0x316a4a0e4188203144b80141,0x1d28618a41882052c4780501,0x1d8b5250520c410184bc0700,0x24e62a1841882052c4780841,0x30e942d4520c410184bc08c0]),
(0x11c70007587f38000,[0x625998120125,0x4332d2128184,0x2218164618a9],[0x316a4a0e6104a41804d40980]),
(0x123f0038477fc0000,[0x85005861a562,0x22018e322965,0x855858618122,0x62590e128146],[0x30eb5250520c410184d00380,0x316a4a0e520c410184d408c0,0x31265a90520c4101c4900c40]),
(0x7f9feffff0000000,[],[0x2507618a4188205a84c00101,0x20e6614831040a4ac4b00103,0x1cc559062081494302080107,0x2928398a41882062c4c40301,0x2d4941483104073304bc0303,0x3128398a41882052c4c00701,0x316a4a0e6290620804c80f00]),
(0x25801ebf738060000,[0x22280833a186,0x41218328526,0xc50a0e018964],[0x316a48507314831004cc0a40]),
(0x22c10edf3f4100000,[0x612190201d85,0x22220c339580],[]),
(0x27003ee77f3000000,[0x62094c762004,0x4309d8531008],[]),
(0x217980ef9f0084000,[0x61218a238168,0x64088e62810b],[]),
(0x25809ebf7f8000000,[0x43090a63a00c,0x620a0e4330a0],[]),
(0x27003effff0000000,[0x43094e861804],[]),
(0x23c10ebf7f8000000,[0x412810339186,0xa419c060a162,0xa61900740562,0x622840831187],[]),
(0x2079e0ffff0000000,[0x444002339566,0x1061940720981],[]),
(0x3fbe1f00f1e00000,[0x8208ce65140b],[]),
(0x3fb3f9f60c000000,[0xa40886741809],[]),
(0x12ff00205f7f00000,[0x4522961018e3,0x430948b51807],[]),
(0x21f980ffff0000000,[0x44284c338168],[]),
(0x7ffc01f1f0000000,[0xa4188e059901],[]),
(0x13ff00007ffe00000,[0x47090a61a80b],[]),
(0x7ff803f3f0000000,[0x2640c8501d62],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_8 : OK 12 L13 (d12_0_8.map (fun x => x.1)) := bat_ok (by decide) d12_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0xffbffff000000000,[0xe34888628028],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_9 : OK 12 L13 (d12_0_9.map (fun x => x.1)) := bat_ok (by decide) d12_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c12_0 : OK 12 L13 (d12_0_0.map (fun x => x.1) ++ (d12_0_1.map (fun x => x.1) ++ (d12_0_2.map (fun x => x.1) ++ (d12_0_3.map (fun x => x.1) ++ (d12_0_4.map (fun x => x.1) ++ (d12_0_5.map (fun x => x.1) ++ (d12_0_6.map (fun x => x.1) ++ (d12_0_7.map (fun x => x.1) ++ (d12_0_8.map (fun x => x.1) ++ (d12_0_9.map (fun x => x.1))))))))))) :=
  (ok_append b12_0_0 (ok_append b12_0_1 (ok_append b12_0_2 (ok_append b12_0_3 (ok_append b12_0_4 (ok_append b12_0_5 (ok_append b12_0_6 (ok_append b12_0_7 (ok_append b12_0_8 b12_0_9)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x24c3001184b4ce0032c6,[0x4103167434c9],[0x6b16a4a027314831000380380,0x4052a5b587314831000381600]),
(0x1fc3f8fe7f7ffe00000,[],[0x31483105ac5a928380000007f,0x52507334a41882062c0040081,0x4a0e62b4831040b5300080083,0x20c41035073156a4b000c0087,0x20c410316a4a0e62b400c008f,0x4a0e62b16a20c41034008009f,0x4a0e65a8a4188206b00140181,0x41cc562c831040a4b40180183,0x398a462c620814943401c0187,0x398a462d4940c41034020018f,0x5a928398a4188206b00300381,0x52507314831040c5b403c0383,0x62d4941c62080c52340480387,0x5a928398a4188206340140781,0x62d07314831040a4b40500783,0x6a928398a4188205b00040f81,0x6b16a4a0e6290620800681f80]),
(0x1473301009ce006e3cc0,[0x41028693b16d,0x224b14022da3],[0x6b02b52507314831000741880]),
(0x24c300118434ce00168c,[0x40624e609168,0x20120ed4ac6c,0xe013161334a4,0x18011d21220a6],[0x6b16152507314831000100843]),
(0x107ff00001f1f3effc00,[],[0x5b584188204a0e62a8008041f,0x6b1673148a188204a00240421,0x6b1631040a314883a40280423,0x6b1631040a41cc522402c0427,0x6b1673148a48c41020034042f,0x6356629107188205240280461,0x6b16520d28104073280400463,0x6b16520d28398410280440467,0x63568398a41882052402c04e1,0x63567308202906942804404e3,0x6356918820398a452003405e1,0x6ad8941cc520c4102800807e0,0x6b16941cc520c410280581800]),
(0x27830003e1f1f3effc00,[],[0x6b16a314891882041c04c0221,0x525073148c188206ac0280821,0x6b1282906b104073280540823,0x6b1282906b3984102805c0827,0x6b128398a4188205a80600861,0x6b14941cc5104041ac0640863,0x6b107598a41882052406c08e1,0x5358b41cc520c4102401809e0,0x62da8398a4188204a80341201,0x6a98b41cc520c410240501600]),
(0x145b3010096e012aba01,[0x804b14112da3,0x204954b190cc,0xb49541190c2],[]),
(0x298201a3098e006c50e6,[],[0x6b16a4a0e629023100070002b,0x6b16a4a0e6290610080100053,0x6b166204ea2a5031000700303,0x6b16a4a0e62906100807804b0,0x6b16a4a0e62906100808404c4,0x6b16a0a5073148310009004e0,0x6b16620cea2a5010080780614,0x6b16a4a0c7194410100100630,0x6b1672910a305231000900644,0x6b16a4a0e6290620800a40894,0x6b16a4a0e6290610080ac0898,0x6b16a4a0e6290610080b008a8,0x6b16a4a0e6290610080b408c4,0x4a14620ceb2b58100808408e0,0x6b16620cea2a5010080ac0914,0x6b02b52507314831000c00918,0x4a14b6b0e6290610080780a30,0x4a14b6b0e6290610080840a44,0xa54b6b107314831000900a60,0x6b16620cea2a5010080b00b04,0x20ccb6b0ea2a5010080ac1094,0x525616b107314831000c01098,0x5256729101335831000c01114,0x6b16a4a027314831000dc1118,0x204cb6b0ea2a5031000701403,0x20ccb6b0ea2a5010080b01484]),
(0x3c007003e1f1f3effc00,[],[0x6b0e65948a188204a007c0121,0x6b107598aa104041a408c0123,0x6b0e65a8a4188204a00940161,0x6b1673148a188204240940321,0x52507618a4188206ac02c0901,0x63528514831040732c05c0903,0x52568398a4188206b006c0b01,0x6354941cc520c4102c03c0f00,0x4a8c5220ec188206ac02c1021,0x6b0a41a50a1040732c05c1023,0x4a8c522d07188206b006c1061,0x6b0e62a92820c4102c03c10e0]),
(0x24c3009184a4ce00b685,[],[0x6b16a4a0e629062080080001d,0x6b16a4a0e6290620800880119,0x6b16a28c46491070800800189,0x6b16a4a0e6290611000980215,0x6b16152507314830080100229,0x5b1a1424e4198a25000800234,0x5b1a1424e4198a250008802a4,0x6b16a28c26491071000980381,0x5b1a1194444192750008003a0,0x41d2a5b586290620800880419,0x6b16a4a0e62906208009c0458,0x6b16a4a0e6290620800a00462,0x6b16a48507314831000a80470,0x41d2a28c46591ac0800880509,0x6b16a28c464910708009c050a,0x6b16a31067494281000a80522,0x6b16152507314831000b4084a,0x49d01194446996c5000a0084c,0x6b16a4a0e6290620800b80854,0x5b1a24a90521cc30800b40862,0x41d2a28c46591ac0800a00870,0x49d016ad84198a25000a0088a,0x4a0226ad8521cc35000a8088c,0x49d016ad84198a250009c08a4,0x41d2a5b5862906208009c0918,0x41d2a5b586290620800a00922,0xa12a5b587314831000a80930,0x6b16a28c46491070800b80982,0x5b1a1424e4198a25000a0104a,0x5b1a20a50521cc35000a8104c,0x5b1a1424e4198a250009c1064,0x5b1a22186509d285000a8108a,0x5b1a1194444192750009c10a2,0x49d016ad84198a25000881224,0x49d01194446996c50008812a0,0x188aa5b586491070800801409,0x188aa5b586491070800b81442,0x184aa5b586491071000981601,0x288616ad84419275000801620]),
(0x144f3010893e0109bf00,[0x41a8493856d,0x416148940d60,0x32344c52507,0x224946c0110b],[0x6b16a4a0e6290620800bc004d])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_0 : OK 13 L14 (d13_0_0.map (fun x => x.1)) := bat_ok (by decide) d13_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x145b3010296e010aba09,[0x604882c2150b],[0x6b16a4a0e6284831000c400b1,0x6b16a4a0e6290620800c800b2,0x6b16a4a0e6290620800cc00c2,0x5250d62cc70804520c0bc00ca,0x6b16a4a0e6290620800d000d2,0x6b16a4a0e6290620800d400e2,0x6b16a4a0e6290620800d800f0,0x6b16710546290694000c80131,0x6b16710546290694000d80231,0x6b16710546290694000cc0301,0x52506291a70804c58c0bc0309,0x6b16710546290694000d00311,0x6b16710546290694000d40321,0x5250d62cc7104652000cc0430,0x6b16a4a0e62904100c0bc0431,0x5250d62cc7104652000d00432,0x5250d62cc7188850800c4044a,0x5250d62cc7104652000c80452,0x5250d62cc7104652000d80462,0x5250d62cc7104652000d40470,0x6b167081462904940c0bc04b0,0x3840d62cca4a04520c0bc04c2,0x6b16a4a0e6290620800e804e0,0x52506291a71046c5800d00530,0x6b16710546290694000e80621,0x52506291a71046c5800d40630,0x6b16a4a0e6290620800f40648,0x6858b52507314831000f80660,0x38406291aa4a04c58c0bc0701,0x52506285a71888c5800c40708,0x52506291a71046c5800c80710,0x52506291a71046c5800d80720,0x3882d62cca4a0652000c8084a,0x3148a4a0ed62c620800d008c2,0x6b16a4a0e6290620801100a50,0x314871054d62c694000d00b01,0x38826291aa4a06c5800c80b08,0x3882d62cca4a0652000d8104a,0x5250d62cc7104652000f410a1,0x3148a4a0ed62c620800d410c2,0x3882d62cca4a0652000e810c8,0x5a92d0b0e8188862800f810e0,0x5250d62cc7104652001101122,0x314871054d62c694000e81209,0x5a927315a8188816000f81221,0x398ab5250d0b0831000f81248,0x314871054d62c694000d41301,0x38826291aa4a06c5800d81308,0x3882d62cca4a0652000cc1808,0x3148a4a0ed62c4100c0bc1809,0x3882d62cca4a0652000d0180a,0x3882d62cca4a0652000d41848,0x3142a4a0ed62c831000c41881,0x3148a4a0ed62c620800c81882,0x314870814d62c4940c0bc1888,0x3148a4a0ed62c620800d818c0,0x314871054d62c694000c81901,0x38826291aa4a06c5800d01908,0x314871054d62c694000d81a01,0x38826291aa4a06c5800d41a08]),
(0x14633010098e00e64d18,[0x2259c6a2a5a0,0x22031696a8a3],[]),
(0x3c000781ef0f01e7bfc0,[],[0x69ccc59483508204a00e00111,0x4906b508206a0e62b008c0113,0x6a0ec598a4188205240e40131,0x6b16730820494835200e00411,0x6b16838820518a41a40e40413,0x4ad441a0e6288206b008c0431,0x6b16a49483408203980ec0511,0x6352838c41018a45a806c0701,0x620ed498a458c4102806c0d10,0x4b58b51cc520c410200f00f00,0x6a92c58c4101cc522001c100f,0x52507314836882062c0401011,0x59066288206a0ea4b00641013,0x6a5073148362c410281001017,0x598a41a0ea488206b00641031,0x6ad4941cc520c4103010c1033,0x69cc942c41014836281001071,0x6b16a49cc520c4102001c10f0]),
(0x144f3000893e008bae20,[0x414b0041ad05,0x41610a900d68],[0x6ad89520c5390610080dc04c8]),
(0x31c1c07000f0f1e7bfc0,[],[0x6a0e62b083588205240fc0091,0x6a507330a458c410281040093,0x6a0e62b1641882052410800b1,0x6a0ec31483588204a81080191,0x6b167328a4188204a01180481,0x6b1683a841018a41a41200483,0x6b1662a8834882041c1280491,0x6b16a398a4188204a01340581,0x69cc520d28508205b01000c11,0x598a208083629283b40640c13,0x6a50520d87308205a813c0c31,0x5b58941cc520c410281440c70,0x5250733041014836ac0441081,0x6a9283ac41010662b01301083,0x6a50c398a4188205a81481181,0x698ac5a92838c410100481380]),
(0x303d80600f0f01e7bfc0,[],[0x69ccc59483508204a01140111,0x6b16a498a440c4101c11c0510,0x5a50d60c4101cc52280f00c0f,0x6a50731483608205a81240c11,0x6a92838820618a41ac12c0c13,0x6a928398a41882062c1300c31,0x6a0ec598a450c410241381110,0x6a92c59cc520c410201401300]),
(0x144f3010897e010bae20,[0x226148918168,0x222b16940083,0x22480a35b104],[0x6b16a4a0e62906208015800c1,0x629a5118885a4e100c0b000c3,0x6b167104ca4a0032900e800c9,0x6b16a4a0e62906208016000d1,0x6b16a4a0e6290610081900134,0x6b16a491073144100c1700304,0x6b16a4a0e6290610081ac0314,0x6b16a4a0e6290610081b00324,0x230ca088eb2b4604240f40449,0x6b16a4a0e6290620801e40451,0x6b166290ea4a0031040e804c1,0x6b16a4a0e62906100820404c8,0x6b16a4a0e6290610082100530,0x6b16a4a0e62902310021c0648,0x6b16a48507314831001a00708,0x6b16a4a0e6290610082280710,0x6b16a4a0e62906100822c0720,0x3148a4a0ed62c620801e40849,0x3148a4a0ed62c6208016008c1,0x629a511c685a4c10100b408d0,0x3148a4a0ed62c610081ac0b04,0x3148a4a0ed62c610082280b08,0x5b5882a8e620c410240a80b10,0x6b16a4a0e6290610082dc1124,0x3148a4a0ed62c610081b01304,0x3148a4a0ed62c6100822c1308,0x6b16740946290610242041320,0x3148a4a0ed62c610081901904,0x3148a4a0ed62c610082101908]),
(0x14b3600062fc358e40c0,[0x64618a908162,0x6433169100a1],[0x6b16a4a0e6290610081540087,0x384062b549409841ac0bc0095,0x525062b4e1009841ac0bc0485,0x6b16a4a0e6284041881700491,0x525062b4e31118102c0c40494,0x6b16a4a0e628c4101018c0560,0x6b16a4a0e628c410101a00690,0x6b16a4a0e6290620801bc0710,0x6b16a4a0e628c410101c40720,0x6b16a4a0e628c410101cc0740,0x398aa4a1ac58c410101c40b10,0x5b589320e5204031280900b20,0x398aa4a1ac58c410101cc1310,0x6ad862152a4040311c0dc1340,0x398aa4a1ac58c4101018c1910]),
(0x71c1f87e3f3871c0000,[],[0x6ad4941cc520c4103014c01c7,0x6a0ec104062ac835241500209,0x6a0ec104062ad441a415c020b,0x6a0e91040b3148353015c0219,0x698ab20d483b0410241500248,0x69ccc29163128204a01640249,0x6a0ec3156a20c410241680258,0x698ab510683b04102415c02c8,0x6a883104083b0c55a41680609,0x6acc520d483a44103015c0648,0x6b16a1882941cc52001801038,0x6a50c2906732c410281881208,0x6a50c2906b398410281941218,0x6ace610409430a41a81941608,0x6a5073148c5a8620801801e00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_1 : OK 13 L14 (d13_0_1.map (fun x => x.1)) := bat_ok (by decide) d13_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x14633010498e0084d873,[0x601154763569,0x21b0ed4a905],[0x6b16a4a0e62906208016c0056,0x6b16a4a0e62906208017400b8,0x6b16a4a0e62906208017800d2,0x6b16a4a0e62906208017c00d8,0x63569520a43986208017400e8,0x63569520a43986208017c00f0,0x6b16a4a0e6290620801840306,0x181253348112d87520088030a,0xd262b44b205875200880322,0x5250d62ce6290430801740438,0x5250d62ce6290430801780454,0x5250d62ce62904308017c0458,0x4a90c6aca4398430801740468,0x4a90c6aca43984308017c0470,0x2ada15098821c0930c0d40509,0x484eb330826a14028c0d00514,0xb58b52507314831001980518,0x595aa088876200930c0d40621,0xa4e65b1a82094028c0d00644,0x6858a5a4c541c831001980660,0x6b16a4a0e62906208019c0701,0x6b16a48507314831001a40704,0xa8455b58821d2030c0d40889,0x5998909c826a00a28c0d00892,0x5a9216b107314641001980898,0x6b16a4a027314831001a80909,0x6356952025398830080bc0918,0x484eb330656a14020817c0b01,0x5044b2b4876212030c0d410a1,0x32d8149da82080a28c0d010c2,0x52d2d0b0c541c6410019810e0,0x63569520c509c831001a81221,0x6b16a4a0e6094830080bc1260,0xa4e65b1a81954020817c1301,0x5250d62ce6290430801841806,0x499a8014813ac4c50c088180c,0x325a0414eb2044c50c0881824,0x5250d62ce62904308019c1881,0x5242d62d07314641001a41882,0x5998909c656a00a20817c1901,0x32d8149da81940a20817c1a01]),
(0x14633010898e00664d1e,[0x41024ea63565],[0x6b16a4a0e6290610081b400b8,0x6b16a4a0e6290610081b800d0,0x6b16a4a0c72144008c17800d1,0x32144695693898100c1a800d8,0x63569520a4398610081b400e8,0x4194d214e25a58100c1a800f0,0x6b16728d46491010081b4012c,0x6356538d24519010081b4022c,0x6b16728d46491010081b80304,0x6b166209474950008c1780305,0x3214b3b089688a100c1a8030c,0x419475b1a2224a100c1a80324,0x234e84a96c114c100c1980438,0x5250d62cc7214610081d00458,0x690e9428455b0c100c1980468,0x4a90c6ac8531c610081d00470,0x234eb1990c495410081dc0498,0x4184d62cea2a48100c1a404d0,0x690e359925431410081dc04e0,0x234e84a96c194c10081dc050c,0xb58b52507314831001f80518,0x234eb1190c4954100c1980528,0x690e9428655b0c10081dc0624,0x690e2599254314100c1980628,0x6858a5a4c541c831001f80660,0x41847291aa6256100c1a40704,0x5250620da7615610081d00708,0x4a90430d8569d610081d00720,0x2b4c34ad4c11d010100f8088c,0x591aa114e3431203041f40891,0x6b16152507314831002080898,0x68903595263b14101019808d0,0x591a742543130a03041f40905,0x5110b3b0666a4a1008208090c,0x6356952065398410100c40918,0x6b16a4a0e62906100820c0a48,0x689093a8665b0a10101980b04,0x694c91ac47531010100f810a4,0x22da25150c38d203041f410c1,0x1350b194ec4994101019810d0,0x6356a0a4c541c8310020810e0,0x63569520a43986100820c1130,0x22da83a44c50ca03041f41205,0x229075b1a9198a10082081224,0x6b16a4a0e6194410100c41260,0x135074a96c198a10101981304,0x6b16a4a0e6290610082141803,0x3104d62cea2a42040c19c1805,0x31047285aa6256040c19c1881,0x6b02b52507314831002181884,0x321446956938d810081f01890,0x4194d214e35a5810081f018c0,0x3214b3b08968ca10081f01904,0x419475b1a3224a10081f01a04]),
(0x14633010498e00a514ec,[],[0x6b16a4a0e6290231001b400aa,0x491051286669d8b0801b000b8,0x6b16a4a0c72142200c17c00d4,0x1102501d066a98b1a40d400f0,0x6b16a4a0e6290620801c0022a,0x6b16a4a0e6290620801c80303,0x69d2c298015906812817c030a,0x6b16a4a0e629061008174042a,0x2d0c1282d31ca41a40d40438,0x690c06056a494433a00880449,0x6b16a4a0e6290611001d00454,0x6b16a4a0e6290620801d40470,0x621676a4c55040410c08804c1,0x6b16a4a0e6290620801d8050a,0x484e4695623214c00c0c80514,0xb58b52507314831001dc0518,0x6b16a4a0e6290620801e00622,0x488c1695643a14c00c17c0628,0x484e3691653214c1001d00660,0x1b4854292b119870041e00708,0x488e3691653214c0801e00854,0x234a909c4b4198a00c0e8088a,0x488e3691653214c0801c00894,0x48ce1691653214c1001b40898,0x484e3691653214c00817408d0,0x6b16a4a0e6290620801e80903,0x6b16a4a0e1314831001ec0905,0x6b16a4a027314831001f0090a,0x6b16a4a0e6290620801f40914,0x63569520453988100c0d80918,0x50444619672a12d00c0d810a2,0x41d2c198825a8ad0041e010c4,0x50d04095863a56d1001dc10e0,0x621692b48a398411801101130,0x48ce4695660a14c1001ec1203,0x488e3691653214c0801f41222,0x6b16a4a0e61148100c0c81260,0x488e3691653214c0801e81803,0x488e3691653214c0801c81805,0x48c24695663a14c1001f01882,0x2a0036912b0998712817c1884,0x4154d190c25a4ec0041d818c0]),
(0x14633010498e00a5d0e4,[0x205192b10c8d],[0x6b16a4a0c721402184178002b,0x6b16a4a0e6290620801fc0303,0x6b16a4a0e6290620802000429,0x30ea110cb415a91841780509,0x600e25110532da91841780621,0x595aa110c0430e91841780905,0x2ada25110c300e91841781205,0x3940a4a0cd231621841781803,0x5998911ca34348a0802001805]),
(0x2583001301f1fcec6000,[0x6209cac59006,0x43080c72b16d],[]),
(0x2433001a063531e67000,[0x41031a7214c3,0x180094c718904],[]),
(0x14633010499e108c5833,[0x3128a93b16d,0x20418a43b16d,0x21b4ac52507,0xd3a06232981,0x18028828191a9,0x1000b0ed21845,0x76986a08968,0x56242412163],[0x6b16a4a0e6290620041840056,0x6b166208ea2a40818418400d1,0x6b16a4a0c72142200c1fc00d2,0xd063a424115aa62c1780415,0x6b16a4a0e6290620802200419,0x1810732445091aa62c1780445,0x5250620da76142012c1780451,0x52507281a6610430ac1780454,0x63569520a4398620802200461,0x6b166208ea2a4281802200514,0x6b16a4a0e6290620802240528,0x63569520a4398620802240628,0x63564308a93a8281802200644,0x6b166208ea2a4281802240708,0x63564308a93a8281802240720,0x40966530041a4ed2841840815,0x6b16a4a0e6290620802300892,0x1216a33069010ed2841841045,0x63569520a43986208023010c2,0x51d8242c29015a61901fc1805,0x121692346a098ac3802301806,0x1216a33069090ed2802301881,0x6b02b52507314831002341882]),
(0x24c3201180f4fe603300,[0x2702c8230da5],[]),
(0x25c3001184f0fe603300,[0xe2004c522d83,0x413946c59006],[]),
(0xb0c9987e3ccc6180000,[0x83008e82b026,0x41200a640d27],[0x4254621d6568c410300380450])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_2 : OK 13 L14 (d13_0_2.map (fun x => x.1)) := bat_ok (by decide) d13_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x143f381008ff0007bfc0,[],[0x6b16a4a083388203142380091,0x5250d62c83388203142380411,0x6b16731483508204a02380491,0x6b16a4a0a438c4101823c0493,0x6b16a4a0e41882031424004b1,0x6b16a4a0c520c4101c24404f0,0x6b16a4a0c520c4101c2480700,0x424ed52cc520c4103011c0b00,0x6b16a4a0c520c4101c24c1300,0x5250d62cc520c4101c2481880,0x6a96849cc520c4103011c1900,0x5250d62cc520c4101c24c1a00]),
(0x131f1c20107c071c1df8,[],[0x6b16730405228624a023c0109,0x6b16a49483120203982500409,0x6b16a49483120e1018254040b,0x6b16a49488188203982580419,0x6b16a4a0e3118202902600449,0x4a90c69cc2080a41ac0e00507,0x41cca494831342062c2500509,0x6b16a49483120e1018270050b,0x6b16a49488188203982780519,0x6b16a49cc520c4102027c0538,0x6b16a4a0e4198410142800648,0x62d4d49cc520c4102012406c0,0x6b16a4a0e520c4101828c1240,0x6b16a4a0e520c410182941840,0x6b0eb5250520c410182a01900,0x6b16a49cc520c410202a81a00]),
(0x131f1c201c00771c1df8,[],[0x6b16a4a0e41984101425c0148,0x6b16a4a0e4198410142640448,0x6b16a4a0e3118202902680449,0x6b16a4a0e620c4101426c0458,0x6b16a498a41a04101c27404c8,0x31caa4a1841b44102c2640548,0x4a90c69cc2080a41ac11805c0,0x5a98d3a502080a41981000607,0x6b16a49483120203982840609,0x6b16a49483120e1018288060b,0x6b16a49488188203982900619,0x69d8b5250520c410182980638,0x6b16a498a20808341c29c1201,0x6b16a498a20808341c2a41801,0x6b0eb5250520c410182ac1900,0x6b10951cc520c4102c2a81a00]),
(0x141f301001f78f039c00,[0x62604a440169,0x61130054ac88],[]),
(0x183e78201c0301e7bfc0,[],[0x6b16629d44188204a02400141,0x6b16a4a0e4188203142b00441,0x6b16732143104052242580443,0x6b16a4a0e62882020c2b40451,0x6b16a498a41882041c2b804c1,0x398aa4a1a41882062c2b00541,0x6b16a49cc520c410202bc05c0,0x6b16729066508204242800611,0x6b16a2a50730c410102c00630,0x6b16a4948838c410182c40a10,0x6b16a4948838c410182c81810,0x6b0ab5250730c410102cc1900,0x6b16a49cc520c410202d01a00]),
(0x107ef0400781f3e39c00,[0xa45802330987],[0x6b1661890a080a43a42880439,0x6b164525073144100c2d80478,0x6b16a4a0a4188203982e00481,0x6b16a4a0a4188e10182e40483,0x6b16a4a062398202902e80489,0x6b16a4a0e6188202902ec04a1,0x6b16a398a4188204a02f00581,0x41cca4b4a41882062c2e00681,0x6b16a41cc520c410242f40780,0x6b16a314834a04101c2f81808,0x6b16a3152820c4101c2fc1820,0x6b08b525073144100c3001a00]),
(0x141f3003087e030ffc00,[0x626250120165,0x414b16320105,0x23101845a4a8],[0x6b166290ea188204a02040029,0x629a85a4a43984100c0ac002b,0x6ad89520c5188203900dc0039,0x6b16a4a0e6290201882d40129,0x6b166290ea080624a021c04a1,0x6b16a4a0e6104a418030404e0,0x6b16a4a0e6188202903080521,0x5250d62ce6290201882d40829,0x5250d62ce61882029030808a1,0x52d25390cc188204340c00921,0x629a85a4a331c410100a40928]),
(0x141f0c0c0a7b880c01f8,[0x436212131d60,0x436040941d66,0x620b00942ce6],[]),
(0x143f381010f80e07bfc0,[],[0x6b16a4a0a41882039830c0281,0x5212629c836882062c2800511,0x6b16839862514810242900513,0x6b16a4a0e4188203143100531,0x6b16a4a0c520c4101c3140570,0x5212d31ca41882062c28c0601,0x6b16a3a4c520c4102024c0680,0x3b0c84a8a468c4102c2c40910,0x6b16a424c520c4101c3181280,0x6b16a4a0a438c4101831c1810,0x6b10a4acc520c4101c1381880,0x6a9883a4c520c4102c11c1900]),
(0x141f1408087a88181fc0,[0x221b0803ad09,0x2219d0062c89,0x411a50061167],[0x629a85a4c51904101c0a404a8]),
(0x8ce61a61c00f6160300,[0x35a9a40a182,0x221980a22ca8,0x1120c33a88b],[]),
(0x207f003c1e01f3effc00,[],[0x6ad873148a188204a02440221,0x6b1073148b188205243200821,0x6b1282906b104073283240823,0x6b0e62906b4a0410282980827,0x6b128398a4188205a83280861,0x6b14941cc5104041ac32c0863,0x6b107598a41882052433008e1,0x6b16a41cc520c4102433409e0,0x6b16a398a920c410203381220,0x6a98b41cc520c4102433c1600]),
(0x149f0c080a79881c01f8,[0x430a50660167,0x224998359d00],[]),
(0x187ff0000001f3effc00,[],[0x525073148d1882062c2480621,0x6b0e62906b104094282a00623,0x6b0a44a0e6188205a82cc0661,0x6b16a41cc520c410243401800]),
(0x221f002707847f001df8,[],[0x6b16a4a0e3118202903440209,0x5212b6b0e520c410181140380,0x6b16a4a0e4198410143500488,0x5358b3a0c2080a41a40ec0847,0x52507314831342062c2600849,0x6b16a4a0e3118a101035c084b,0x6b16a4a0e6188202903640859,0x6b1675250520c410183680878,0x525076b0c520c4102c2940980,0x6ad8851cc520c4102430c1300,0x699875212520c4102c2941440,0x69d8b5250520c410181141600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_3 : OK 13 L14 (d13_0_3.map (fun x => x.1)) := bat_ok (by decide) d13_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x21e1c07c018070e39df8,[],[0x6b16a4a062398202903480089,0x6b16a4a062398a101034c008b,0x6b16a4a0e62902018835400a9,0x52506290ec080626ac2700221,0x6b16a29128188e10183580223,0x6b16a398a4188204a03600261,0x6b0c45a8a80806249c35c02a1,0x6b16a4a0623982029036c0489,0x41dab4a883314410301280498,0x41949080ec290626ac2700821,0x5a9ac18928290e10183580823,0x311ac080a85a86249c35c0829,0x5a9ac188a4398204a03600861,0x6b16a41cc520c410243700a07,0x52506290ec080626ac2540a21,0x6b16a29128188e101837c0a23,0x6354941cc520c4102c0e40a60,0x6b12839862290205a83600a61,0x525ab080a46186241c2900c09,0x62daa20cc541c4102412c0c18,0x5a9ac398624a02029036c1089,0x6ad07314834a8410301281188,0x6ad49618a40806241c2901281,0x6a98b41cc520c4102412c1380,0x6b16a314834a04101c3ac1408,0x525ab290206186241c2581409,0x6b16a41cc520c410243b81418,0x5a9ac4a0833144101c3ac1480,0x6ad49618202906241c2581481,0x6b16a4a083398410143c01488,0x5a9ac20cc541c410243b81580]),
(0x14633010898e406c4d1e,[0x41028a96b167,0x76984a18568],[0x110a349d065a9a103022800b8,0x6b16a4a0e62906100838800d0,0x1b0c74256a208202b41c800d1,0x6b16a4a0e62906100839400f0,0x6b16a4a0e629061008398012c,0x1212b2b48a198e1030190022c,0x6b16a4a0e6290610083a40304,0x6b16a4a0e6290620803b00305,0x5198921c43415610341d0030c,0x6b16a4a0e6290610083b40324,0x6b16a4a0e6290610083d00438,0x6b16a4a0e6290610083d80470,0x6b16a4a0e6290620803e00491,0x6b16a4a0e6290610083e80498,0x6b16a4a0e6290620803f404c1,0x50cc7425642b0410341ec04d0,0x6b16a4a0e6290610083f804e0,0xb58b52507314831003fc0518,0x6b16a4a0e6290610084000528,0x6b16a4a0e6290610084040628,0x6858b52507314831004080660,0x6b16a4a0e62906100840c0708,0x6b16a4a0e6290610084100720,0x6b16a4a0e629061008414088c,0x6b16a4a0e62906208041c0891,0x6b16152507314831004240898,0x6356952065398240080c80905,0x63569520853984100c0c4090c,0x6b16a4a0e6290610084340a0c,0x5198d42c43214e10241d00b04,0x6b16a4a0e6290610084380b08,0x4b1a229d4b1a0c10100a810b0,0x6b16a4a0e62906208044010c1,0x6b16a4a0e62906100844410d0,0x6b16a4a0e6290610084481130,0x6b16a4a0e62906100844c1304,0x6ad843a903314410240981320,0x6b16a4a0e6290610084501803,0x6b16a4a0e6290620804541805,0x3104a4a0ed2b06b0044541881,0x6b02b52507314831004581884,0x6b16a4a0e62906100845c1890,0x6b16a4a0e6290610084601904,0x3ac4a4a1a3290c10303f81a04]),
(0x281ce0780380771c1df8,[],[0x6b16a4a0e3118202903740049,0x6b16a4a0e3118a1010378004b,0x6b16a4a0e6188202903800059,0x6b16a49d03110202983780249,0x6b16a498a41a04101c3840308,0x6b16a498a820c4101c38c0318,0x6b16a4a0e4198410143900348,0x5a92c69cc2080a41a014803c0,0x2914759901034624b036c0449,0x6b16a498a41a04101c39c0a08,0x6b16a49483120203983a00a09,0x6b16a498a820c4101c3a80a18,0x4a18a69cc2080a41ac1340b00,0x41d4c498a41b44102c2740b08,0x6354b3a50520c4101813c0c07,0x4192750403134a462c2880c09,0x6b16a49483120e10183bc0c0b,0x4a9073148d188205b02880c19,0x6b16a48828398a41803c40c38,0x6b16a4a0e3118202903c81049,0x6b16a498a20808341c3cc10c1,0x5256c6a0a419c410183101148,0x69d8b5250520c410183d411c0,0x6b16a498a20808341c3dc1401,0x6b16a498a20810419c3e41403,0x6b1695148101c623203581409,0x6b16a4a0e520c410183ec1440,0x595896a0c2080833a83c01441,0x6ad484b0a41984101c26c1448,0x6b16a49cc520c410203f014c0]),
(0x14e36000e3fc771c0000,[0x43080c543087,0x23134ac41807],[]),
(0x14633010498e20ac14ec,[0x1535233ad82,0xd3886132988,0xa0ada7488c3,0x76982a40d62],[0x110a349d065a82d60022800aa,0x19c203152c2216253417c00d4,0x6b16a4a0e62906208041800f0,0x6b16a4a0e629062080420020b,0x44b2b4874186a4b00c8022a,0xa00921c4a1998b2b43f40303,0x51d89298014104b1b417c030a,0x131613100d414e950c07803c0,0x6b16a4a0e6290620804280438,0x484e469562321430300c80454,0x6b16a4a0e62906208042c0470,0x6b16a4a0e6290620804300489,0x34a909ccc191425a008004c1,0x316a3102d388a848c0a00509,0x610c83a46552da11002280514,0xb0c74254b2144368042c0628,0x104c3515045a4ec6804100660,0xb0c74254b214436804180708,0x30867090054b1486ac1e8080b,0x6b16a4a0e62906208043c088a,0x34a34292b31c246080d80894,0x6b16a4a0e6290620804680903,0x111a7425416146b30045c0905,0x6356952045398830041600909,0x6356952065398810080d8090a,0xb0c74254b2144368043c0914,0xb0c74254b214436804201054,0x4b1a12194b11d0500c0a010b0,0x2a1423912030d6c0b43f410c4,0xb0c74254b214436804301130,0x5b5863852520c4a0200801320,0x6b16a4a0e6290620804901803,0xb0c74254b214436804901805,0x688a0204e36250a32c1e81814,0x3102a4a0ed2b16310045c1882,0xb0c74254b214436804681884,0x34a24292b31c646041601890]),
(0x301dc04c01878f039df8,[],[0x6b16a4a0e62902018846400a9,0x524e62910d1882062c2780221,0x6b106290eb0812312837c0223,0x6b16a398a4188204a046c0261,0x6b0a45a8c91882041c36402a1,0x6b16a4a083398410144700488,0x3118b29c626a4204282680489,0x6b16a4a0c520c4101c4740498,0x41d8b314836a4410282740588,0x6b16a29128188203984780821,0x5a906188ed081252303580823,0x6b16a189283982029047c0829,0x6b16a398a4188204a04800861,0x524e62910d1882062c2580a21,0x6b16a41cc520c410244840a60,0x524c708062434a462c2900c09,0x6b164525073144100c4880c18,0x6b16a4a0833984101448c1088,0x6ad4961cc520c410202b81098,0x6ad4960ce8298410102b410a8,0x4acea314834344103038c1188,0x6b08b525073144100c32c1260,0x6acc5620ea20c4102431012a0,0x6a98b41cc520c410241301380,0x6b14941c833144102c4841418,0x4a8a7430833344102c26c1488,0x6b12a41c833144102c1201580]),
(0x141e700309ff80039c00,[0x85405a011983,0x23120044b0ab,0x430916062505],[0x6b16a491073144100c4a00b00]),
(0x14633010498e20a4d0e4,[0x2050c4d4998b],[0x1b0c74256a208016941c8002b,0x1214468169304e36141100380,0x30ea111662a0616a41780429,0x1214b33089684e32801100485,0x6b16a4a0e6290620804940509,0x688882a8664ad870043b00621,0x4b1a02154b19d061040b8080b,0x3106a4a0ed2b1620804940905,0x531a22982b221271800b00909,0x32d882a86d488870043b01205,0x5080742563230c16941c81803,0x3206a111602b0e16a41781805])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_4 : OK 13 L14 (d13_0_4.map (fun x => x.1)) := bat_ok (by decide) d13_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x203f80066f0f01e7b300,[0x220312432865],[0x4198750c4d4840522c3a00113,0x6b16a4a0e3104062904980141,0x6b16a4a0e1018a418849c0145,0x6b16a4a0e6284041884a40151,0x42885618676a44102c3f80154,0x6b1673292520c410204a8044c,0x6b16a4a0e3118a10104ac0544,0x4b58b50c4101cc522010c080f,0x6b0c520c485a8e10243bc0817,0x6b02b52507314831004b00833,0x6b16522923120e10184b40844,0x6b16312921020e62904b80845,0x6b1673292520c410204bc084c,0x6b16312928398a10104c00854,0x6b16731483129210204c408c4,0x629a101cc520c4942c1040c0c,0x41941025a521d8312c2e40c44,0x6b16941cc520c410284c80cc0,0x6b147314831040b42446c1031,0x6b16a4948838c410184cc1110,0x6b16a48c48384062904d01111,0x6ad4c41cc5204031242f01130,0x6b16a4a0e3104062904d41141,0x6ad4c22126384031142ec1150,0x6b167314831040a4a04d81301,0x6b1673148a48c410204dc1310,0x6b16a4a0e520c410184e01540,0x6858b52507314831004e41700]),
(0x121f300309ff80039c00,[0xa82018230467,0x22181855a089],[]),
(0x14633010498e20a494e4,[],[0x6b16a4a0e62902310039400aa,0x6b16a4a0e62906200441800b8,0x635695208531c4008c1e000d4,0x3944a4a0c32316d08044400f0,0x31060488ed0b1682a8420020b,0x6b16a4a0e6290620804e8022a,0x4b1a11994b01d052080880342,0x6b16a4a0e6290620804ec0380,0x352b0a0a46086651c1e80438,0x610c1509053ada30240d00454,0x352b0a0a46086651c4680470,0x6b16a480e6290620a04ec0485,0x4316d3a42a2988010c09c0489,0x6b16a4a0e6290620804f00509,0x610c83a46552da11001ac0514,0xb58b52507314831004f40518,0x384a0488c82316d1a84200628,0x6b16a4a0e6290620804f80644,0x684882a8664ad871003b40660,0x2b14b0a0066886449c1e8080b,0x3940a4a1a261066584418088a,0x6b16a4a0e6290620804fc0894,0x6b16152507314831005000898,0x1a8483a58122da53001ac0905,0x4184b52423694876004f40909,0x3106a4a0e02b1620b44940914,0x6356952025398830081600918,0x1316a4a0c72808d08c4e810c4,0x1a4482a9a70ad862003b41203,0x3942a4a1a2610665804f81205,0x32d882a86d4848710044c1244,0x5b5863852520c4a0200881320,0x2b14b0a0066886449c4681803,0x41c015098322da53240d01805,0x3102a4a0ed2b1631004441882,0x218295218069c4558c1e01884]),
(0x87ecc0cfe0070ec6000,[0x430a8ec29804,0x620b0aa31007,0x410308339546,0x43028c129d84],[0x6b16a4a041398a418050c0618,0x6b16a41cc520c410245100e00,0x5a9ac4a0e6104a418050c1860,0x5a9ac41c83314410245101a00,0x6b16a41cc520c4102452c1e00]),
(0x203f801e0f0f01e7bfc0,[],[0x524e6414836882062c27c0111,0x6b10748820598a41a83700113,0x6b107498a4188205a84840131,0x6b16731483508204a03680311,0x6354941cc520c4102c01c080f,0x6b10731483588205245040811,0x5a841014836a5073302980813,0x6b041020e65a8a41a43c40817,0x6b0a41a507308205a85080831,0x63441018a83a9241ac4880833,0x6344102ca41a0e64a85040871,0x6b0620ad4941cc520051408f0,0x6b107498a458c410283301110,0x6b1285148730c4102c3281130,0x6ad88398a450c410243141310,0x6b14941cc520c4102c0201700]),
(0x14633010498c108c54ad,[0xd384481998a,0xa3ac460b523,0xe06986a10568],[0x6b16a4a0e62902310039800aa,0x6b16a4a0e629062080518012a,0x1944a3002d221674b01e00306,0xc4862cc40a5a53a84680322,0x5250d62ce2214613003980415,0x1944a3302d2216049c1d80491,0x6b16a4a0e62906208051c0498,0x51983288294100b69c1d804a8,0x59983691214080a29c42004c1,0x1b48b331251214009c42004e0,0x610c83a46552da10081e40514,0x6b16a4a0e6290620805200528,0x410c92b40a3ad8110c09c0609,0x684882a8664ad871003d80660,0x52506204e26146b6804600704,0x68c882a8464ad8700442c0720,0x5250d62ce1214433005180815,0x41d2c218605a82d2881e4088a,0x5250d62ce1214433005200891,0x214111469311ac3ac1c00906,0x6356238465518880240d8090a,0x11c2c6ac60329042a40d80914,0x68c802a8464ad870a04ec0a09,0x51d8d42c01290461a417c0b02,0x50c8b2b406621270884fc0b04,0x4b1a12194b11d0500c09c10b0,0x4154d090625a4ec3003d810c1,0x3147190cb0a5a51204ec1130,0x5998921c61408aa0344201304,0x43160188c7484ad2284681805,0x5180328829410eb6b01e01806,0x4154d190405a4ec30442c1881,0x3102a4a0ed2b1631004601882,0x595aa19001430e93084fc1902,0x6a16a3b003214c20a417c1904,0x490eb33060121450b44201a02]),
(0x121f700301ff80039c00,[0x85020433b026,0x22181854a08b],[0x6b16a491073144100c5601900]),
(0x14633010491e208c54ad,[],[0x1b16a311a1124083940880056,0x1212b2b48a1982760019000aa,0x6b16a4a0e62906200442000b1,0x44b2b4874186a6240c800b8,0x621423900932da51843f400d1,0x4316a311a13940312408000d2,0x6b16a4a0e6290620044e800f0,0x2250d1ac472998a080190022a,0x3ad882a9a2490061844200306,0x2082d42c0a299871a40c8030a,0x1a90c12c05311a93844e80431,0x1ada150988398052240c80438,0x290c6ac85384693084400445,0x688882a8664ad870043f40461,0x1a90c12c05311a93844200470,0x6b16a4a0e6290620805240491,0x3ad804a1a3290460a83e00498,0x1010b33025190e96a83e004a8,0x6b16a4a0e62906208052804c1,0x1b48b331251214101c52404e0,0xada83a583518452001900518,0x288c1ac47095066a40800521,0x1010c1ac25311a93a841c0628,0x6b16a4a0e6290620805300644,0x684882a8664ad871003f80660,0x12904305853ac696803f80704,0x3ad88281a34902612841c0708,0x1114b0b006195a74240800816,0xa00b33049190e56a841c088a,0x621413904932da51803f80891,0x6b1604a0e6290430a841c0898,0x214b33069110e56844e80906,0x6356238465518880240c8090a,0x6356952025398831001900918,0xa00c1ac49311a53a83e00a0a,0x6b168280e6490221a85240b04,0x6b168280e6490231283e00b08,0x6b16a4a0e62848310053c1045,0x1b16a4a0c72840d20844010c1,0x6ad8412868324e10140881121,0x32d882a86d484870084401244,0x3ad882a9a2490061844e81302,0x2904309853ac696843f41304,0x6ad843a903314410240801320,0x2214b3b009684c51884401805,0x1904a4a1a72ac066043f41806,0x3ad882a9a2490261805301881,0x1902a4a1a72ac466003f81882,0x214b33069110e56844201902,0xa14b33069110e56805241a02,0x3ad882a9a2490261805281a04]),
(0x161e700309f780039c00,[0x614152222d80,0x411a1854808b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_5 : OK 13 L14 (d13_0_5.map (fun x => x.1)) := bat_ok (by decide) d13_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x29820323098e00cc45a9,[],[0x6b16a4a0e629062080534002a,0x52122384606988b6141100034,0x4284909c8b698606141100052,0x62da6204ea2a4604083e00305,0x5b0cd090602a4ea4083e004c1,0x115a362c2a3990022409c0611,0x6b16a4a0e6290411800ac0891,0x49d032888d32c016280a008c1,0x6b16a4a0e6290620805380911,0x91a65b0602a4ea4083e00a41,0x95a820c074ac466284940b01,0x4a14b6b0e6290620805381091,0x3a4681140132c8d6280a01105,0x6354b42441290e61800ac1111,0x204cd62cea2a4604083e01405,0x20d0d094074ac466284941481]),
(0x31810c10e87f80039df8,[],[0x189286b0e5310205a835400a9,0x6b16a4a0e6188202905400221,0x6354b4a062398202905400409,0x6b16a491073144100c5440700,0x524e53110c080626ac26808a1,0x6354941cc520c4102c12808e0,0x5258869cc520c4102c2a40d00,0x4a8a731020430626ac2681089,0x6b12a41c833144102c1281098,0x4a90c69c833144102c2a41300]),
(0x3301182190c031e7bfc0,[],[0x62d40418e2694291905240055,0x38883599454a1a103049c0154,0x6b16a4a0e3118a10105480244,0x6b16a4a0e1018a418854c0245,0x6b16a4a0e6290610085500254,0x6b16a49483120e101855402c4,0x6354b48c48398a10105480414,0x6354b48408398a418854c0415,0x6b16a49483120c101c5540434,0x6b16a49d053104100c5500454,0x6b16a0a507314831005580603,0x218e86040550c4d4ac3780611,0x311076154100c4d4ac3780641,0x6350312541014e432c4640845,0x635415a50311cc52004c8090c,0x6b16a4a0e3118a10105700944,0x4ad0c6948311cc10284d809c0,0x6354941cc100c4522c46c0c03,0x5a4e52290100c466b03c80c41,0x5a4e522901019a31303800c44,0x4b58b51cc520c410201040cc0,0x6b06810409514e432c4641015,0x6b02a58c4941cc52004c8110c,0x6354b48c48398a10105701114,0x5a58868c4521cc10284d81130,0x6b12a4040730c4522c46c1203,0x4aca72040a40c466b03c81211,0x4aca72040a419a31303801214,0x6a56c5148730c410201041230]),
(0x14633010698e208c54ac,[0x11b4ac52507],[0x484eb330826a1430140d00055,0x34a9119643a06153017800d1,0xd063a424115ab5301780303,0x6b166208ea2a42040c2200305,0x685222980a22d8740c2200891,0x4a90c6ac6231c240140d00903,0x5250d62ce6290401842301805]),
(0x29820323091e00cc45a9,[],[0x20ccd62cea485022804ec0034,0x62da620d47494480804ec0052,0x6b16a4a0e62906208055c022a,0x634e2205632a4ca40055c0306,0x6b16a4a0e629062080568030a,0x4a14b6b0c72844320055c0445,0x6354b42443284c720056804c1,0x6b047091462a06b48055c04e0,0x954862ce6491a21804ec0610,0x5b52c42885388613002d40891,0x429895b4a4398231002d40898,0x219855b46851c4102416008a8,0x5b4ac21903500223a416008c1,0x424c3091422b4eb60056808e0,0x6b00a4a0c72844322c5380911,0x118246ac693a9854002d40918,0x4256a63462290e60805680a28,0x90e26b0ca2a56340055c0a60,0x1c486ac25519832241600b08,0x308815b4ac3a1235002d41091,0x4a1406b0e6290620ac5381098,0x310ac6ac22501033a41601105,0x204c34a0eb2b5426005681106,0x6ad853104151c68024160110a,0x5212c6ac61388853002d41111,0x6ad8952023398a41002d41118,0x4a14b6b0c7284432005681405,0x204476346b2a14648055c1406,0x381025b46c510a13241601481]),
(0x31810c10f07e03039df8,[],[0x6b16a4a0e6290201885640029,0x6b0e61890b2a881024550002b,0x6b16a4a0e61882029056c0039,0x6354b424623982029056c0069,0x6b16a4a0e6290201885740229,0x310a75a548080626b037802a1,0x5256c434c520c4101c10802e0,0x4a14b6b0e6290201885740429,0x218e54ac20520626b03780509,0x4a98b6a0833144101c1080518,0x6b16a4a0a4188203985780601,0x6b16a31ca4189010245540603,0x6354b4246231c2021456c0609,0x6b16a4a0c71882021456c0621,0x635683a5440806231436408a1,0x3b50a5a4c520c410303cc08e0,0x5a4e531148080626b03780c21,0x4358b524c520c4101c1080c60,0x6b16a4a0c520c4101c58c0d00,0x634c95a8a4188203a037c0d01,0x6b10b49c20510623143641109,0x4ad0a69c83314410303cc1118,0x4aca721820520626b03781209,0x6a16c4a8833144101c1081218,0x6354b424833144101c58c1280,0x6b12652c62290203a037c1281]),
(0x2b020626033c3618331e,[0xe85a82018984],[0x62da621c4928d010284380054,0x62da621d4548c011203e00055,0x6b16621d4548c41020070005c,0x6354b48c462a0e101009000d4,0x634e222c654994102055c0254,0x4b14b69068398a208015c030c,0x29887504095b5031301c40314,0x634e220d65428c102455c0454,0x6b16a4948838c4101857c0610,0x6354b48c4621d010140900614,0x6b16a49cc520c410205800630,0x6b166228e540c410240700650,0x6b02b52507314831005840930,0x6b16a4a0e628c410105880a50,0xb58b52507314831005900ac0,0x6b16a49cc520c410205980b00,0x6b16a4948838c4101859c0b10,0x6ad853040a38d041241901015,0x6b16a49cc520c410205c81403,0x6b16a48c41020e62905cc1405,0x6858b52507314831005d0140c,0x6b16a48c48398a10105d41414]),
(0x14633010698e208c14ec,[0x206b14311d28,0x26998850487,0x1a01054761868,0xe06986a10568],[0x6b16a4a0e6290231003d000aa,0x6b16a4a0e62906200442800b8,0x1b48911d65321400b01c000d4,0x352b0a0a4608663a81e800f0,0x1a90c12c05311a909c4e8020b,0x1ada150988398054900c8022a,0x352411cab0a98640c1c80303,0x6b16a4a0e6290620805940305,0x1ad0c2284d304a049c1740309,0x1944d42c2a219870241c0030a,0x484e469562321430300d40454,0x68c882a8464ad870045200470,0x6b16a4a0e6290620804300489,0x34a909ccc191425a008004c1,0x121446952b31c0160c1e40628,0x6b16a4a0e6290620805b40644,0x684882a8664ad871004000660,0x6b16a48507314831005b80704,0x184eb300446a9092b00e80708,0x2c225150c1a4e4334594088a,0x1a1406952b31c226100d80894,0x6b16152507314831005bc0898,0x5250d62ce0214430984680903,0x6b16a4a0e1314831005c00905,0x6356952045398830041e40909,0x4a90c6ac6231c240140d4090a,0x6b16a4a0e6290620805c40914,0x1ad0c2284d398a048417c1054,0x408aa3102361d2d02c0b810b0,0x4b0c04056a1b48229c4541805,0x699235a04c0914039419c1814,0x1a500204ed608aa5981e81890])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_6 : OK 13 L14 (d13_0_6.map (fun x => x.1)) := bat_ok (by decide) d13_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x280e0c2c0c48730ddc20,[0x225a90020d85,0xb08c85429a2],[0x6354b424853984100c078004b,0x2846d42c8611d2053017400a9,0x6b16a4a0a4188073045680229,0x2988750d2b6a1810081c40318,0x6b16a4a0e6290231005a00328,0x2886d4248c3816a0981d804a1,0x6354b424a331c410100840628,0x331621948851d210344480640,0x6354b42465398410100780650,0x309ac21c684954102c4480660,0x219855b547104034241e408a1,0x29c864a14b60da10081cc08c4,0x429895b4e60948310030808e0,0x19046424ac59da10280ac0944,0xa56a634c541c831005880a03,0xa40a3148b69d821a02240a21,0x6b16a4a0e6290610085ac0b20,0x4a067330825a8a10345181054,0x19447330885352102c1b410a8,0x6b16152507314831005b010c4,0x310a26ad471a12103022c10e0,0x290683094c49da102c4f41114,0x6ad89520e62904100c2d41144,0x21d22428c32b1610344041414,0x4854b6b107314831005d41418,0x61c4b30d25229a10205001428,0x2352a33103588a101c45c1484,0x2352a33103588a101c4441488,0x199a44a0ac508e102c1f014a0]),
(0x283201aa0d08c067fc00,[],[0x115a362cc74854801009c0055,0x6b16a4a0e6094831005a40620,0x4a8eb214cc68c410200c008d0,0x6b02b52507314831005a80950,0x635614a90730c452005a810d0,0x52567290cc684031200c01150]),
(0x14633000698e20ac50ec,[0x1a0385021998a,0x76a90618961],[0x6b16a4a0e6290430043e0002b,0x6b16a4a0e6290620044300031,0x4316d3a42a2988018809c0071,0x6b16a4a0e6290231003e800aa,0x1942a3300d221623a41740129,0x6b16a4a0e62906200451c012a,0x6b16620cea2a5001044300212,0x3ad804a1a3290465043e0022a,0x4316a3102d29d2300809c0252,0x6b166208ea2a5001843e00303,0x6b166204ea2a5021803e80305,0x6a1232980a22d8708851c0309,0x1942d42c0a21987124174030a,0x3ad83209a02a50a3043e00321,0x484e469562321430300d80454,0x5b586204ea2a5030085380494,0x610c55b46851d2208022c0498,0x198111469411ab51c43c04a8,0xc865b102484ad3a84f004c4,0x484e242964334a01b00d804d0,0x384804a0c32b16d50841c04e0,0x610c83a46552da110022c0514,0x1ada052181398854880e80528,0x88ab33069410e05344180628,0x3848362cc02a50a68841c0644,0x684882a8664ad8710040c0660,0x198923461408aa59c43c0704,0x1ada1311803a9092880e80708,0x88a921c6b4198a0344180720,0x1944a33020410e95b4418080b,0x1b0ca1140b411a909c43c088a,0x3b1a0205632a50a3085380894,0x198815b58251d2828022c0898,0x1944021c2a4198b4b44180903,0x1b0cb2340a408a149c43c0905,0x63565310693a9000880e80909,0x6356952065398810080e8090a,0x198823a58152da540022c0914,0x4316a3102d11d2301409c1031,0x3106d62cea2a5001044fc1054,0x32d804a04d2848750c52410c4,0x3106a4a0ed2b1620044fc10d0,0x4316d3a42a1188019409c1212,0x190275b1a24954830040c1803,0x3102d62cea2a50018841c1805,0x59c2069523321422300d81814,0x3102a4a0ed2b16300841c1882,0x4106d094074ad861284f01884,0x59c2342920334a41300d81890]),
(0x28c201a80c0b0066331e,[],[0x62c8d19941020a249c0780605,0x6b16a4a027314831005d8060c,0x5b1a430d424a0a101c0780614,0x6b02b52507314831005dc0940,0x635614a903114873005dc10c0]),
(0x14633000698e20ac54ac,[0x30a4ea2b56c,0x11b0ed2a849,0x1a0385021998a,0xe06986a40562],[0x6b16a4a0e6290620044300031,0x6b16a4a0e6290620805e00055,0x4316d3a42a2988018809c0071,0x3ad8d114084902650c1d8012a,0x1010b33025190e95343e0022a,0x6b166204ea2a4034083b00303,0x6b16a48507314831005e40305,0x1944d42c2a219870241e0030a,0x3ad82201a84942650c4200322,0x484e469562321430300d00454,0x684a75b008490625184940494,0x198111469411ab3a843c0498,0xc46531040a5a53ac1c804c4,0x2d8d190484942651c1f404d0,0x1348b331251a00151c41c04e0,0x610c83a46552da11002100514,0x100e53102b6a9091b01e40528,0x192d130255106859c5680628,0x1d8410ca96850b3284900644,0x684882a8664ad871004040660,0x6b16620cea2a4204082200704,0x9c8c42c09314436a84180708,0x88a921c6b4198a03442c0720,0x3ad8220da12a40a320594088a,0x3ad8d09408490665084f00894,0x6b16152507314831005ec0898,0x22dac1980851c254884f80903,0x6356138045518881a40bc090a,0x3ad8220da12a50a3004300924,0x4316a3102d11d2301409c1031,0x1316a4a0c72848d00c52810c4,0x1c4952184698251ac1e010d0,0x6b02b52507314831005fc1803,0x6b16a4a0e6290620806001805,0x315a22280b184e96200801824,0x6b00a4a0e6290430ac4541882,0x328a812c041a4e16b01841884,0x5944742541230c30344681890]),
(0x141e3c1009ff80039c00,[0xa4588c009d03],[0x6b16a4990720c410144a00700,0x524cd62d0720c410145601880]),
(0x14633000698e202cd0a6,[],[0x1214b33089684e30141100051,0x6b16a4a0e6290230083f400aa,0x6b16a48507314831005e80301,0x424ed5b083314405040a00494,0xc865b102484ad51c4f00498,0xc46531040a5a559c1c804a8,0x4a90d5b0a43986208008404c4,0xb48b330a91810251c3e004e0,0x415420acc01a4e46345e0088a,0x104a65b10048c8d51c4f00894,0x6b16152507314831005f40898,0x38d2b0b0c2220a06a808810b0,0x4810b330a11b48251c3e010c4,0x3102a4a0ed2b1630083f41882,0x225a65310008c4559c1c81884]),
(0x109e2c100c7b801001f8,[0x6111cc85b009,0x620a12762c06,0x6112d863a009,0x411992041d6c],[]),
(0x28c221a188cb0878331e,[0x4152d27281a6,0x225a9a728126],[0x6b16a4a0e6290620805f00015,0x4a14620c47595a10300840017,0x5b4ac21843428e10242dc0054,0x49d0328944699600b00a00055,0x11403391a95a0c15304180115,0x9066424025158b3b45680215,0x11868215693a9810344f40254,0x6b16a4a0e3118a10105f80344,0x424c3090025158b3b45680415,0x21503119693a9810344f40454,0x4a14620c4b395810340840614,0x6b16a4a0e3118a10106080644,0x39060115a95a0c15304181015,0x5b4ac2184349d410202dc1114,0x4a14b6b0e3118a10105f81444]),
(0x149e3c100e7d800001f8,[0x623212102d87,0x613250259d80],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_7 : OK 13 L14 (d13_0_7.map (fun x => x.1)) := bat_ok (by decide) d13_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x14c3600183ccc61180de,[0x410250a3356c,0x869c2a18964,0xc06144918564],[0x394262354c48c4042c18400a5,0x6b16a4a0e628c4101060400ac,0x6b16a49cc52200110c3b00425,0x6b1672a1464888100c5e40434,0x63569514873200110c3b00485,0x6b166228e92886102016c04a4,0x63565399285088100c5e404c4,0xb58b525073148310060c0530,0x6b16a4a0e628c410106100550,0x63569518a838c410106100650,0x6858a59cc94148310060c06c0,0x410ac31d4d48c4102c5880710,0x220a66352750c4102c5880740,0x58c4668081615275206000825,0x5b58829cc920c410280700b10,0x1ac4d30580215275206001085,0x6ad854248730c410280701340,0x6b16a4a0e628c410106141803,0x1200a30d21215876ac2301805,0x6b02b525073148310061c180c]),
(0x330007a61c30c6183fc0,[0x22391201a1ab,0x8312da038548,0x1070ad2018984,0x41221a058d27],[0x6b16a4a0e6290610086180054,0x6b14941cc520c4b0045380055,0x6b16a4a0e628c410100c0005c,0x4a96c68c462a0e10100c000d4,0x218ab68d0a3840c12422c0151,0x6b16a48c48384062906200411,0x6b16a4948838c410185a80413,0x190cc68405428e25a40ac0415,0x6b0c41a8e5404025a40ac0451,0x1188d58d27530a10202d40454,0x6b16a1a50731481008584060c,0x1a96c69487325010085840cc0,0x6aca62040a38d0c12422c1015,0x6b16a49cc520c410206381103,0x6b16a48c483840629063c1111,0x6b02b52507314831006401130]),
(0x14c36000633c3294121e,[],[0x6b16a4a0e6284831006040053,0x394262354c481621a01840055,0x6b16a49d053102310060400a3,0x39426229a962c021a018400a9,0x6216651cad081241880800151,0x62166514e16a40418808001a1,0x4316a33427281241880800251,0x4316a305a53a40418808002a1,0x6b16a4a0e6290620806240301,0x5b587299444a0610080100303,0x424e030da55b0415100880311,0x424e03346b289815100880321,0x4a0e6015636b0415100880341,0x4a0e602cad189815100880381,0x6b16a4a0e629062004624040d,0x6b16621d454a0011885e00431,0x6b16621d45480221a01840451,0x5250621da56086102c2140454,0x6b166228e9284021a018404a1,0x52506234ec28c4102c21404a8,0x6356431527520011885e004c1,0x6b16a4a0e6290610086280514,0x6b16a49d0530c810086280528,0x90a732d48635231006080530,0x63569518a8390610086280644,0x63569514c740c810086280688,0x204a63a18b5352310060806c0,0x52506234ec281611885e00815,0x5250621da562c011885e00829,0x3948a4a1a662c61008628090c,0x531a730564424a31006080914,0x531a732c28215231006080928,0x6356950cc8394410101540930,0x6ad8032069288e15100880b01,0x4a904330ad381611885e01045,0x4a904315876ac011885e01089,0x29c89519886ac61008628120c,0x629a6391015a4a31006081244,0x629a63a08b095231006081288,0x6b16a4a0e33144101015412c0,0x5b586024a8188e15100881301,0x3942a4a1a662c831006041803,0x52406234ec285621a01841805,0x5240621da562c221a01841809,0x6b04621d454a06102c214180c,0x2840651d8d42d241880801901,0x940a3350762d241880801a01]),
(0x330083a61c7086141ee0,[0x2240c804ada7,0x221a1a03a48b,0x41424803ada3,0x221ada03a488,0x6011da9404ab,0x809c8b18989],[0x9d666104d428690140d800a9,0x6b16a4a0e628c810083fc0154,0x62d46205a23a4604140a00161,0x6b16a4a0e62906100862c01a0,0x62d4941cc520c4d00449401a1,0x618e84ad44194410341b401a8,0x6b16a4a0e6290610084f401e0,0x5b5074b06a308a10101900454,0x2152658cea6350100862c0604,0x19105508c95b0ed0044940605,0x3312438c28115405b443c0609,0x28da858944330e10241b40614,0x49c8250da65b0204140a00641,0x2152658cea635010084f40644,0x29d28508cb6348100c0f808a8,0x6b0e5121665248100c6180928,0x6b16a4a0e6290610086300988,0x6196469d48194410241b409a0,0x1192a414676ad8101019009c0,0x690a8525633304101c4140c88,0x19526590ea635010083fc0cc0,0x6b16a0a507314831006500e08,0x6b16a4a0e629061008654100b,0x20d4941da562c403045c41029,0x61943289682352101c4141114,0x288e84a824618605b443c1121,0x5b4474b06a310a102022c1128,0x298275910a635231006501130,0x5218d58c46384890140d81205,0x62d4941c0520c4d0985c41209,0x6b14b490c83944100c0f81214,0x4a8882ac276b0c310063c1228,0x2152658cea635010086301414,0x28d2438948331610341b41604,0x2192a114676ad8102022c1608,0x4a846391656350100c6181610]),
(0x28c221a18ccf0060331e,[0x7434ab21823],[0x95a820d403a5623304940055,0x219855b443428e102421000d4,0x6ad8531041028e34242101045,0x4316a335231148101c61c14c0]),
(0x107f301009ff80039c00,[0x854018330827,0x232b16240124],[]),
(0x283209ac0d09c067fc00,[0x225a9a019524,0x645a90009582,0xb284836a142],[0x62c0a0948941ccd10c4f00055,0x5b102524a63b4610105ec00d4,0x1c486ad46484ac1901600225,0x6b16a485073148310059c0303,0x6b16a4a0e61040520c5ac0321,0x30c8d424ac5a84101c1f004a4,0x6b16a4a0e628c410106340620,0x19166634a81040a3a40b00621,0x6b16620ca8128e10240b00624,0x429895b4e620c4101430808d0,0x6b0cb5250720c410146200950,0xa56a6350730c4520059c0a0c,0x4256a634e61148100c5ac0a24,0x6b16a4a0e60948310065c0b20,0x4a90262ca63840d1905ec1051,0x6b161525073148310066010d0,0x525656b10720c4101863c10e0,0x6ad89520e6204031143081150,0x6b0c4524e828c4102c62012a0,0x4a08d198ac5840a11c1f01421,0x61d4b69524304031204581490,0x3b16a2b52440c4101821814a0,0x6b16a4a0e628c410106b01680])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_8 : OK 13 L14 (d13_0_8.map (fun x => x.1)) := bat_ok (by decide) d13_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x14633010699e208cd0a6,[0x40699883848a,0x20611a24a0c5],[0x6b16a4a0e62906208064400d0,0x508ab234e3430c10241d400d4,0x63569520a4398601044f800d8,0x6b16a4a0e6290620044f800f0,0x63569520a4398601045300129,0x6b16a4a0e629062004530022a,0x6b16a4a0e6290620806480301,0x63569520a4398611006480302,0x5b585180c9220ea0880b80303,0x19c8c42920308a16ac4180309,0x5198921c234144b0341e8030a,0x3298449d0508c405b41e80321,0x38c88628c2480ad0ac4180322,0x6b16a4a0e62906208064c0428,0x6b16a4a0e6290620045b40438,0x1214b33089684e30140f40454,0xa14b33089680e21941e40458,0x63569520a4398601045b40468,0x405465b1a0224e31141e40470,0x5b585180ca225023845f00494,0x3848362cc02a50a13441c0498,0x1d8410ca96850b51849004a8,0x6ad8328089329071045f004c4,0x1b0cb234ea408a10241d404d0,0x9c8c1aca93010253441c04e0,0xb4854292b199823804140518,0x1d251888c505686985940528,0x38123289412316d4185940628,0x684882a8664ad871004140660,0x6b16a48507314831006580704,0x1b4854292b1198038443c0708,0x68c882a8464ad8700443c0720,0x480eb330816a1421941e40854,0x250362cc72848a13441c0894,0x21869520ac3b5601044f808d0,0x59985429211b4823804140914,0x41d2b188800a8a66b05e00a0a,0x8ac4292331c816ac4180b01,0x1944921c2a4198b0341e80b02,0x59985429231348038443c0b04,0x424ec30483594405340a00b08,0x24e65b1a8205431141e41054,0x4810c1aca131c8253441c10c4,0x3106a4a0ed2b1620044f810d0,0x3a1235882a200ad3305e01121,0x32d882a86d484871004141244,0x28c4449d060a9805b41e81301,0x100a8628c748c8d0ac4181302,0x32d882a84d48c8700443c1304,0x4a0e66056520c4a0340a01320,0x3106a4a0ed2b16208064c1804,0x3106a4a0ed2b1620045b41814,0x21869520ac3b5601045b41844,0x4850410ca069d8b5184901884,0x224e65b048185402b45301901,0x605651888051d286985941904,0x490eb33061121450345301a02,0xb163289472012d4185941a04]),
(0x14c36000e33c36160318,[0x220310d29c66,0x36904c404ca],[0x6b16a4a0e6290610081a400ac,0x5a92d620e628c81008234180c]),
(0x14c36000e33c76141238,[0x41015073346c,0x4119d85400cd,0x369d81408aa,0x410310331da5,0x2201503334ec,0x411b10d29cc0],[0x6b16a49d0530c4101062800a3,0x610c8384aa5b4690080d400a9,0x5250621c4c28d610344600154,0x12904330a758d210343f80254,0x51d892888830d610341f00314,0x690a930cea5b1010085000344,0x2ada838d8a218490041580429,0x198920c28115476ac43c0431,0x6b16a4a0e6290610086700450,0x6b16621d45484021a02200451,0x6b16a4a0e6290610085b80470,0x6b16a49cc520c480046480489,0x2ada83858a218690080d404a1,0x1a56c3954d120810180f804a8,0x6888828cc95b0ea00441c04c1,0x1b58b52507314810086500530,0x690a930cea5b1010085bc0550,0x690a930cea5b1010085ec0650,0x6b16a4a0e6290610086580688,0x68ca9310ea5b10100842406c0,0x1a4ed5204b2198101422c0710,0x88a920c08331476ac43c0829,0x4a9053106d389610300c40914,0x418ab524676b0810086500928,0x6356950cc8394810081a00930,0x3ad8930daa215010085f40a14,0x21869289483b1610341f00b04,0x110cd5206b49d8101422c0b08,0x5b58329d444a0410180ac0b10,0x32d8828da9110ea00441c1089,0x3ad89311aa195010084241288,0x3ad8930daa215010085001304,0x6ad8519127520410180b41340,0x3948a4a1a662c610086701808,0x5242621da562c021a02201809,0x3948a4a1a662c610085b81828,0x1146621d4c4a1610344601904,0x3ad8930daa215010085bc1908,0x2ac6433047521210343f81a04,0x3ad8930daa215010085ec1a08]),
(0x240f1013058548f01cf8,[],[0x6b16a4a0e6290620806640031,0x635475a1262144100c0780033,0x390606214d309690944e80069,0x694026114808d6649c0800071,0x944d38c8a4ac083304f80129,0x6b16a4a0e62902310066801a8,0x6b16a4a0e62906208066c0215,0x6b16a28c414100649c0800231,0x191a742c01495423305280285,0x3b16a208066a0690944e80291,0x91a752c032a5023305300381,0x6a888614263a5631005f803a0,0x6ad80218223a0692a85280449,0x6a467611453216208066c0461,0x6ad80218233a0492a83f40509,0x21d862ada950c410206280528,0x6b16a4a0e6290610086740720,0x6ad80218623a8254a05300849,0x6a46761145321610086740854,0x6b16152507314831005f80858,0x690415a007199892a83f40885,0x9c042ada950c483304f80891,0x2144d38cca4ad810206280894,0x6a42761145321631006680898,0x1b5844a0aa59cc10085cc0903,0x3904160c0d321692a84540909,0x3b1602202668c492a84540981,0x1350b2292c2986101c6540988,0x62c4d50c812a50601c5e01049,0x6b16a0a507314831006781054,0x6b16a4a0e62906100867c1058,0x6b16a4a0e6290620046641089,0x6b16a4a0e6290610086801094,0x6b16a4a0e6290610086841214,0x629045a5a508c4601c5e01281,0x6b16a4a0e62906100868c1284,0x6a467611453216100867c12a0,0x6a46761145321610086801428,0x6b16a4a0e6290610086901444,0x6a467611453216100868c1448,0x6a46761145321610086841460,0x6a46761145321610086901604,0x68488615463a5631006781620]),
(0x24c3201180f0f679b300,[],[0x6b16a4a0e6290610086880054,0x62da331007515211203f40055,0x62da33110a3944102444c0154,0x6a888614c311d2102c5f801c4,0x5b1a742544198a10086880214,0x6ad802186549d411203f40215,0x6b16a28c464910101c0980254,0x6ad8821865128e102444c0294,0x229a62b10748c4102c5f80390,0x6b16a4a0e62906208069403c0,0x5b0cd28d444040249c6840451,0x62da33110a394410243b40454,0x5b1a742543218410146880514,0x4ac8c414c311da10286080544,0x6b16a4a0e520c410186980740,0x6b02b525073148310069c088c,0x2150d1b0474a8c102c5fc0894,0x4148260daa31d2102c5fc0914,0xb1a84a96521cc310069c0930,0x6b16a4a0e520c410186a00980,0x6b16a4a0e3118a10106a40984,0x5b1a74254628c410106a40990,0x6b16a4a0e610c810146881094,0x3316a195a10110249c6841205,0x6ad8821865128e10243b41214,0x22d262a18768c410286081290,0x5b1a7425431148101869812c0,0x6b16a4a0e520c410186a81403,0x6b16a4a0e3104062906ac1441,0x2a988234c311d2102c6781444,0x5b1a74254100c462906ac1601,0x628a66910748c4102c6781610,0x6858b52507314831006b81640]),
(0x3600078d98f60a01cf00,[0x22480642a1ab,0x640350232427,0x90a0ab18984],[0x6b16a4a0e61948100860c00ac,0x214e65a90c68c41024608014c,0x19985221a95040b11c1dc0151,0x308e56a9894106102c1a80154,0x520a3234eb604024980840681,0x2152619d4c6ac4102062c0854,0x690a84ac666284101c3880914,0x6b0e55a14610c810241980944,0x694c952c87604031202080950,0x69166494685098101c4040984,0x6b16a4a0e6284031106500a50,0x6b16a4a0e628c410106c80ca0,0x694c952c87604031204240d10,0xb58b52507314831006cc0d80,0x219672a5aa40c410303080e20,0x298e94308a68c4102c5a00e80,0x61d48590a6484031346a41013,0x2904969ccb604034285c01051,0x524e5434cc5888100c5ec1054,0x5b04968cc5204075205c01211,0x634c858cea484052086601250,0x63488598ea484031145b01610,0x6b08642caa48c4101c0c01620])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_9 : OK 13 L14 (d13_0_9.map (fun x => x.1)) := bat_ok (by decide) d13_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x24c30011e4f4fe003fc0,[],[0x6b16a4a0e62882020c6b40211,0x6b16a4a0a730c410106bc0380,0x6b16a4a0e4188203146c00501,0x524c5390686882062c2b40851,0x6b16a4a0e520c410186c40870,0x525076b0c520c4102c2c80980,0x4254d3b0c520c4102c31c1280,0x619a74292520c4102c2c81440,0x4152a5b58730c410106bc1600]),
(0x14c36000e33876160318,[0x1a01a041230ea,0x606902c408ca,0x1134cc41467,0x10069c8a08d62],[0x6b16a4a0e6284831006100053,0x12c68331a9510a101c3b400ac,0x4a90419587119610344480214,0x1944a305a442d2061c1e00425,0x5250621c4c28da102c460042c,0x9c892818642d4d10c4180431,0x6b16a49cc520c080882240451,0x59d854248d1006a0984200485,0x52506234ec2840312c17c04a1,0x234a9119683b0610281a804a8,0x104a65a08349da062842c04c1,0x690a930cea5b0410205bc0528,0x5250321c45619a102c4480614,0x234a64a9633b0410205ec0688,0x6858a59cc9414831006c806c0,0x194c74a1845344102c5ac0740,0x6b16a4a027314831006dc082c,0x194824b5465b10101c5c00928,0x5250c29ccd20c4102c0780a14,0x3a1262296c289a100c5180b08,0x4a90419587699610084481098,0x6b16a4a0e33148100818c12c0,0x220aa309a74b16100c4f41308,0x6ad854248730c410280b01340,0x515a2191693b0c10205fc180c,0x41d2458cc22a9a10301a41908]),
(0x24c32001e8c8c8783fc0,[0x41380644b58a,0xa4ac27309a5,0x71352a20563],[0x5b0c769043424a10284340054,0x21220914558ccd3b03e00055,0x5b0c7691481a4410143940154,0x390a26b066521610246300214,0x3316a190e90a0406944f00215,0x6b16a4a0473148100c0a80254,0x5b1a641d452040248c67c0311,0x5b0c7691481a4410144440454,0x390a26b06a3212102c6300514,0x5b0e869543124810186040544,0x6b16a4a0e520c410186d00740,0x212209145618676ac41c0815,0x5b0c769043424a10284140894,0x6b16a4a0e520c410186e00903,0x43582290ea304034ac6540911,0x1ada221987515210202100914,0x3b58852565204031186380930,0x212209145618676ac3e01015,0x5218b2b52730c41010164108c,0x3b16a21509184026986281211,0x1ada812987324a10101ac1214,0x415246354102ce31185cc1444,0x628856a4e640c4102c6681610,0x50d286b16521cc100869c1640]),
(0x2433101265353990701e,[0x561d02185a4],[0x6b16a4a0e61040520c67401a1,0x6b16a4a0e6290620806d40205,0x428ac480e468c2612c5e00215,0x6b16a4a0e628c410106d8021c,0x3316a1b487024281144f80285,0x5b1a6424ea1148100c68c0294,0x1a5a5231471190102c67c0384,0x6b16a4a0273148310069803a0,0x12d8119c8d024a64286000445,0x6b16a48507314831006d0044c,0x6b16a4a0e628c820046d40505,0x5b0e8694ca2040910c1540521,0x6b16a4a0e6290610086f00894,0x390616096d024a64286000905,0xa12a5b587314831006d0090c,0x6b16a4a0e628c410106f40980,0x1352562144384061ac4500981,0x6b16a4a0e6290610086fc0984,0x6b16a4a0e628c4101070409a0,0x41d2a5b586290610086f01054,0x6b16a4a0e62906100870c1094,0x6906a59987024281144f81205,0x49d066ad8a1148100c68c1214,0x335691b1051288101c6281284,0x6b16a4a0e628c410107141290,0x6b16a4a0e628c4101071812a0,0x41d2a5b5861040520c6741421,0x41d2a5b58628c410106f41440,0x42985489a4384061ac4501441,0x41d2a5b586290610086fc1444,0x41d2a5b58628c410107041460,0x6288568d271190102c67c1604,0x4052a5b587314831006981620]),
(0x30c0e041fc0301e7bfc0,[],[0x6b16a4a0e62882020c6e40051,0x6b16a4a0e628c410106e80053,0x6b16a4a0e62882020c6ec0251,0x6b1273296520c410206c40270,0x6b16a49d05308201906e40451,0x6b16a498a41882041c6f80501,0x4a1ab514831040733046c0503,0x6b16a4a0e4188203147000541,0x6b1655250730c4101070805c0,0x314e84906a6882062c3100a11,0x6b16a2a50730c410107100a30,0x5256d610662882041c6f80c01,0x5a9a940c452040733046c0c03,0x5256d61068388203147000c11,0x2a96d61cc940c410107080c30,0x6b16a49cc520c4102071c0d00,0x525a8390662882062c2b80d01,0x5256d618a83882020c6ec1051,0x619683948a48c410346c410d0,0x424e62a9a41882062c3101141,0x5156d61cc940c4101071011c0,0x6b16a4948838c410187201210,0x394cc5906d4882042826c1211,0x6b16a49cc520c410207241230,0x5256d620e520c410187201240,0x62cc72b5241882042826c1241,0x6b16a4a0e628c410107281250,0x5256d6148730c4102072412c0]),
(0x3c000f83ee0e03effc00,[],[0x4948a41ccd1882062c2bc0121,0x5106b498ad104083b04840123,0x61ccd42ca41882052471c0161,0x6b1673148a188204a072c0421,0x6b168398aa104041a47300423,0x6ad87328a41882042472c0461,0x62d4d314891882041c6c40521,0x4a9a8398a41882062c3140701,0x6a0ec598aa20c410247380d20,0x5b58941cc520c410287340f00,0x6a5073148c188205a87441021,0x598a41a0ed1040a4b032c1023,0x51cc522d28188206b07081061,0x6b1673292820c4101475410e0]),
(0x14c36000e37c76140238,[0x62095a73200c,0x430b10d29c06,0x4309cc54300d,0x620b4ac41807],[0x63569510c83944100c1bc0930,0x5b58329d444a0410180a40b10,0x6b16a4a0e43144100c1bc12c0,0x6ad8519127520410180a41340]),
(0xf818fe3e00003effc00,[],[0x51cc52250d1882062c2c00321,0x598a41a0ed1040a4b04880323,0x51cc522d28188206b07100361,0x4b58b51cc520c4102073403e0,0x4254521ccb188206b06bc0421,0x4a9a7418a41882062c24c0501,0x4a9a8398a41882062c3181401,0x6b1673292820c4101473c1c00]),
(0x2433181064353b90301e,[0xa03b48b08d42],[0x18805225ab3a0c15301c80035,0x3b00b4850a3148d10c4900055,0x86b491a5385483301c80215,0x3b14b495a4404031186141450])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_10 : OK 13 L14 (d13_0_10.map (fun x => x.1)) := bat_ok (by decide) d13_0_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x240f1213058548f00cf8,[0x66a8881952b,0x1405a5a610d01,0xb188ca0b527,0xd30c855a0ea,0x6059ccd128a1],[0x3a4086096d50cc40941840035,0x30ea0a50b214cd1884540055,0x61823394402212a5b41e00095,0x1c6c43561519222900d00129,0x1350b2292c298e100c65401a8,0x91aa02502594e33303f40215,0x111a742c01495433303f40285,0x1829110ec2a06a5b41e00291,0x5b0e6410204954d1884540381,0x6b16a4a027314831006a403a0,0x288676a1202316a0981c80449,0x86b491a5430ea0981c80509,0x131476a12620d610142140528,0x135256214430d6101c4500720,0x3a4086056d50cc42885940849,0x62da231060494275205b40851,0x2184c4356351d250040bc0891,0x6a4065a98708d042885940909,0x6ac0c48cc13a9042885b40981,0x531a23910b48cc10146fc1034,0x9c695a900699822900d01049,0x3b1640992d415431006a41054,0x63507494825196100c6541058,0x6a4065a98710d040941841281,0x5b1a6424ea20c410146fc12a0,0x229871b5253204102c68c1428,0x2352b5198240ca101c4501444,0x2352b5198240ca101c2141448]),
(0x10273010498c308c14e4,[],[0xb58b52507314831007400409,0x3b1a932c61510a81007400805,0x615a8218023ac6950409c10b0,0x61167425432b4c20800781130,0x134a63a12c20d6050409c1320]),
(0x31810c13087f80039df8,[],[0x10d0d4b0c4394205a846400a9,0x6b16a4a062398202907480409,0x6b16a491073144100c74c0700,0x2190d4b0202ac623a834c0889,0x2190d4b0ab080623a836c08a1,0x3ad0d4b0833144102847408e0,0x6b16a4a083398410147500908,0x51cc8290624b42062c2e81089,0x6b08b525073144100c75c1098,0x5250d61c833144102c2f81300]),
(0x31810c50107e03039df8,[],[0x6b16a4a0e6290201887580429,0x214e6430626a42052c3800509,0x6b16a491073144100c7600518,0x6b16a4a0c520c4101c7680b00,0x620e6291a91882052c3800c21,0x2256a634c541c4100c7600c60,0x6b08b525073144100c7701280]),
(0x31808390ee79800c61f8,[],[0x118855a8683b4204b046400a9,0x6b16a4a062398202907640409,0x6b16a491073144100c76c0700,0x214e86b020598625246e80889,0x6b16a225073144100c7300898,0x620e520da932c410286ec08a8,0x625a83a8c520c4102c38c08e0,0x6b16a4a0a4188203987740a01,0x51cc8290624b42062c2ec1089,0x6b16a4a0c520c4101c7781098,0x5250d61c833144102c2fc1300]),
(0x330007a19cc036183fc0,[],[0x4246122805618476ac5240055,0x58da720986424a10283f80154,0x6b08940c463aca10286b00414,0x4a84c584062a0ed1905f40415,0x6b16a49483120e10187800434,0x634c41ad454040249c6800451,0x5b04a4b4662a0e10105f40454,0x6b16a0a507314831007840603,0x214e86040658c4d4a86e80611,0x6b16a48c48398a101078c0914,0x6b16a4a0e62906208079c0930,0x619a54ad4440c4101c6680950,0x4352a59cc520c410304dc09c0,0x6b16a49483120c101c7800a04,0x6a98959cc520c410205d80a0c,0x6b08940c4732d410146b00a14,0x620e52352658c410286e80c50,0xa96c68c47314894007840cc0,0x21da358406424a26283f81015,0x6ad2c5040521cc31205d0110c,0x61d0d284044a8c312c4581114,0x6b10a49cc52040312c6381130,0x5a92d4040520c473304dc1203,0x495a66040440c4b51c6681211,0x4a96c68408398a311078c1214,0x4a96c688262906838079c1230]),
(0x3c002384e98384fc01f8,[],[0x6b16a4a0e62902018877c0109,0x4906b514e23350103054c010b,0x69ccc59062514204a07580189,0x219a53a50c1882052c3c801c1,0x11ca91988b434205304a40229,0x4906b514e23302043454c0249,0x6b16a4a0e6290201887880409,0x5b04d194e4329010245f4040b,0x634cb521272902010c6800449,0x61d0d4ac6a298410106ec04c8,0x6b16a4a0e6290201887900509,0x6b16a4a0e43144100c79405c0,0x3a0c95356c2902010c6800609,0x6b16a4a0e62904100c7980648,0x635283994520c4102c3900740,0x634cb52047214201a467c0829,0x429693b0cd20c410147780838,0x6b16a4a0e62142010c7880889,0x110c359d8d514204a07580909,0x62d4d32507188202146d80981,0x6b16a4a0e620c410147a00a20,0x234e92a0cb188205304d00a21,0x6b16a4a0e62904100c7a40a28,0x625a8398a41882052c3c80b01,0x620ed4acc520c410287000d80,0x498ac51c8342c410346ec0e08,0x221674b14d3144100c7940f00,0x6b16a4a0e6290201887a81029,0x6b16a225073144100c7ac1038,0x598a419d22434205304a41049,0x3a0c25356c214201a467c1089,0x6b1663a92820c410147781098,0x321674b14d20c410147a010c0,0x5a0e62b524188205304d010c1,0x321674b14d2904100c7a410c8]),
(0x2473101065363f80001e,[0xa031c640ad82,0x63b46b09142],[]),
(0x63cc7be1f000007bfc0,[],[0x41cc520d496882062c2d80191,0x39862081286948b5304b00193,0x52507315a41882062c7b001b1,0x6b0c55a92838c410107b801f0,0x41dac31483588205247bc0211,0x1896a080a46a5073305580213,0x3152b20d48388206347600231,0x2914c4a0e658c410347240290,0x20d683a8c5688204b04740291,0x2914d4256730c4103072402b0,0x6b10731483588205247c00811,0x52c62080e6614894347840813,0x6350731564188204a87c00831,0x6a4e6620a41882052c3f00881,0x5b08352441020e62b43b80883,0x4b4c562c83408203a838c0891,0x42ce920cc5608205347940a11,0x6b16a4a0c520c4101c7c80a80,0x6a4e8618a41882052c3ec0a81,0x3a14c498a458c410347200a90,0x6a928398a4188205b03d40e01,0x3994c2912858c410347101a10,0x6b16a3152838c410107d81e00]),
(0x318081930e39400c50f8,[],[0x6b16a4a0e6290231007b40128,0x69166131251a14101c20c0150,0x6b0c4484eb2a9031007b40700,0x6b16a1a507314810080c00894,0x4a1ab130a4398610280a808c4,0x20d4c3344b2a12101c0ac1094]),
(0xf8233f0018070ec61f8,[0xc75002348968],[0x6b16a4a062398202907c40089,0x4a0a452c203b0c313478c008b,0x390694184a2b4205b067c00a9,0x4adac20d453a04101870001a8,0x6b16a20d28398410147cc0428,0x498e40814b2b0624345700429,0x6b16a3152820c4101c7d00438,0x6b16a314834a04101c7d40468,0x491472b420418625b06680489,0x6a9075b0c520c410247780498,0x331a95a0e3214410287a404a8,0x621476a4c520c4102c3a804e0,0x6b16a4246231c202147c40889,0x6b16a398a4188204a07e00a01,0x4b50b080e6291431305c80a03,0x42cc74a820290626b06d00a81,0x6b08b525073144100c7ec0b80,0x5a126290203b4625304e01409,0x6b164525073144100c7f01418,0x6b14941c833144102c7f41a00,0x53528290623982062c2f01a01])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_11 : OK 13 L14 (d13_0_11.map (fun x => x.1)) := bat_ok (by decide) d13_0_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0x330086066cf336183300,[0x11350431c65,0x220306729106],[0x6b0c449d6550c410207b40150,0x6352430c4551d610207b40414]),
(0xb0c87be130001863fc0,[0x415006442d27],[0x22cc76040928d0d12840c0115,0x3346c58887515210201900154,0x6b16a48c48398a10107dc0214,0x6b16a48c48384062907e40411,0x6b16a0a507314831007e80e00,0x6a98b4040311cc5224164110c,0x2b0e868c4a3112102c3fc1114,0x5316968c47314810205841130]),
(0x31c00781e7f7ffe00000,[0xc7280445846c],[0x518a83b4834882062c2f40091,0x594873342050c494304c80093,0x6a0e62ad841882052475c00b1,0x6a0ec31483588205247f40191,0x63528398410148352c3c40471,0x6b167328a4188204a07f80481,0x4a9662b041010683b479c0483,0x6b1641a8c5388204a07780491,0x6ad8a398a4188204247f80581,0x5b58941cc520c410287b80c70,0x51cc942ca460c410347080c90]),
(0x330086407cc036183fc0,[0x64409200ada7,0xe8209600a583,0x8342440585a7,0x10722c4018589],[0x5b045301a4428e30a451c0055,0x6b14859cc520c410245d803c0,0x6b14720c464aca10205a00514,0x6b16a4a0e6290620807fc0530,0x6348752ca648c410205a00550,0x6b14959cc520c410205d8060c,0x6b16a0a507314831008000a03,0xb58b52507314831008040cc0,0x6854b6148732503100804110c,0x6342a59487325031008001203]),
(0x30c0a1998f38c000331e,[0x222a507581a6,0x2232507015ab],[]),
(0xb0f07b8100301863fc0,[],[0x2204a2b4e3325610304440254,0x499472040560c4b4345880611,0x4a0ab204076a8c31305d40614,0x6ad8a18407325052088040630,0x4a9ab61cc3114810205800a0c,0x6b16152507314831008081900]),
(0x330007e00cf336183300,[0x1588e32a086],[]),
(0x301c8c1309fe000ffc00,[0x231100962ca8,0x620956043124,0x221a12402cac,0x430156143124],[0x3088a4a0ed28c2062c19000a9,0x6b16a491073144100c80c0700,0x495a65b104188203a866808a1,0x4a96c434c520c4101c79c08e0,0x6a88b624c541c4100c15c1098]),
(0x148f26100a3cc209f01e,[],[0x6b16a4a0e6290620808100085,0x6b16a4a0e60948310081400e0,0x6b16a4a0e6290620808180415,0x6b16a4a0e628c4101081c0460,0x5b58849ca6204031283440493,0x6b16731461011424a08100495,0x6ad8941cc520c41028344049c,0x6b16a48507314831008200710,0x398aa4a1ac58c4101081c1810,0x3982a4a1ac594831008141880]),
(0x301c8c301876030ffc00,[0x411812562c88,0x62095005b124,0x430a40542c8c],[0x50906490ed28c2062c1ac0429,0x6b16a491073144100c8240618,0x4a96c334e81882021478c0c21,0x6b08b525073144100c8281180]),
(0x318083930e79800c61f8,[0x623a501019ab,0x623a501581a6,0x43321213ada0,0x43098093b568],[]),
(0x148f26020a3cc21830de,[],[0x6b16a4a0e62906100882c0034,0x6b16a48507314831008300310,0x6b16a4a0e62906100883404a4,0x4a905311876840312c74804b0,0x6b16a4a0e60948310083804c3,0x6b16a4a0e62906208083c04c5,0x6ad8941cc520c4102835c04cc,0x6b16a4a0e628c410108400700,0x5242d62d07314831008301810,0x5250d62ce628c410108401880]),
(0x18e31c00e073f7ff8000,[],[0x4a0e6291a3130205a88440049,0x4a0e6291a313161028848004b,0x39928291ab080626288480059,0x4a0e62914c18961034844005b,0x4a0e669483130205a884c00c9,0x4a0e6694831316102885000cb,0x399286948b0806262885000d9,0x4a1aa1040520ce662c13c0239,0x41dac31562080835248540241,0x41dac31562081441a48580243,0x399ac29163128204a085c0249,0x812829183129673345c8024b,0x399ac2916a188204a08600259,0x41d8d598a2080834a885402c1,0x41dac598a2081441a486402c3,0x399ac59483128204a086802c9,0x105ac2906b5250730014c0638,0x3154920da83ac410307b00648,0x52507315ac20c4102c86c0658,0x20d076a9262ac410302d806c8,0x5a9ac4a0e6290620807b807c0,0x6a92810407330a41ac13c080f,0x6b107315641a8410248540848,0x6b0e6291610246252085c0849,0x6b0e62916102543120860084b,0x6b1073156a20c410248580858,0x4a0202918b398625345c80859,0x63507598a41a44102885408c8,0x6b0e6594810246252086808c9,0x6b107598aa20c4102486408d8,0x6b16a29062080e64a08700a01,0x6356829062081273288700a03,0x5a9ac29067324410208700a08,0x5b127104062a8834343e40a09,0x5b127104062a9041b43dc0a0b,0x5a18d29069398410288700a18,0x49d6c1040820cc55343dc0a19,0x4b58b20d02080c53a83a80a41,0x6b16a315220810419c8740a43,0x62d2d20d0629c410283a80a48,0x4a90629163134203b06e00a49,0x5a9ac3152820c4101c8740a58,0x4b58b41062080c53a839c0ac1,0x62d2d4106629c4102839c0ac8,0x4b58b41cc520c410283c40bc0,0x6b041290683996a48014c1807,0x524c520da2081075b07b01841,0x41d49315a2081841ac86c1843,0x41c836a922080c55b02d818c1,0x6b16a4a0e3104c52007b819c0]),
(0x318083d01678030c61f8,[0x623a12102da6,0x233250259da0,0x613a4025a1a6],[]),
(0x141f1c180c7f80001df8,[],[0x6b16a484052206239882000c9,0x52507304052346262c8140409,0x6b16730405228624a081404c9,0x6b16a48828398a41808780700,0x6b16a49cc520c4102087c0b00,0x6356951cc2080a41a087c1300,0x6b0eb5250520c4101888018c0,0x6b16a49cc520c410208841900,0x6356951cc2080a41a08841a00]),
(0x141e3c100c7f80001df8,[],[0x6b16a49d0520c4101887c0700,0x6b16a4a0e520c410188880b00,0x6b16a4a0e520c4101888c1140,0x524ed62d0520c410188841880,0x6b16a4a0e520c410188901a00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_12 : OK 13 L14 (d13_0_12.map (fun x => x.1)) := bat_ok (by decide) d13_0_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0xe1d0ffc0001830ffc00,[0x620a96540089,0x430a8a442c09],[0x2992b1894c21c204343fc0229,0x6b16a3152820c4101c8940238,0x6ad8920cc541c410281501218]),
(0x3c000f9c0e0e03effc00,[0xa41894b0812d,0x641152a02c2d],[]),
(0xe1f03bc0181830ffc00,[0x430ad2a2a004,0x430a8ab49008,0x620288141569,0x2302d222a144],[0x52dac1892641c810141c4002b,0x52dac189253a0202181c40429,0x6b16a3152820c4101c8980620,0x31d0b1894c290204b460c0621,0x6b16a41cc520c4102489c0660,0x6b16a291283984100c1941418,0x52dac20d253a0410181bc1428,0x6b1493150720c4102c1681600,0x6a1673152c20c410288941620]),
(0x330087a61cf006183fc0,[0x624112159da0,0x6121da258128,0x44484e868163],[]),
(0xe1e0ff00601830ffc00,[0x620952a5a004,0x611296548088,0x430a96549008,0x23500a249168],[0x4a146080ec1896523459c0423,0x5356920d07314410308240a18,0x6ad2c20cc541c4102815c1218,0x6ad8a104e64a0a41801941418]),
(0x133311a21c00c469f01e,[],[0x6b16a4a0e6290620808a00095,0x6b1672992a204031208400160,0x6b1672a4c3104045208340191,0x6b16a4a0e6290620808a40215,0x6b16a4a0e628c410108a8021c,0x6b16a4a0e6094831008ac0460,0x6b16a4a0e6284041888b00481,0x4a90c69cc520c4102c7480590,0x635675250520c410182e80990,0x6b16a4a0e6290610088b41214,0x6b16a4a0e6290610088b81814,0x6b02b52507314831008bc1910,0x6b16a4a0e628c410108c01a10]),
(0x133311a21c00c47830de,[],[0x6b16a4a0e6290610088c400b4,0x3a48c6a968284031184d00143,0x6356729948484041888c401a1,0x5b584520a93040311c71401b0,0x32d8268ce8504042a469001c1,0x49c8b2a18a68c410184d0021c,0x5998752043690a10246900234,0x6b16a4a0e6094831008c80443,0x6b16a4a0e6290620808cc0445,0x6b16a4a0e628c410108d004a0,0x214c21a1a96040b51c70c04a1,0x290cd624481ad4101c70c04a4,0x6b16a4a0e6284041888d404c1,0x29c8d6216648c410285480530,0x3948b499a8604031285480590,0x6356729948488241808cc0605,0x635670994848c452008c8060c,0x6356729948490610088d40624,0x6b16a4a0e228c860048a00845,0x6b16a4a0e6284041888d80941,0x3948b499a8604031285700990,0x6356352507314810082e409c0,0x32d8968ce85044401466c0a05,0x59987521236900111466c1045,0x29c8d6216648c410285701130,0x6356728948498032048a01205,0x6356729948490610088d81214,0x6b16831c69504052082e41230,0x9c0c59945409a91905281805,0x5a0691198a694e10104a41814,0x1194b495a860c8101c54c1844,0x42c6c6a926104053904a41901,0x6b02b52507314831008dc1910,0x6b16a4a0e628c410108e01940,0x3094d621654840321c54c1a01,0x6356729948484031108e01a10]),
(0x330087e00cf306183fc0,[0x820a1235b407,0x820ad23434e0,0x830a5076ac02,0x4448c270216d],[]),
(0x13c305a09c030163ade0,[],[0x2a14b60da63888900444000a5,0x6b16a4a0e6290610088e40148,0x6b16a4a0e6290620808e80149,0x6b16a4a0e6290620808ec0185,0x2a14220ccd3ad8900444001c1,0x6b1641a0c72a9210088e40224,0x6b1641a0c72a9220808e80225,0x6b16a4a0e4184061148cc0449,0x331a429d2852c231004c00458,0x6b16a4a0e6290620808f00461,0x6b16a4a0e6290620808f40481,0x290cd6092b520e100c70c0483,0x6b16a49d04184023148a00485,0x12d89514c740c8d0048f00491,0x6b16a4a0e6290620808f804a1,0x4b58b51cc520c4102046404a4,0x6b1641a0c72a9220808f804c1,0x31caa4a1841b44102c8b80548,0x6b16101c881a9223148a00581,0x1904a6950c59cc102477c0584,0x4b58311ca622d4102046405c0,0x6b16a4a0e6290610088fc0618,0x6b161020871a9261148cc0621,0x31cad1208c1a92102c8b80624,0x331ab09d09510a31004c00630,0x4b58b518e42890100c4640858,0x63565224e830d410082ec08a4,0x5358459d053092100c4a40948,0x1904a6950c59cc10247a80984,0x6356352507314810082ec09c0,0x431a958c85308e102854c0a18,0x5358249ca83116100c4a40a24,0x4b582418872ad4100c4640a30,0x3914b620a668c410246841058,0x1114b60d0d0a4e60140801061,0x6b16a4a0e6290610089001148,0x30c4c5914d2a50101c8341218,0x6b1641a0c72a9210089001224,0x39143120c56ad810246841230,0x6b16a4a0e6290610089041810,0x694e230d046254102c8c41818,0x6b16a4a0e6290610089081824,0x4296c6948730c410247581830,0x42963114e4331a10247581850,0x1152a6910c59cc100c7901860,0x42c2c6a545310e31004ac1904,0x42c8c6a545308e100c49c1908,0x6b1641a0c72a9210089081940,0x42c823a4aa331a100c49c1a04,0x22562194e6431a10285501a08,0x694e950c88608c102c8c41a10]),
(0x303c380e07f7ffe00000,[0x4409d832ac06,0x83088e66140b],[0x50c47330a4584094345840093,0x698a941d8b50c410101801070]),
(0x10f341a81300c9980cde,[],[0x290623b16d484064289000191,0x6b16a4a0e520c4101890c01b0,0x2906c588e1035264289000245,0x6b1683a9231148101890c024c,0x6b1641840831ca25248f80415,0x6b16a48c48384062148d40491,0x531a84ac2520c473004c404b0,0x6b16312921020e62148d40605,0x531ab0a123114873004c4060c,0x6356940d4521cc10082f0084c,0x6356352507314810082f00930,0x214b604a2698e91904e81015,0x6b16a4a0e628c410109101190,0x6b1683a923118a10109101244,0x12969431a6390a100c7581814,0x4248d614c312d4101c7041844,0x424853358b50c4101c7041910,0x52c2c6a12730c452004a81940,0x425663b1a520c410285541a80]),
(0x330087c610fc06183fc0,[0x620a1245b407,0x6411d2143560,0x641250169d60,0x640a50b69c02,0x6258489401a7],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_13 : OK 13 L14 (d13_0_13.map (fun x => x.1)) := bat_ok (by decide) d13_0_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0x21e103f306067ce001f8,[],[0x3b1ab18820324a45208380069,0x6b16a4a0e61882029091400a1,0x618e56a88b081031248c000a3,0x69cc560c4b410205248b800a9,0x6b16a290624a0203989180209,0x3b58b18820329052248c8020b,0x5b14d29020188e64244c40219,0x531ab1892441c203148a80229,0x5b52c20d47314410204740238,0x6a0e6290624b0205a89180269,0x6ad4941cc520c410307bc0278,0x5b0cd4a8203a0622144c00289,0x6b16a4a0e61882029091c02a1,0x618e56a564080624288c004a1,0x6b164525073144100c9200c60,0x6b16a4a0c520c4101c9240c80,0x6b16a4a0e620c410149280ca0,0x4a9ab3148341c410307600d80,0x6b16a4a0a41882039892c1281,0x6b16a4a041398a41809301380,0x6b16a4a0c520c4101c9341480,0x61d066a820188a44ac8bc1481,0x6b16a41cc520c410249381580,0x6ad493148341c4103075c1980,0x6b16a41cc520c4102493c1c00,0x6a16762483314410287d41c80]),
(0x133311a211cc0469f01e,[],[0x6b16a4a0e6284041889400091,0x6b16a4a0e628c410109440093,0x6b16a4a0e6290620809480095,0x6b167288230192452083c0115,0x6356729948490610089400124,0x6356729948488241809480125,0x635672994848403110944012c,0x62d48215a93840311891c0160,0x31cad5b06a120810248b40164,0x5b14d3a50520c4101891c0290,0x398a3129ac584082248b40291,0x6b16a4a0e62906208094c0405,0x6356729068119410248d40407,0x6b163120e4284065248d4040d,0x6a58b51cc520c4102036c0413,0x6b16a49061020e23148a40415,0x6356728823019482248cc0425,0x6b16a498a4120e100c8fc0464,0x6b16100ce22a0865248cc0485,0x398a3135444840862c8b40491,0x6356300544488c83948a40505,0x4b586215675040312036c050c,0x314895a90d6040311c3740513,0x1840729948489a462c94c0515,0x298886352a58c4101c374051c,0x31caa4906d1218102c8b40524,0x62d48215a9384031189140560,0x62d4831da92840311092c0660,0x63565111464840838c8fc0681,0x5b14d3a50520c410189140690,0x5b14d2a50730c4101092c06c0,0x6b16a4a0e628c410109600860,0x31cad10d89591010288b80864,0x6b16a4a0e6290610089640924,0x6b16a4a0e628c410109680960,0x314e95218d20c4102c8e00a60,0x4b584415675040311834c0a90,0x2a08a325ac58c4101c2e80ac0,0x6356729948484041889641091,0x6a58b51c8540c4101834c1160,0x4148d5b1493040311c2e81260,0x6356729948484031109601280,0x398ac5a5a3104044288b81281,0x6356729948484031109681290,0x298ec235285040312c8e012c0,0x6b16a4a0e628c410109701840,0x6b16a4a0e628c410109781860,0x5a8a722588684031184b81890,0x218e86352a58c4101438018c0,0x6b02b525073148310097c1910,0x52cac6a0e920c410184b81920,0x63487299285040312c8c01940,0x6356729948484031109701a00,0x6b089520e628c4102c8c01a10,0x310e95a90d604031143801a20,0x6b16a4a0e628c410109801a40,0x6356729948484031109781a80]),
(0x21e203f007867ce001f8,[],[0x6b16a4a062398202909500089,0x6b16a4a062398a1010954008b,0x6b16a4a0e61882029095800a1,0x6a14961c8b188c10148e000a3,0x6a0836184b3942052490800a9,0x6b16a4a0e61882029095c02a1,0x6354b188a4498203a03bc0469,0x6356441d493144100c86c0478,0x215483342049c625b06780489,0x3b1a95a083314410287940498,0x6a149615641882031c8e004a1,0x6212d290203986252c8600861,0x6b16a4246231c202149500889,0x42ca64a8e4188206b070408a1,0x6b16a398a4188204a096c0a01,0x6b16a398a4189210209740a03,0x5b12d20d47314410207d00a20,0x43149290c7188206ac90c0a21,0x4a98d3148341c4102c7600a60,0x42cc74a820290626b06980a81,0x5b12d31d4520c410207cc0aa0,0x5b10d314835244101c7f00b80,0x4256c298203b4622285f81089,0x6b107314835a4410287ac1188,0x6b16a4a0a4188203989841281,0x6b16a4a041398a41809881380,0x3a50b31483634410288741408,0x3998b188206a4a44288c81409,0x4ad4d3148341c410308581418,0x6b16a4a0c520c4101c98c1480,0x6a56a61820290623a08dc1481,0x6b16a4a083398410149901488,0x6b16a41cc520c410249941580]),
(0x24e103a7fc0007ff8000,[0x851a4060a982,0x432840a499a4,0x222a803325a4,0xc51100950583],[]),
(0x12e303a0138c00f381f8,[],[0x6b16a4906241c203148b40429,0x635672a8c40806242496804a1,0x6b16a4a0e43144100c9981240,0x6b16a4a0e620c4101499c1840,0x6b08b525073144100c9a01900]),
(0x12e313a0118c00f381f8,[0xb32888094e3],[0x6b16a4906241c203148b80429,0x5b14d3a50520c4101892806a0,0x6b16a4a0e520c4101899c1240,0x6b16a4a0e43144100c9a41840]),
(0x281c3c4ce187ffe00000,[0xe618085105aa,0x433814121985,0x23128a7010cc,0x623840a21985,0x433288101587,0xc72802368944],[0x5b4c43a8202a583120308008b,0x6ace9519831202029022c00a9,0x314eb53088080624b465002a1,0x6b16a4a0c520c4101c9b402e0,0x6b16a4a0a4188203989c00a81,0x6b16a4a0e6104a41809c40b80,0x4a98d3148341c4102c79c1260]),
(0x7e20ff0078070e39c00,[0x8502d070a4c3],[0x6b16a4a0a4080623988bc0099,0x525063b062080a46ac8300281,0x6b16a291280806239897c0439,0x5b1a83154920c4101c9200478,0x6b16a3152820c4101c9a01420,0x6b16a41cc520c410249a81c00]),
(0x9e0b39ce879800001f8,[0xe60212228c24],[0x6b16a4a062398202909ac0409,0x6b16a491073144100c9b00700,0x6b16a4a0c520c4101c9b81500,0x6b0e8524833144102c9a41880]),
(0x13e243a01e0180039df8,[],[0x6b08952c6241c203148c00489,0x6b16a49107188203148c004a1,0x6b08b525073144100c9a81900,0x6b12a590c541c4100c9a81a00]),
(0x330083a61c7086141fc0,[0x43424813ada0,0x22190e80256d,0x2312568690e0,0x6111c890350b],[0x618e84a963234201141b400a9]),
(0x203c781feffff0000000,[0xc719408091a2,0x444040331d85],[]),
(0x7e163b8f38000001df8,[0x1074802228d46],[0x6a50731483130205a892c01c9,0x6b169398a41a8410209b80608,0x635493996520c410208900640,0x3b54849062080c562c9980901,0x6b16a3a50520c410189bc1600,0x5258d59cc2080a41a08881900])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_14 : OK 13 L14 (d13_0_14.map (fun x => x.1)) := bat_ok (by decide) d13_0_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0x141f2c10180384f381f8,[0xa32da4094e3],[0x525076ad8620c410149b801c0,0x4292669d8520c4102c99c0540,0x32922214e3430206ac8fc0629,0x6a18b524c520c4101c3900638,0x634a651d0920c4102c99c1820,0x634c74ad4820c410149b81880]),
(0x330083a31c72031061f8,[0x43098e86a560,0x624192101dab,0x22424c33ada0],[0x5b5074b062518202901b00449]),
(0x10f360201300f79780c0,[0x8312d86504a0,0x8312d86500a1],[]),
(0x306083b811f203f3e000,[0x23100856a566,0x43081246aca6,0x2312da02a4c4,0x620808532d2d,0x2312564300ad,0x4302da1224c5,0x41024c322da5,0x2312c053248d],[0x3a1495b1a620c410148940158,0x6b16a494c241c201904f40189,0x119255a98d41c201904f40609,0x2990c228eb188204b46c80621,0x3356c5250720c410148940c18,0x3a14922dac3144100c9b40e20,0x6b16a4a0e6188202909c810a1,0x59c8a430c5188204b46c81181,0x6348b525073144100c9b411c0,0x31d285a98d188202909c81221,0x6b16a4a0e6104a41809cc12a0]),
(0x10cf60201300f2f59200,[0x41314332da1,0x22190ac500cb,0x22010a61ad8a],[0x32d8d20d092a8e100820c050c]),
(0x10cf60209300b6778300,[0x41a8c24302d,0x223100b61543],[0x52d2d618a838c8100819800ac]),
(0xfc03f8fe0f0f1e00000,[0xc70144448c2a],[0x6a50733041014835a893000f1,0x52582080e6414836ac8880411]),
(0x330087a61c7006141fc0,[0x6111c890350b,0x430a1a43812b,0x41400833ada9],[]),
(0x10cf6000930076759220,[],[0x6b16a4a0e6284831009d00054,0x32d8d20d092a84101c20c00a4,0x5b58a4a0e6290610080900528,0x5b58941cc520d410080a80588,0x6356a498a83904100c5f40688,0x3942a4a1a662c831009d01804]),
(0x148f26121904c47830de,[],[0x6b16a4a0e6290610089d40034,0x598a74288c48c41034704003c,0x6b16a4a0e6284041889d800c1,0x6b16a4a0e628c410109dc00c3,0x1840511d865910d4a88cc00c5,0x224675204b315a10306740134,0x32d8019d09509a50905300185,0x435493144322d8101c7a80194,0x629676a48540c4101895c01c0,0x4254219d6d604062148d801c1,0x3ac831218a694c10244a401c4,0x535843a4c8584031144d40230,0x4254b6b044398a100c9000234,0x31c8c4356a48c410143c8041c,0x21d491944b6a0c10306900434,0x6b162199444840839496404c1,0x314ea4256d610610089d80504,0x32d85388030b5244288cc0505,0x314ea4256d604031109dc050c,0x21ca260d48499a102c8d80514,0x32d85390481b5210288d40524,0x431a429d4648c4102c5700530,0x2254230d6d620e10149640544,0x2a0874b56c5040311895c0580,0x5358340887584053244a40581,0x6b16238d48498810148d80584,0x2a0874b56c504031189580590,0x429246b0a638c4102c98005c0,0x6b16a4a0e6290610089e00624,0x5256c6a0a62040311c3800630,0x531a959cc8094831003bc0643,0x6b16a4a0e6290620809e40645,0x6958b5250730c410103bc064c,0x5256c6a086384031143c80843,0x425421b0a4384066ac8d808c1,0x535863a42858c452004e00930,0x19049299486840b61c7a80981,0x629656a4c740c410109840990,0x629676a48540c4101895809c0,0x535843a4c8584031144980a30,0x40c8269969614e10289081034,0x40c4521d865840d4a88d410c1,0x6b16a4a0e628c410109ec1220,0x40c46215a96040b51c6f01221,0x4b1a6290481ad4101c6f01224,0x3254b6b08828c4101c9101230,0x314ea4256d604041889e01241,0x314ea4256d604041889d41801,0x62487520ab304031347041803,0x4b16233488184053a89081821,0x4288c5b4a93040311c7181830,0x5b44928d44384083306901841,0x5984742864484056b06741881,0x42c2649d8a694831004e01890,0x32544395a86040312c57018c0,0x42cc449d8a68c410144d41a00,0x21c4b635484840628c9001a01,0x42cc449d8a68c410144981a10,0x4148b635464840311c9101a20,0x310ac4356a48c4101c3801a40]),
(0x303091e202fc05efc000,[0x22218a900dab,0x41198a9581a4,0x414986469560,0x2222d26281a3],[0x5b427128c5230034a00e80095,0x6b16a4a0e6284041889e80481,0x6352b520e6284041880f81091]),
(0x36000f8f19f60c039c00,[0x620a4a45b408,0x61488a4021ab],[]),
(0x307091b812f105efc000,[0x64100ab48586,0x222012628dab,0x641140b49981,0x22200c958da5,0x831016530589,0x41224062ada3,0x22300646aca9,0x835802261925,0x223008b48cad,0x83098ab48182,0x645802660925,0x411ad26281a4],[0x3ad2c69944404031146c80093,0x115646b1074806a09843c0095,0x619432a089389610344140164,0x288e84b08b6a82019843c0185,0x59c8a4198968c410146c8018c,0x6b16a4a0e628c410109f00460,0x5b5074a8c5130610102100464,0x331243a06a284025b44140611,0x634c72a14b484031109f00620,0x6aca6128e84840c1902100621,0x6b16a4a0e628c410109f40660,0x328eb6112240da10146580894,0x2a5666208750c41034668090c,0x6b0e832563504052089c00a90,0x6b0aa49d0458c410189f40c60,0x6b16a0a50731483100a400e10,0x6b16a4a0e628c41010a440e20,0x494e4520cb604031346681013,0x634e83254b08c45200a401160,0x4a06a32c8c384022b46581181,0x6346b52507314810089c011c0,0x634c72a14b48403110a441460,0x6348859d45484031189f41620]),
(0x30c0c1e80b30c806331e,[0x41320e9581a5,0x412a5003ada6,0xc512ce00a588],[0x28da459d22520c10301b40194,0x6b147110610192b2a05ac0485,0x6b16849883128e10149f41184]),
(0x31c0c1a197300980331e,[0xa611c0b0a189,0x223200959da5,0x22324083ada5,0xc512c0742581],[]),
(0x10f360207300c79780c0,[0x400a98469868,0x416008369949],[]),
(0x330093e00a71831c01f8,[0x4132568680e3,0x4309da94180b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_15 : OK 13 L14 (d13_0_15.map (fun x => x.1)) := bat_ok (by decide) d13_0_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0x10cf6021930032f59200,[0x801b0416a8c9,0x32052c134aa],[0x32d8d20d092a8e100820c050c,0x288c41a18b5352101c0b0120c,0x1a44d220c55b14101c20c1c00]),
(0x118ec64001f63a667000,[0x642ada908102,0x41594c720183],[0x6b16a4a0e628c41010a040340,0x32565628e440c410341f80550,0x5b12d31507204031287dc0650,0x62d2d41cc520c410287dc0710]),
(0x10f3e00063c3c679801e,[],[0x6b16312921020e62909f80045,0x6b16312928384062909fc0051,0x6b1610284321d092989640055,0x6356838403129262909fc0105,0x6b16a4948838c41018a000113,0x625a53840a598432206f00115,0x6356321d01028492989640145,0x4b1aa59845384032206f00151,0x52d031040521ccc6a485c0431,0x63543104052250732c8440433,0x3a0c101483125ac5a83a00435,0x5b58520c4941cc10284b0043c,0x6b1631254101d062149f80445,0x6b16311d49304052209dc0451,0x6b16101d4930c851209d80455,0x531a52192b40c4101c3bc045c,0x62da41a0ea498a208086c04cc,0x635693040311d452209dc0505,0x6b16a4948838c41018a080510,0x6b16a48c4838406290a0c0511,0x49cca6948860c4102ca080513,0x6b16a48c48398a1010a100514,0x2a14958403334e41304500515,0x6b16a49cc520c41020a140530,0x53589314831040742c6a80531,0x42dac304052254311ca080534,0x6356930c8101d451209d80545,0x63568398aa48c41010a100550,0x41543334e9584041304500551,0x4adac1150a38c810189e00554,0x629ab40c452192101c3bc05c4,0x5a90521cc31040c6a485c0701,0x6b145225031040732c8440703,0x6356520c4a49cc1020a140710,0x6a983104093148742c6a80711,0x6b16941cc520c41028a180730,0x41cc3125a10148c5a83a00741,0x5a1a52254c3040311ca080750,0x6ad8941cc520c410284b007c0,0x6356311c81028c54a09440845,0x52163131a731481024860084c,0x6b16312887404053249fc0851,0x6b161028c311c854a09441045,0x4296731483131a102486010c4,0x6356740403128853249fc1105,0x6b02b5250731483100a1c1803,0x42d4100c45231a73248681804,0x6b16520c4102928398a201805,0x5358100c4521cc942c84c180c,0x5a145231a100c473248681840,0x635610292520c48398a201841,0x5b4c522543120e10306a81844,0x6a98521cc100c4942c84c18c0]),
(0x118ec64200f63a667000,[0x6402da911501],[0x22da5620674840a1181d00151,0x591a519d884a8410181d00154,0x325655308768c410201f80350,0x6b16a4a0e609483100a2404a0,0x6b16a4a0e628c41010a280540,0x5b12d31507204031287dc0650,0x62d2d41cc520c410287dc0710,0x4996521d4c684031203fc0a50,0x325655308768c410203fc1310,0x59844494685040d3b04041811,0x32c441a125534e10304041814,0x62cad5250730c410106cc1a10]),
(0x330085c610bc06122de0,[0x4122da940067,0x225900938da8],[0x114646a5683298101c4180285,0x619632a8e4409210343980524,0x1186a424876b1610142d40924,0x12926214676b1610201ac0d04,0x5b5884902a398a31001cc1124,0x4292d280863882362c0d81205,0x5b5874890a3148100c22c1224,0x5b5874890a3148100c1b01284]),
(0x103ed8480330f8663300,[0xc502da911d01,0xc501d0912da1],[0x6b16a4a0e3118a1010a2c0384,0x6b16a4a02731483100a30048c,0x1a8a6411a262d2101c4100494,0x2a1445a44100ccd3b03b40505,0x228c561da312d210206dc0584,0x3a8c94358100c4522c57c0740,0x6b16a4850731483100a340843,0x3a12652da1190ac0081e01015,0x591a519d22520c10301d01094,0x6b16a4a0e3118a1010a381284,0x3a8c94358100c4522c59c1340,0x62d4d4a0e6290620808941380,0x62144488a1018676ac4441805,0x594875212100c4c3346101841,0x6b02b5250731483100a3c1a40,0x2a9692358100c473205801d00]),
(0x36000fc318760c0ffc00,[0x43095696a004,0x620a4a44340b,0x411a1a558089,0x4148c85021ab],[0x6b147290c90816312065c0423,0x51dac080c92916312065c1023]),
(0x330085c6107c06122de0,[0x4159069381a8,0x4158c8901da8,0x220250b69c64],[0x299ab61d4448d001042240059,0x3b0854094932da100c5000458,0x39128515861b56100844804a8,0x1190a38c8562d210341980518,0x328642b44b4b0e10205b81118,0x299ab61d4448d000885201209]),
(0x330087e10c7306141fc0,[0x6209da94100b,0x620916869c09,0x620a5672010d,0x620a1245b407,0x61110e802d2d,0x43484e82016d],[0x425471148c30d610345ac0423,0x51d0928866611610345ac1013]),
(0x150e3e4018c30e000cde,[0x167024c409462],[0x5984469d89284034284040451]),
(0x103f602410c131f9b300,[0x410314522cc3,0xa0509a65a181,0x62b10d12921,0xa2ada8118e1,0x4102cc51b144],[0x2ada2231091982a01c17c00a5,0x325642a98d19c4102019801a4,0x51d8259128694c100c5b801c4,0xad0d4898a3948030c4680485,0x230e84a963694410181a40494,0x1216a6112d394c100c5c004c4,0x1a8ac3208d12d2101c4000644,0x391855212d30c4102c6a40690,0x6858b5250731483100a4806c0,0x4154d20ccc12d2101c4000924,0x230e84a962694c100c5b81144,0x63569414821982a01c17c1205,0x52d2d618a419c410201981244,0x1216a6052d3948030c4681805,0x51d8359128694410181a41814,0x4308d49d4530c4102c6a41830,0x22d0d4898a394c100c5c01904,0x4b0274354b31483100a481920]),
(0x106f6024118072f3e020,[0x220314322cc5,0x221a8ab3008c,0x2202cc323145,0x411818532c8a],[0x41d2c3088d5a8030941c000a9,0x51d8259128298610345b80158,0x1a4ed220cc594410281b401a8,0x6916641d492b0231009f401c8,0x335243956808c406281d402a1,0x1b4893aca2419810281d00454,0x4ad874354331481008a380458,0xad0d4898a290e030c1e80489,0x48967614c3229010345bc04c8,0x22dac3206551d210084480524,0x1a8ac3208d5892101c4600644,0x3352b414870314118842c0681,0x6858b5250731483100a4c06c0,0x6b1635250731481008a2c0918,0x4154d20ccc5a44101c3980928,0x6b16a4a0e629061008a501054,0x689233994822d810141b01150,0x51d68614cd20523100a381224,0x2ada84b066508e10101f01244,0x52d27321ac094831009c812a0,0x614ed4888332d010281ec1814,0x22c4c3206551d210343d01824,0x495aa2184b6206101c5181910,0x6b02b5250731483100a541920])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_16 : OK 13 L14 (d13_0_16.map (fun x => x.1)) := bat_ok (by decide) d13_0_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0x306083d4107383ff8000,[0x22198054ac8d,0x43011a12a4cb,0x22195a0224cb,0x411acc4034a9],[0x619632a08d51c2012439800a9,0x6b16a4a0e43144100ca580540,0x3a0c96354b08062214a5410a1,0x5a8cd6250708062214a4c1221,0x634cb5250720c410149b412a0]),
(0x307091e002fc05efc000,[0x831140b49981,0x6412c0532581,0x41498a30116d,0x41214c9581a3],[0x6352b51d03104043140f80491]),
(0xfde199e3c3c6180000,[0x22020c44946a,0x83080a638988],[0x62daa48c48384052186cc0113]),
(0x318083d0107e030c61f8,[0x2311da05a506,0x411a0066ace9],[0x619622b4ea224201a05180429,0x6a9843ac62498204145a00509,0x6ad89511073144100c7fc0518,0x4356c524833144101c89c0c60,0x6b08b525073144100ca6c1280]),
(0x10ffe00003f3f7ff8000,[],[0x6b16731544188204a0a5c0441,0x5a926291a3104083b03200443,0x5a92520da2081073305040447,0x6b168398a418820524a6004c1,0x62d45225031040733474404c3,0x6ad89398a41882042833805c1,0x6ad8941cc520c41028a6407c0,0x6b16941cc520c41028a681800]),
(0x266103b3e7860c039c00,[0x43481412a1a4,0x624040a225a5,0xa40302930d07,0x109100a450583],[]),
(0x20f121c660c3f9f80000,[0x2202866390ad,0x2201cc46946a],[0x4a18b214273344a00c4fc0115,0x1948d430c102c4a3a44600145,0x6b16a4a0e520c41018a4802b0,0x19586411ab1040a3a44600311,0x6b16a4a0e628c41010a4c0390,0x6b1074ad4311481018a48044c,0x6b1074ad43118a1010a4c0544,0x531096ace520c41018a3c08b0,0x5258b298483b4610105000914,0x6354941cc100c4522c5a80b40,0x531676a12311481018a3c0c0c,0x52167618a3104046a46c81281,0x4b0e86a96628c41010a541290,0x399ac4254520c4102c6601340,0x5a98d4a0e6288241809b41380,0x520c562ce100c446a46c81441,0x4b14b69d03118a1010a541444,0x3a98d3250100c4522c6341481,0x5a9074b1a2098a41809b41540,0x3a98d325031148102c65c1580]),
(0x27030007e3f3f7ff8000,[],[0x6b16a315241882041ca700241,0x524c541da41882062ca600841,0x5a8a4399a3104094303280843,0x63507518a4188204ac73808c1,0x5358b41cc520c41024a7409c0,0x5212d398a4188205b03381201,0x6a98b41cc520c41024a781600]),
(0x130f06241c013198331e,[0x222ad88518e0,0x4142cc503147],[0x41d2c3296d1102301417400a5,0x680485256161cc32900d40225,0x4a90c59cc10148d10c4280445,0x6b16a4a0e131483100a7c044c,0x48ceb63504514410181a80494,0x489676114d414c100c5bc04c4,0x585064818a3948d10c4280605,0x485676994c41483100a7c060c,0x6356a4a0e2214c100c5bc0614,0x3352b40987510230141740815,0x5044b6b10049cc32900d40845]),
(0x130f0c241c00729260f8,[0x4102d88198ea,0x4100d0c51ccb,0x4102cc33b148,0x22018e852d83],[0x41d2c3296d208030941e000a9,0x50d042a4ed6184102c1dc01a8,0x61564521263b461008a5401c8,0x225a628c4b41c2053017c0229,0x4886542d4469d81018a5002a8,0x4a90c59cc12140d10c42c0451,0x52d2d620e2298610101dc0454,0x6114559da3424c1008a4c0458,0x1216a614c3224e10345c004c8,0x22dac328e940ca10084480524,0x585064818a290ed10c42c0609,0x60d6611d48490a10345c00614,0x58d4d618a44a0e1008a4c0618,0x6092750dab315010101dc0688,0x3352b40187111430941e00815,0x2ada2204c93a06053017c0851,0x4996468d4c41c41014a500854,0x499a229d0b60c810281f00950,0x324472158b1a14103440009a0,0x635615250731483100a2c09c0,0x5196960c8569d01008a541214,0x51d686102d29923100a2c1224,0x2ada8490461b0e10281f01228,0x2b507508833312102c1dc1814,0x22c4c328e940ca10344001824,0x6b02b5250731483100a801920,0x325a72158b1a1410084481c80]),
(0x36000fcc01f78f039c00,[0x430952b6a004,0x411ada540089,0x62584a4401a9],[0x424a6228ec081631345a000a3,0x6a58a314e820c4102c6940438,0x424a6510ed080625b05a004a1,0x6352a3150720c4102c8240c18,0x6ad2a290e608183120a841203]),
(0x306093d4107183ff8000,[0x620a4ab69006,0x61119654808d,0x41191a65a405,0x620ada929804],[]),
(0x133318207c00c601bfc0,[0x22611a01a548,0x834096009d4c,0xc0a48868ce2,0x10021c4c1852b],[0x4a90c59cc42b4011881d80095,0x6b16a4a0e520c41018a7c0170,0x52d2d620e53040220c1dc0191,0x6114559da848403118a4c01d0,0x280cb6344449d411a05200215,0x6b16a0a50731483100a84060c,0x52cec209a930d010145ac0614,0x41d2c329642846d0081d80815,0x4a14d3ad853088100c1dc0854,0x51d856916848c41018a4c0950,0x635635250521cc1008a3009c0,0x5a5aa4302730c45200a841203,0x3894c6ac89304034145ac1211,0x41d6d6194520c410245d81c80]),
(0x3180c3d01076030c61f8,[0x6209da85a406,0x6112166480ed,0x62424e10196d],[]),
(0x3fc7f9feffff0000000,[],[0x52507698a41882062ca880101,0x4a0e6694831040b530a640103,0x41cc5690620816a4b03340107,0x5a92869cc520c41030514010f,0x4a0eb518a4188206b0a8c0301,0x41ccc594831040a4b4a740303,0x5250c59062080e62b47540307,0x5a928398a418820634a8c0701,0x62d07314831040a4b4a780703,0x6a928398a4188205b0a880f01,0x6b16a4a0e629062080a941f00]),
(0x24c300116474be002de0,[],[0x4a14b31487634610089ac0218,0x6b16a4a0e629062080a900221,0x4a14b63467314810089ac0380,0x5358b41cc520c410247900864,0x68d8b52507314810089ac1600]),
(0x2433001266353980701e,[0x72b1a1188c4,0xa03b1a118904,0xc29c22220c3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_17 : OK 13 L14 (d13_0_17.map (fun x => x.1)) := bat_ok (by decide) d13_0_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0x123f18281830c619b300,[0x15888830d85],[]),
(0x321085c610bc06122de0,[0x415a4e41a1a0,0x2222c093b468],[0x6b16a4a02731483100a980124,0x390056a5683298118841802c1,0x619632a848224e10344440458,0x4292d100273148362c0d41241]),
(0x307091d81231c5efc000,[0x832802262cca,0x41300644acad,0x645858510146,0x4158d26281a4],[0x6b16a4a0e629061008a9c0064,0x5b5884a8e62040311418c006c,0x5256d61d0530404188a9c0091,0x4258b69d4430c4101418c0093,0x6b16a4a0e628c41010aa00190,0x2146652d223840d4305b80191,0x4a16c398aa20c410345f8022c,0x328642ad2c4344101c5b80264,0x6b16a4a0e628404188aa40291,0x619632a0893a84103445c0464,0x1956c311074840a13445c0491,0x61d64324aa404031344240560,0x3a0c9629a42840312ca540590,0x5256d61d0530403110aa00860,0x328642a567135010305b80864,0x5218b698e4284031243080960,0x5b58a41cc520c410243080990,0x3118b6a8e848c4101421c09c0,0x5256d61d0430c41014aa80a60,0x320e95a98568403110a400a90,0x4b0c74354520c4102ca540c60,0x2196c3952850c410344240c90,0x6b16a4a0e628c41010ac00d00,0x524cc69d0428c4102c78c0d10,0x634ca4a0e52040312c78c0d20,0x3996d62144284031249c80d40,0x6b1673290520c410249c80d80,0x61d69414c4504031345f81013,0x5256d61d0531061008aa41064,0x21466525686040d11c5b81091,0x4ace64314d28c41010a401160,0x6b16a4a0e620403114aa81190,0x3240b414821854d3b04281205,0x62d0a498a32040d11c5bc1211,0x5250c594c41b44101c5bc1224,0x3ac853314d48c410206501260,0x298875a989684031206501290,0x634ab5250730c410109c012c0]),
(0x1c3ff800000001e7bfc0,[0xb5248138868],[0x52441020e66948362c8780711]),
(0x301c9c58138077ff8000,[0x2310165510cc,0x862816268469,0xc458525181a2,0x225918328146],[0x6b16a4a0e311820290aa80049,0x5b5884a8e3118810141cc004b,0x4258b6a8e4080623141cc0059,0x5256d620e311020314aa00249,0x4a8c7221a312c202b05b00449,0x5b58a41cc520c4102430409c0,0x6b16a49cc520c41020ad40d00,0x6b1673214520c410249cc0d40,0x6b16a4a0e101862214aa01049,0x4acc76948103062428a7c1209,0x634eb5250520c410189c412c0]),
(0x3601064c01363a66701e,[],[0x308e52314d5a0610248c40154,0x6b16a4a0e609483100aac02a0,0x6b16a4a0e628c41010ab00340,0x80e52304d58d065249480415,0x6b16a4a0e628c41010ab408a0,0x6b16a4a0e628c41010ab80950,0x6b16941cc520c410285480a50,0x5a5ac31507204031285480b10,0x32dac52507204031144b80d10,0x381491350c5848628c8e81015,0x5998d41d4920c410144d0101c,0x4a847315a41a18102c9001054]),
(0x145b301111688c0aba09,[],[0x6b16a4a0e629062080abc004a,0x60cc2004883a54b6941e80285,0x28c446a4c802c2a61c42c0291,0x2006509989520ed5881f40605,0x280446ad883a54130c43c0621,0x31487009aa4a06c5840d40681,0x334ab61d244280208c2241031,0x38406215aa4a04c58c1601121,0x4950619187129616805ac1221,0x28c446a4c802c2a61c4281281,0x221493b1666940110c5201821,0x491a31154142c0661c5941881,0x38806215aa4a06c5840d01901]),
(0x360118418430f8663fc0,[0x1603b0c909502],[0x4284448025618676ac3f40095,0x62d4839822694091904200115,0x6216a4b4a101cc3110974028c,0x4a96c29847434610109080294,0x634895a8e3120c10147040384,0x5b00713486504654a05280415,0x41c865886a484056346f00451,0x6b0864886a584053a070c0491,0x308e523163435210288c40494,0x5b0e86a4c10148312890c088c,0x5104361d21034a642c6840905,0x2a08b4a983134e10186ac0984,0x5a5ac41cc1014831285540b40,0x5b0a76a083104064a89dc0c81,0x4a96c41c83134c10149780c84,0x334ea6250100c4522ca200d40,0xadac5250520c473004bc0d80,0x4284448025618676ac4401015,0x6b10b51d23104052185c81043,0x62c4d31c83404092a84501051,0x634c95a9052040311c6e01070,0x48c462b58442d4101c6741214,0x5858d5250521cc31004dc1230]),
(0x31c0c1c194330980331e,[0x22424cb694e0],[0x4292d2b160218e31040d80055,0x62d0a488e1018ad1905bc0145,0x4acc76b14311481020a7c014c,0x5a8cd610a10250311ca4c0544,0x6b16a4a02731483100ad01280]),
(0x144f301111388889bf00,[0x226140920d68,0x41600a940d64],[0x6b16a4a0e629023100ac400b0,0x591a311547424206184f8020d,0x6b16848547310a310018c0544,0x5250d290c71002362c0d00605,0x6b1674a1462888100c2100644,0x1a8a8588c44b4e10303d80944,0x6b16620cea4a0410141ac1144,0x495a41ac4a399810205e4180c,0x3998342c45229a102416c1904]),
(0x106f30109148330ddc20,[0x11106c520ab],[0x2982320189129076ac4200055,0x1a8ac309045a4e103444800b0,0x599812a869400e26904f800c5,0x224e2331036a8a102c44800f0,0x1a447235062ad810284600154,0x6b16a0a50731483100ac80283,0x6b16a4a0e629062080acc02c1,0x32d8d21d02484a30284e80445,0x4a90020d85118276ac4200451,0x1358720d462a12102c55c0514,0x531ab48cc541c810085d40518,0x32d8d21c684944102845c0528,0x32d8d21d03488a10283940544,0x32d8d21d032a4410284600550,0x68d64308ea2a5010302100560,0x3ad48219892b4610089540628,0x480ea2846b419826904f80641,0x5052c6ad073148310078c0660,0x41d2d62ca3508c101007808b0,0x29c834acca431a10085d40914,0x32d8221c684954103440c0918,0x10ccb62889415a101c1ec0928,0x3948b6b10a3052310078c10c4,0x31482521a74ac610301ac1128,0x52502310ed28d610302101144,0x224e2331035a8a10344481210,0x629a419905124e102c0781218,0x6356a488a64106101c5f41228,0x1a8ac309046a4e102c4481250,0x4b466221872ad410089541884,0x310624a8ac4356101c5f418a0,0x41447234664ad8102845c1904,0x495aa62c8240cc101c1ec1908,0x3ac68509a6494810301ac1920]),
(0x307091d81130c5efc000,[0x4159809195a4,0x223246b010ad,0x415a466291a0],[0x6ac47028c8484ac1901e40065,0x6b16a4a0e628c41010ad80190,0x4254c3946d590410181f00464,0x2190c3952d58c410282080560,0x634ca49d042840312c6200960,0x6356941cca284031106b00d20,0x3ac853314d40c410246501160,0x3a96c6a4c8284021905ac1221,0x3a96c6a4c81948100865c1260])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_18 : OK 13 L14 (d13_0_18.map (fun x => x.1)) := bat_ok (by decide) d13_0_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_19 : List (ℕ × List ℕ × List ℕ) := [
(0x114f061015083c06701e,[0xa05a44718584,0xb2a447204c3],[0xad882b4c938c801280800415,0x331ab228a848c4101c0700550]),
(0x144f301110788c89af00,[0x41601251a164,0x226146801169,0x220316921468],[0x28c446a4c802ce153042c004d,0x6b16a4a0e629023100adc0290,0x28c865a54c4344101c4f4044c,0x1a4462a9045b58101c44c0924,0x625a6221471aca10086c8104c,0x225a612d035158101c3d0180c,0x2a48c19d46409a102c1981824,0x225a612d035158101c3d81904]),
(0xfe61c610c3379e0000,[0x410288638ca8,0x400aca439868],[0x39549221a660c4102c9d00150]),
(0x144f300191388889bf00,[0x41600a819169,0x226212520d60,0x220148c58d09],[0x6b16a4850731483100ae00144,0x1b0cb11547424202344f80289,0x6b168314ea490231001c404b0,0x5250d104e62808362c0c80681,0x6b167290ca4890100c1ac0688,0x6b167290ca4890100c22806a0,0x3212a6b04429d6100c55c08b0,0x409235b0c42b4e102839810b0,0x410a71b5893296100878c1288,0x495041ac4a399810345e41888,0x224e8514665b0410343d81890,0x414435b0c44b4e102844418a0]),
(0x30c0e0417c030163ade0,[],[0x6b16a4a0e629023100ae40058,0x6b16a4a0e629062080ae80061,0x5256d618a839062080ae80091,0x20cec5994d40925004acc00a5,0x5b107534c52086102468002a4,0x6b16a4a0e6284831006e804a4,0x50220ccd3ad892a84400505,0x1a482395a832d8102867c0584,0x20d0d11cac3292102c9080a24,0x111000b4e332d892a84400c05,0x11c834a0c56ad8102867c0c24,0x6354941cc520c4102c7580d04,0x3a90b6148d3086102468010a4,0x689041b0c72a92102c9081184,0x5250d58c85608c101c8c41224,0x6ad0a49583208c101c8c41284]),
(0x1473301071c83c0e3cc0,[0x220346c3910a,0x646212508162,0x224314d180e4,0x83021250ad82,0x64624050a162,0x41034683918a,0x414280d230e3,0x830142c58909],[0x59d0a20d26289810346740047,0x4ad4d610e82840610caa40141,0x20865521690b4e03305940145,0x6b16a4a0e628c41010af40290,0x28c8b11cc9535010305e40294,0x490ad31d0a6040312ca3802b0,0x28d2451d0658402634674040d,0x3a12a2886b2018d0985b40445,0x62daa491073040510ca9c0541,0x4a9051898431da102c4140544,0x59d2640d8a68405208a400560,0x290ec6ad484984100caa40604,0xa16a28869200cd3b05940605,0x48ce43316a6a0410142280614,0x491053b16a684031181a00630,0x309832a904484076ac4140641,0x3110952da76144100ca9c0644,0x68d8831d2a59481008a400660,0x488cb428a41b4e10303d00684,0x490a862daa3040311ca380690,0x531a6390a94040312c5d408b0,0x1a8a8588c44840d3b03d00941,0x6b16a4a0e628c41010b101030,0x690a931d0a6040312ca2c10b0,0x290e94316a684031181cc1130,0x6b16620cea484081142281141,0x6b1672910a48c410181a01160,0x6b168490ea28c410181cc1230,0x6ad8a3950920c410189541290,0x61d06490aa68c4102ca2c1830,0x6188b4a907284031344081890,0x410a7331a950c4102c5d418a0,0x2a0e95316668403110af41900,0x51cc258c892840d4305e41901,0x2150752d89684031189541910,0x61d06690aa48c4102ca381920,0x32dac410aa48c4101ca381940]),
(0x303098487304cf800cde,[],[0x50221543334e95b04400055,0x6b16a4a02731483100aec0580,0x6b16a4a0e520c41018af00c80,0x2a56269983384082286901051,0x4198a4b56520c4101c90c1070,0x411a72b161019431249441244,0x611453a1266840312c9781250]),
(0x1533181070f80619b300,[0x24b0c1195a4,0x6449c4c0050b],[]),
(0x11b3c0026636cb80401e,[0x220312d320a7],[0x525063b46c594402040c80115,0x41d2c1954b690410181ec0154,0x488c42ada760d010283d00314,0x6b16a4a0e609483100af804a0,0x6b16a4a0e628c41010afc0540,0x288c44ada760d010284001214,0x419493b16568c4101059c1310,0x29c4c3290b4b4610105fc1814,0x311492b16868c4101c5881a10]),
(0x123f182804f33e003300,[0x64120ec58121],[]),
(0x144f300191788889be00,[0x412a06c5a480,0x226140849163,0x22031651a504],[0x3840a190cd62ca24a01e40289,0x6b167290ca4886102022804b0,0x6b16a290c7080624a01e40681,0x6b1674a146188a10102d40688,0x6b1674a1462906100830806a0,0x188a85b0c44b54101c39408b0,0x188a85b0c44b54101c1b410b0,0x314871a14d62d210083081288,0x52447190cd62ca10202281888,0x225a8530c31156101c3941890,0x225a8530c31156101c1b418a0]),
(0x1633180878330818331e,[],[0x41d2c52da4284660084680095,0x4a9043b4456186102c45c0494,0x6b16a4a06731481008a8404b0,0x510a7619ab48c410206100590,0x41d2c52da53088100c1ec0894,0x6b16a4850731483100b001240]),
(0x23c00799ef3f30003300,[0x107100a618584,0x414006431da5,0x64034e252029],[0x6b14740c4b2a481018a440114,0x6ad47304092890c1902280115,0x5a0ea4998311481034698014c,0x4a08561da61840a12c3e80151,0x524a6621a71904102c5ec0154,0x52da520c47331010244dc08c4,0x634ea404064948312c9f00914,0x524a6621a720c4102c4240950,0x5316d40c4521cc1024a3c09c0,0x6b1484948b3040311ca400d10,0x621252040b50c4733469c1013,0x6b14838c4b31121014a441114,0x5b1a731489404031288041403,0x6b147325031040522c8001430]),
(0x144f02111138cc0bbe00,[0x2228d880248b,0x2228c084b08b,0x41021251ad84],[0x6858b5250731483100b040604,0x2086509989520076ac4680849,0x10cc42b52c428e102c1ec08b0,0x1b166289044b54101c3e80930,0x1358a2ad2440ce00985680941,0x131662b4891a0e10285180948,0x2358a3ad26414610085a00960,0x534ec488c5191610201dc1830,0x32c6c390a9428410345ec1848,0x4902829d4d5b0c31009541888,0x224e8514665b0410343b41890,0x534ec488c5191610204f418a0]),
(0x1533180064f33e603300,[0x643b16910101,0x8361d0908162],[0x40924595433040d3b03980151,0x288c41a1495b4e10304000454,0x690aa331694040311ca2c0550,0x531a941cc31040522c57c0b40])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_19 : OK 13 L14 (d13_0_19.map (fun x => x.1)) := bat_ok (by decide) d13_0_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_20 : List (ℕ × List ℕ × List ℕ) := [
(0x14c360007330c79e001e,[0x224b10031da5,0xa66246011161],[0x28c446a0c1525603b01d80055,0x4a904115876986102c3980454,0x2b14d5a50311cc10108500530,0x310e55256d40c410306100550,0x4314b69cc311481024a8405c0,0x290ea32561035031301cc0644,0x6958a59cc940c4101080006c0,0x531a940c410148732c5800b00,0x4092451861015876ac3981045,0x62daa28c4101cc9410800120c,0x398aa23503125610301cc1244,0x52cad61cc1025031108501803,0x3a8c520c410256d4306101805,0x5350b6148101cc3124a84180c]),
(0x32808c40f38c00f381f8,[],[0x5250d5b0a7190201188c400a9,0x3088a4a0e51b0206ac9640129,0x411a7299490806262c9440521,0x4a90d21d8b1882031498008a1,0x29d4c219ab080624249780c21,0x2358b525073144100c7d40ca0,0x6b16a4a0e43144100cb081240]),
(0x3cf81998f0f0000331e,[0xe803046184a4,0x2202ce6520a9],[0x635410148311d0b324a2000c5,0x52d8521cc3135010244bc00c7,0x6b16a48c48398a1010b0c0114,0x4954410407199886ac5e40115,0x629a742cc310405224a200143,0x4b0ca594e100c8d1206fc0145,0x5a0ea49983114810346d0014c,0x4a8a6621a71904102c5e40154,0x5316d40403114873244bc01c3,0x59d0520403129266346d00305,0x5b54520c47325010305900c30,0x6b16950c48214c101cb0c1114,0x52da73040940c452308501430,0x535631148941cc10308501830,0x6b16941cc520c41028b181c00,0x62903104096948732ca341c10]),
(0x1533380060f33e603300,[0x830316909d02],[0x224e652da81840c1143d80151,0x29c4c68c86521610245fc0454,0x42ce6531a520c4102460c0740,0x531a941cc31040522c57c0b40,0x6b16a4a02731483100b141880]),
(0x3200b040fe0183039df8,[],[0x5b549620c520c4101c7680700,0x2256a634c541c4100c8640c80,0x51c83489062b4205b06841029,0x428c72912c080626ac9dc1121,0x4916a6b0c541c4100c8581160,0x394cc590206a4624288e01209,0x52d8d4988341c410149381218]),
(0x14c3e0006330c79e001e,[],[0x208051a56d3a0c15304200055,0x4a904115876986102c3b40454,0x4ad4d6040311cc5220a180530,0x5992a69d0c20c41014ac80550,0x5a98d49068398a208089c060c,0x2150931d810354312c9540644,0x531a940c410148732c5800b00,0x6ad496148730c410205800cc0,0x224e668d0102ca26283d81045,0x5350b4948101cc3130a84120c,0x398aa235031256103018c1244,0x6a56a620e2098a418082412c0,0x5342b60c45225073008501803,0x498ea58c41030a46a05881805,0x6ad4c2a50101cc3110804180c]),
(0x30a0e040f88300e79fc0,[],[0x3a5021b4a6228205b068c00a9,0x2ac62625a431c204288d80189,0x1a48a395a6408205b068c0261,0x535064ad8520c4101c7a40270,0x4b483531654184101c7a404a8,0x5952238c8d330204288d80509,0x49da2520c520c205b068c0541,0x595246a0cc3a84100c9900588,0x6a583310ab4284101c7a405c0,0x13065590c969c204288d80829,0x29c8c119a34ac204288d80a11,0x5b1a711889194204288d80a21,0x2b4ca21d884ac4100c9900a30,0x11d2b2b4c3230204288d80c09,0x129a93948830c205b068c0c11,0x2352b2b0e83284100c9900c28,0x1998d4ad042a84101c7a40c30,0x51c8349905688205b068c1091,0x3250a6948b60c4101c7a410d0,0x6088538d266ac204288d81141,0x389ab62466214204288d81181,0x6918b525073144100c99011c0,0x394cc5906d488204288d81211,0x62cc72b524188204288d81241,0x694ea5990c4904100c9901250]),
(0x141f2c1010798c03fc00,[0x85580613890a],[0x6b08b525073144100cb1c1880]),
(0x143f2c1010790c03fc00,[0x805942350907,0x1640144152467],[]),
(0x14c2618183fcf6180000,[0x2411cc04146d],[]),
(0x1132580068f738003300,[0x209d06234ac],[0x6b16a4850731483100b200a40,0x635695202521cc3100b201180]),
(0x153278006cfb30003300,[0x4141ca623403],[]),
(0x8cce1a79cc00618001e,[],[0x6b16a0a50731483100b240e00,0x6b16a49cc520c41020b281300,0x6b16a49cc520c41020b2c1c00]),
(0x4cce1a79cc00618001e,[],[0x629ab498a41882838052c0603,0x6354b48828398a418052c0a30,0x6354b4948730c41020b280d00,0x6b16a49cc520c41020b281300,0x6b16a4a0e2098a418052c14c0,0x6ad8a498a41a0e208052c180c,0x6b16a0a50731483100b301e00]),
(0x12637000e1fe700c6000,[0x43004a432187,0x23414e261804],[]),
(0x10cf618183ccf6180000,[0x602150161c46,0x2021ca241963],[]),
(0x10ff502001fd80f38000,[0xab2002239868,0x61219820152b],[]),
(0x8fe5c40f00d80f38000,[0x8a01423408c7,0x850182258d48],[]),
(0x30c0e0419c030185b2c6,[0x11358a41889],[0x4a9661a044634a101c7400068,0x30d6951188134a101c7400098]),
(0x1fef003ff8070e00000,[0xe42984348028,0xe600d2512081],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_20 : OK 13 L14 (d13_0_20.map (fun x => x.1)) := bat_ok (by decide) d13_0_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_21 : List (ℕ × List ℕ × List ℕ) := [
(0x8fe63c7100c771c0000,[0x235190221c05,0x865058518122],[]),
(0x3180c1c31846030c50e6,[0x1408e64ad4d],[0x1b0cb4b544120a101c74000b0]),
(0x303098507300f79f8000,[0x2200d0a23585],[]),
(0x300c8e5610c231ff8000,[0xa0334434048a],[]),
(0x20cd60587300f1863300,[0x201310621ca3],[0x6354941cc31148102c5dc0b00]),
(0x230e1841fc0331863300,[0x410290621cac],[0x6350950c473148102c5dc0e00]),
(0x223f002a0e08f207fc00,[0x81195620214c,0x432040b2a14c],[]),
(0x223e20260f0cf0003fc0,[0x2412d8340147,0x830ad8202907],[]),
(0x20ff00380f03f1e78000,[0x64088c55300b,0x6413161328a0],[]),
(0x227f002a0e08f007fc00,[0x441b14102ca8,0x440a14360165],[]),
(0x213f002e0b08f8003fc0,[0x430a14461d60,0x81129033b160],[]),
(0x4fd783e10f001e78000,[0x44199812ad20,0x64099822ac09],[]),
(0xb0ce1a670c00618331e,[],[0x69ccb6040410d092a853c0115,0x2b4cb624433a0810286840154,0x6b16a48c41020e6290b340805,0x6b16a0a50731483100b380e00,0x525ac58403120e6290ac81105,0x52d896840311cc5220784110c,0x334eb60404424a31286781114,0x53528614873040312c9741130,0x6b16a4948310408398b3c1401]),
(0x303039e80333cf80001e,[0x22680a649d68],[0x2146662901024e25b41dc0145,0x191095954d388c10305180154,0x228ad3b16102123118a540344,0x6b16a4a02731483100b400c80,0x4b56a61d01018a3110a801244,0x515875a50468c410186101250,0x5306b6a12101487308a3c1340]),
(0x30c0e1e00c30c1863fc0,[],[0x5110918405618476ac5180415,0x1910951da61158102c5180454,0x5a9ac4948311cc10208000c0c,0x2a18d58c444a8e10185b00c14,0x4a9ac5840730c452208000c30,0x6b02b5250731483100b481300]),
(0x71ce387e3f3871c0000,[],[0x3150720d8a4ac4103486c004f,0x41daa104041b0c54ac9940209,0x41dab104041b1262a8938020b,0x41daa1040c20cc54ac9380219,0x41dac315641a841024b440248,0x3994d08123120a45b09740249,0x315ac20d2a41c4102c89c0258,0x41d8d598a41a441028b4402c8,0x6a90720d82080c54ac9940841,0x6ad0720d82081262a89380843,0x6b10720d462ac41024b440848,0x534e618901024a45b09740849,0x6350720d2b31441028b440858,0x6a90761062080c54ac93808c1,0x6b0c5520e41a44102c89c08c8,0x6b16a29062080e64a0b500a01,0x62d4929062081a7320b4c0a03,0x425aa104041b0c53ac98c0a09,0x6a90920d82080c53ac98c0a41,0x4a90720da62ac410306940a48,0x6a9283998520c4102c9880e40,0x4a1aa290673304102c9881a08,0x6b16a4a0e629062080b541e00]),
(0x1fdf87e00f0f1e00000,[0x43090e65940c],[]),
(0x1e02a007078078e01df8,[],[0x69d8b5250520c41018b4c0540,0x6a16c4a8e520c41018b4c0a80,0x3a14d4b162080a419888c1300,0x3adaa62502080a419888c1480]),
(0x1fdc7f1e7070e000000,[0x641052a28107],[]),
(0x1433301218211125f086,[],[0x6b16a2a0c71248008c1c000d4,0x61541321a202ce448c1c001a2,0x61143425a62ace2080a5001c4,0x51d8941882580ad08c1c001e0,0x2b146080eb409a920c1c00219,0x3a9884aca03088168c1c0021c,0x30c895a902694e1600a500254,0x4a9056840c598e220c1c0040b,0x5250d2ace60b00410c1c00423,0xb0c72256a020a268c1c0050a,0xa92468cac5a0e6100a50050c,0x1ad2c428cd09047280a500522,0xad0c3284d4948700c1c00544,0x480ca4304409da558c1c00560,0x58d2860444534c5380a500609,0x24c8505a76104b28c1c0060c,0x604c4380a84a96d10c1c00621,0x58506624855344038c1c00644,0x2850950da7608cb200a500660,0x2a54b330232204d380a50080b,0x6992c59c01410aa10c1c00819,0x1246a29161434ec300a50081c,0x298296a1802284758c1c00894,0x59980128293a1a428c1c0090a,0x214b131212988d38c1c0090c,0x220616a585128c7580a500982,0x3a1212194b6b04500c1c00984,0x6a885119891ac28380a501023,0x3352b620a43840250c1c010a2,0x2280c39905105ab48c1c010d0,0x6b16a2250730445180a5010e0,0x4106d088ca4958b380a501211,0x32d8201da85242520c1c01221,0x124e60310d22ca150c1c01250,0x104a85a8c4680e960c1c01260,0x121693b42a6140620c1c01803,0x2202a01569334ec10c1c01811,0x41020518ed2a56260c1c01882,0x4342b6248238ca6500a501890]),
(0x3800c00f03f787e38000,[0xc513584004e3,0x2260ca4019ab],[]),
(0x3800c00c61f535e64000,[0x41214cd600e3,0x41194cd010ec],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_21 : OK 13 L14 (d13_0_21.map (fun x => x.1)) := bat_ok (by decide) d13_0_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_22 : List (ℕ × List ℕ × List ℕ) := [
(0xc604f8fe8767c000000,[0x62204e6401a5],[]),
(0x18c261a188f3361e0000,[0x2220c169563,0x4095a312186],[]),
(0x8ce61e008c3f61e0000,[0x835a0a269820,0x41020a359887],[]),
(0x63ca7b6170008003fc0,[0x2311d045a920,0x640a8e202568],[]),
(0x63cc78fe7f70e000000,[0x4409d232a006,0x62090e649408],[0x3994c18820594894348000213,0x534c55a441020e41b07fc0883,0x52d8d41c41018a41a4b580a03]),
(0x59c73a3e9f8000c6000,[0x4309ca849006,0x430988939408],[]),
(0x33ce607f3c036180000,[0x2201ca44186a,0x221a0c43940a],[0x6b16a48c4520407320b300a03]),
(0x67ccf8fe7f60c000000,[0xa3124e409808,0x640950232407,0x8208ce541809],[]),
(0x61c8fbc178003039c00,[0x804942238d66,0x611012542c8a,0x221a40452ca8],[0x6ad8a491073144100c52c1418]),
(0x47c4faf0f8800039c00,[0x61121205a8a4,0x221900852ca9],[0x6b16a491073144100cb580b00,0x6354b225073144100cb581480]),
(0x5b06e2a6e380000401e,[0x82848768cc2,0x5490271890a,0xc04888760d01,0x1203982219584],[]),
(0x59cf023f98000ec6000,[0x22018833952a,0x62010c161d25],[]),
(0x3800c00e02f6378600c0,[0x83131a6584a0,0x41231a6580e3],[]),
(0xc607c0fee0670e00000,[0x43384a468146],[]),
(0x145f3010097e010bbe00,[0x620a5855a004,0x62094894016c,0x231148902d88],[]),
(0x143f180808fb08183fc0,[0x241b16238109,0x430918959c08,0x646092101d68],[]),
(0x143f600603ff01e78000,[0x641192102d85,0x64124ac0182b],[]),
(0x227f002c0e09f00ffc00,[0x6522d820810a,0x4508d6462808],[]),
(0x3fff003e1f1f0000000,[0xc801c654902b],[]),
(0xc7df07c000003effc00,[0xa30888c4ac0a,0x43229614b0a0],[]),
(0x258049abee3801807000,[0xa121da200d09],[]),
(0x53f01a78cc806780000,[0x89118e328580],[]),
(0x3e1b04ce981f0e00000,[0x2220ce62814c],[]),
(0x31d83c7ec0b801c0000,[0xc44144160d40,0x2200ca439909,0x8508146189a8],[]),
(0x3800c009e3f4f7f80000,[0x82198e103585],[]),
(0x3800c00ae2f4f6f00200,[0x43090ad618e0,0x620b58401cc5],[]),
(0xf807f9fe1f1f0000000,[0x82094e81980d],[]),
(0x23808c3f07f070e00000,[0xc429c2240069],[]),
(0x2ccb8478430f9800000,[0x83030a269c2a,0x4131d0019564,0xa61110038543],[0x6b16a4a02731483100b5c0a80]),
(0x30d8187e4cb01980000,[0x530d426a024,0x8311ca049981,0x22a86141126],[]),
(0x147f301009fe000ffc00,[0x4408d854a00b,0x44185654240c],[]),
(0x20ff00381c03f7ff8000,[0x65090cb1280c,0x652298658041],[]),
(0x18ffe0000003f7ff8000,[0xa222d8350026,0x835044502d86],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_22 : OK 13 L14 (d13_0_22.map (fun x => x.1)) := bat_ok (by decide) d13_0_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_23 : List (ℕ × List ℕ × List ℕ) := [
(0x3800c00be3f5f7f00000,[0x6429cc113580,0x45218e11b1a0],[]),
(0xf007f9fe3f3f0000000,[0x8519c0643441,0x64308a101da8],[]),
(0x11ffc00007f7ffe00000,[0xc70946412c0c],[]),
(0x3800c00fe7f7ffe00000,[0x87188a103586],[]),
(0x7fcffbffff000000000,[0xe62a04320520],[]),
(0x230c1e1ffcc330000000,[0x453008809c6a,0x10020ca638449],[]),
(0x241c7c38eff380000000,[0x103388a609009],[]),
(0x111f80070877ff000000,[0xa419c0660542,0x622040c29907],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_23 : OK 13 L14 (d13_0_23.map (fun x => x.1)) := bat_ok (by decide) d13_0_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c13_0 : OK 13 L14 (d13_0_0.map (fun x => x.1) ++ (d13_0_1.map (fun x => x.1) ++ (d13_0_2.map (fun x => x.1) ++ (d13_0_3.map (fun x => x.1) ++ (d13_0_4.map (fun x => x.1) ++ (d13_0_5.map (fun x => x.1) ++ (d13_0_6.map (fun x => x.1) ++ (d13_0_7.map (fun x => x.1) ++ (d13_0_8.map (fun x => x.1) ++ (d13_0_9.map (fun x => x.1) ++ (d13_0_10.map (fun x => x.1) ++ (d13_0_11.map (fun x => x.1) ++ (d13_0_12.map (fun x => x.1) ++ (d13_0_13.map (fun x => x.1) ++ (d13_0_14.map (fun x => x.1) ++ (d13_0_15.map (fun x => x.1) ++ (d13_0_16.map (fun x => x.1) ++ (d13_0_17.map (fun x => x.1) ++ (d13_0_18.map (fun x => x.1) ++ (d13_0_19.map (fun x => x.1) ++ (d13_0_20.map (fun x => x.1) ++ (d13_0_21.map (fun x => x.1) ++ (d13_0_22.map (fun x => x.1) ++ (d13_0_23.map (fun x => x.1))))))))))))))))))))))))) :=
  (ok_append b13_0_0 (ok_append b13_0_1 (ok_append b13_0_2 (ok_append b13_0_3 (ok_append b13_0_4 (ok_append b13_0_5 (ok_append b13_0_6 (ok_append b13_0_7 (ok_append b13_0_8 (ok_append b13_0_9 (ok_append b13_0_10 (ok_append b13_0_11 (ok_append b13_0_12 (ok_append b13_0_13 (ok_append b13_0_14 (ok_append b13_0_15 (ok_append b13_0_16 (ok_append b13_0_17 (ok_append b13_0_18 (ok_append b13_0_19 (ok_append b13_0_20 (ok_append b13_0_21 (ok_append b13_0_22 b13_0_23)))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1fc1fc3f8fe7f7ffe00000,[],[0x731483105cd62d49400010007f,0xb52507338a4188206b00280081,0x520c410394941ccc5b40300083,0x520c41039283998b5340400087,0x520c410358b52507338040008f,0x520c410358b52507338030009f,0x520c41031cb5250733402800bf,0xa4a0e662ca4188207340300181,0x4188206b128398ab53801c0183,0x4188206b1073156a4b805c0187,0x4188206b16a4a0e62b8068018f,0x941cc56b16a20c4103806c019f,0x941ccc5a8a4188207340400381,0x8398ab524831040d63805c0383,0x73148d62c62081494380700387,0x73148d62d4940c41038074038f,0xc5a928398a4188206b80400781,0xb52507314831040d6380680783,0xa4a062080e6291ac5b80740787,0xc5a928398a4188206b80300f81,0xb5106208128398ad63806c0f83,0xe5a928398a4188206340281f81,0xe6b16a4a0e6290620800103f80]),
(0x20fff000007e3f3f7ff8000,[0x6260485419a7],[0xe6b10731564188205240040841,0xe6b0e629163104094280140843,0xe6b0620816941cc52280200847,0xe6b0e62916940c4102802c084f,0xe6b0e62a504188205a803808c1,0xe6b0c522923104083ac04408c3,0xe6b128398a4188205a808c09c1,0xe6b14931483104083ac09009c3,0xe63548398a4188204ac0880bc1,0xe6354941cc520c4102c09c0fc0,0xe6b14941cc520c4102c0a83000]),
(0x407f001f07c01f1f3effc00,[0x430b5843aca6],[0xe6b1673148a188204a00080421,0xb7358941cc520c4102801c101f,0xb525073148e188206b00141021,0xe6a9231040c314883ac03c1023,0xc5a0e31040e524c52340481027,0xe6a5073148c58c41028050102f,0xe6a926291071882062c0581061,0xe6ad4520d28104073300601063,0xe6a928398a4188205b006410e1,0xe6ad49414831040733007c10e3,0xa5a50e398a41882063402c11e1,0xe6b16941cc520c4102808413e0,0xe6b168398aa20c410240882420,0xe6ad4941cc520c4103006c2c00]),
(0x47838000f83e1f1f3effc00,[],[0xe6a0ec3148b188205240000221,0xe6a50c2906b1040732800c0223,0xe6a50c398a4188205a80180261,0xe6b1073148b188205240240621,0xb518a44a0ed188207300201021,0xe6a0e62906c1040a4ac0341023,0xd7148341ccb524410300341027,0xe698a4525071882062c0481061,0xe694835a9281040733004c1063,0xe6a507618a4188205a805410e1,0xd72d4941cc520c4103005c11e0,0xa5a50d18820398a473002c2201,0xe6a92c18820314883ac0642203,0xa62d2818820398a47340502601,0xe6ad4941cc520c410300682e00]),
(0x530200d18261c003294121e,[0x801b5c95b0ca,0x32254d62cae,0x96986521dc8,0xd49c8829963],[0xe6b16a4a0e6290610080780944,0xe6b16a49d0530c810080780988,0xe6b161525073148310008009c0,0xe6b0e522166524610080780c0c,0xe6b1062ad21391431000800c44,0xe6b1062a5670a8831000800c88,0xe6b16a4a0e6290620800a0110c,0xb4a8c81b8ac391a10080781130,0xa4ad061b0ee291a100807811c0,0xb4a9cc698a8390610080781214,0xb4a9cc694c740c810080781228,0xb505cc69cc9414831000801230,0xa4ad8e6a0e6290610080781444,0xa4ad8e69d0530c810080781488,0x152d8e6a5073148310008014c0,0xc6b94b498a8390610080782114,0xc6b94b494c740c810080782128,0xc6b82b51cc9414831000802130,0xc6b8a7219485a461008078220c,0xc6b8c8284eb491431000802214,0xc6b8c829c295a8831000802228]),
(0x4f030001f87e3f3f7ff8000,[],[0xe6b16731544188204a00940441,0xb52507315c4188206b00381041,0xc5a0e6291c31040a4b40581043,0xc5a922081c520d073340341047,0xe6a928398a41882062c0b010c1,0xe6ad4941cc3104052300bc10c3,0xe6a50c398a4188205a80c811c1,0xb7358941cc520c410280d813c0,0xb4a9c8398a4188206340882401,0xe5b58941cc520c410280e82c00]),
(0x780007c0fbc1e01f3effc00,[],[0xe41dac3148b188205240980221,0xa3996c1040e2906943400c0223,0xe4a1ac398a4188205a80a40261,0xe6b1073148b188205240ac0821,0xe6b1282906b104073280b40823,0xe6b128398a4188205a80c40861,0xe6b16a314891882041c0cc0a21,0xd72928398a4188205b00500e01,0xd4a1ca398ac20c4102c0c81a20,0xa7358b41cc520c410240e01e00,0xb525073148e188206b00442021,0xc4a0e62906e1040b5340602023,0xc399281040e5a8a41b404c2027,0xc398a44a16a188207340bc2061,0xe62d4941cc5104041b40f42063,0xe52507698a41882062c0f820e1,0xe6b16a41cc520c4102410421e0]),
(0x7c0003c079e0f0f01e7bfc0,[0x12b500246886c],[0xe4a0e669483608205a80b80111,0xe5250768820618a41ac0c00113,0xe4a0e66948362c410280d00117,0xe52507698a41882062c0d40131,0xe5a92869cc520c410300dc0133,0xe4a0e66b0a4188205a80e40171,0xe4a1a731483508205b00d00311,0xe525a838820590662b00c00313,0xe525a8398a41882062c0ec0331,0xe6b10731483588205240f00811,0xe6b0a4188205a5073280fc0813,0xe6b107314835a8410241000817,0xe6b0a41a507308205a81100831,0xe6b04102928398a41ac1140833,0xe6350732ca4188204a80f00871,0xe6b0e659483508204a011c0911,0xe6b10758820518a41a41240913,0xe6b107598a41882052412c0931,0xe6b16731483508204a01340b11,0xd7292838c41018a462c0540f01,0xe52507598a468c410300f81910,0xc398a46ad4940c410380bc1930,0xe525a8398a460c4102c1481b10,0xc7354941cc520c4102c14c1f00,0xe525ac58c4101cc5220070200f,0xe52507314836b04102c1cc2017]),
(0x603dc03801e0f0f01e7bfc0,[0x830ada253009,0x640896a6240d],[0xe5250768820618a41ac1080113,0xe62d4941cc520c4103414c180f,0xe5a8a4188206a5073302101813,0xe6b14941cc520c4102c0742700]),
(0x283f3c08021ff0001e7bfc0,[0xc54b0e813961],[0xe6b16a494834082039810c0111,0xb525cd614834082039810c0811,0xc7352a40c4101cc522c008090f,0xe6b107314835882052410c0911,0xe6b16a48820418a419c1180913,0xe6b16a4948341c410181200917,0xd7314b498a41882041c1180931,0xd7314b49c41014834181200971,0xe6354941cc520c4102c00809f0,0xe6b16a49cc520c4102015c0e00,0xe6b16a49cc520c410201641600,0xd7314b48c4101cc52201642600,0xb525cd61cc520c4102015c3100,0xb525cd61cc520c410201643200,0xa5a5ae60c4101cc52201643400]),
(0x27c303d004e1800f1e7bfc0,[],[0xe6b10720cc5508205a41180211,0xe6b16a314834882041c1280811,0xe6b16a398a448c410201300813,0xe6b16a315241882041c1380831,0xe6b16a4a0833882031413c0891,0x849d6a31483688207301280a11,0xe6b16a398a448c410201400a13,0xe6b16a315241882041c1440a31,0xa5a5ae41cc520c410300980a70,0xe6b16a4a0a4188203981500c81,0xe6b168524c520c4101c1540d80,0xe6b16a4a0c520c4101c1582480,0xe6b16a4a0c520c4101c1603080,0xe6a18b524c520c4101c1683200,0xe6b16a41cc520c4102416c3400])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_0 : OK 14 L15 (d14_0_0.map (fun x => x.1)) := bat_ok (by decide) d14_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x27c303d00700700f1e7bfc0,[],[0xe6b1063a841014835a41200281,0xe6b16a4a0a4188203981700881,0xe6b16a4a041018a419c1740883,0xe6b16a4a083388203141780891,0xe6b16a398a4188204a017c0981,0x74196a4b4a4188207301700a81,0xe6b16a41cc520c410241840b80,0xe6b16a314834882041c18c0c11,0xe6b16a398a448c410201900c13,0xe6b16a315241882041c1940c31,0xe6b168524c520c4101c1980c70,0xe6b16a398a448c4102019c2410,0xe6b16a398a448c410201a03010,0xe6a18b524c520c4101c1a83200,0xe6a54b41cc520c4103016c3400]),
(0x78007001f87e3f3f7ff8000,[],[0xe6a0ec31564188205241800241,0xb51ccd29183104094380c40243,0xe6a0ec598a41882052418802c1,0xe6b10731564188204a81880641,0xb5250e398a4188206b008c1201,0xb620ee314831040a4b40641203,0xb53128398a4188207340c81601,0xd72d4941cc520c410301a41e00,0xa59cc54a1c4188206b008c2041,0xc598a441dc31040a4b40642043,0xa59cc562504188207340c820c1,0xe6a0e65a92520c410301a421c0]),
(0x283f3c080600f00f1e7bfc0,[],[0xe6b16a498a440c4101c1ac0310,0x95a8ee418a468c410301580a10,0xe6b10a59cc520c410241640b00,0xb531ae48c4101cc52200500c0f,0x74194958820714836b01500c11,0xe6b16a48820418a419c1b00c13,0xe6b16a4948341c410181b40c17,0xa4ad8e698a41882041c1b00c31,0xe6b16a49cc520c410201b80c33,0xa4ad8e69c41014834181b40c71,0xe4b58b51cc520c410200500cf0,0xe6b12b51cc520c410201c41300,0xe41d4958c41018a46b01582401,0xa4ad8e68c41018a441c1ac3001,0xb5258e68c4101cc52201c43100,0xa5a18e68c4101cc52241643400]),
(0x4b030009805e33c36160300,[0x836a426509c0,0x40099041b1ae],[]),
(0x6381c038003e1f1f3effc00,[],[0xe4a0e66948c188205a81bc0121,0xe52507698ac104041ac1c00123,0xe4a0e66b0a4188205a81c80161,0xe4a1a73148c1882052c1c80321,0xa5a507698a4188207301840901,0xe6b12859483104073281d00903,0xe6b0e65948a188204a01d40921,0xe6b168398a4188205241d80b01,0xb41cc52292d188207301981821,0xc4a04101ccd2906b53804c1823,0xb41cc523149188206b81481861,0xc7354941cc520c4102c1dc18e0,0xb41d49718a4188206b00902101,0xc39928714831040b53407c2103,0xe525a8398a41882062c1e02301,0xe399ac5a92820c410141f02700]),
(0x231ece200780070771c1df8,[0x12a030c53b888],[0xe6b16731483128204a01e40809,0xe6b16731483129210201e8080b,0xe6b168398a41a8410241ec080f,0xd7316521cc9080625201e80819,0xe6b1673148a189210201f4081b,0xd731662a0e2080835241ec0839,0xe6b16522923120203981f80849,0xe6b16522923120e10181fc084b,0xe6b16522928188203982000859,0xd7316a4948101c624181f80909,0xd7316a4948101d03118200090b,0xd7316a49487080624181fc0919,0xe6b16a4a0e3118202902040949,0xe6b0e859062080c54a819409c1,0xd730e41a1662a4410281940b48,0xe6b0eb5250520c410182080bc0,0xb629c732502080a41b40b80c07,0xa4a16731483138206b01e40c09,0xe6b167314831292102020c0c0b,0xd7316521cc90806252020c0c19,0xc5a9c941cc520c410340b80c38,0xe6b1673292520c410202143040,0xd7316a49cc2080a41a02143100,0xe69d8b5250520c4101821c3400]),
(0x231ece20060ec0c071c1df8,[0x221b1a8480ea,0x62604e8481aa],[0xe6b16522923120203982180849,0xe6b168398a41a84102423008c8,0xe6b0eb5250520c410182340b07,0xe6b16731483128204a02380b09,0xb6a9c732502080a41b02240cc0]),
(0xfc01fc3f8fe0f0f1e00000,[0xe6280244886a,0xc70944341009],[0xe2906a4ad07308206341cc00f1,0xe62d4941cc520c4103422003f0,0xe4a1a520ce6608205a82240411,0xe525a208107618a41ac2280413,0xe4a1a520d87308205a822c0431,0xe41da62b0835882052423c0491,0xe6a50520ce6608205a82440c11]),
(0x49c30008791e8ff0007bfc0,[],[0xe6b16a4a083388203142400411,0xe6b16a4a0c520c4101c2480700,0xe6b16a4a0a4188203982500a01,0xb52507314836882073013c1091,0xe6b16a4a0a438c410182541093,0xe6b16a4a0e41882031425c10b1,0xb7358941cc520c410280cc10f0,0xb5250d71cc520c410301601300,0xd6392851cc520c4102c1ac2500,0xe3b5095a8c520c410301602880,0x94296c734c520c4101c2482c00]),
(0x1f8187f0f800001f3effc00,[],[0xb525073148d188207301540621,0xe5a9282906d1040733024c0623,0xc4a0e62906d5a84103807c0627,0xe5a928398a4188206b02580661,0xe62d4941cc5104041b42600663,0xe52507698a41882062c26406e1,0xc7354941cc520c4102c0e007e0,0x952d073148c188207342480821,0xb5350918820398a47301640a01,0xa5b52818820398a47301c42801,0xe6b16a41cc520c410242743800]),
(0x60e1c0203980c7c771c1df8,[],[0xe6b16a4a0e3118202902680149,0xb5250730405234627301400409,0xe6b167314831292102026c040b,0xe6b1673148a188204a02700419,0xe69ccc58405228624a02540509,0xe6b16a4a0e520c410182780940,0x62b587439441a44102c1780948,0xe6b16a49cc520c4102027c09c0,0x9435873394520c4102c17c0b40,0x942d4101cc3138a46b01401009,0xc5b9a521cc102543120270100b,0xc5b9a521cc90806252026c1019,0x7339a103163124a45202541049,0xe6ad4941cc520c4103000c1407,0x942d4101cc3138a46b01301409,0xe6a907304031312522c26c140b,0xa439a101cc92906262c26c1419,0xb539a732502080a41b000c1438,0x83b5841b9262a84102c1b01848,0xd6392732d42080a41a024c18c0,0xc5b9a83a922080a41982782140,0xd618ae51d02080834ac1782141,0xd6250e51cc2080a41ac17c21c0,0xc5b9a732922080a41a027c2340,0xd620ee49062080c552c1b02501,0xe4b58b51cc520c4102024c2700,0xb5398732502080a41b41d028c0,0xe6b16a4a0e520c410182b02940,0xe62d4941cc520c410341d02b00]),
(0x307ff80000001f1f3effc00,[],[0xb525073148e188206b015c0c21,0xe6a0e31040c3148a4ac1680c23,0xe6a0e31040c524c522c1a80c27,0xd720e6291491882062c1680c61,0xe69cc520d6a1040943021c0c63,0xd720ea498a41882062c1a80ce1,0xe6b16941cc520c410282803000])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_1 : OK 14 L15 (d14_0_1.map (fun x => x.1)) := bat_ok (by decide) d14_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x60e1c026000ec7c771c1df8,[],[0xe6b16a4a0e3118202902840149,0xe6b1662a9241a04101c2900448,0xe6b1662a92820c4101c2980458,0xe6b168398a41a84102429c04c8,0xe6b16a4a0e4198410142a40548,0xe6b16a498a20808341c2ac0901,0xe6b16a498a20810419c2b40903,0xe6b16a49483120203982bc0909,0xe6b168398a2080835242c40b01,0xb635c62a9241a04101c2ac1048,0xb635c52292101c624182bc1049,0xb635c62a92820c4101c2b41058,0xb635c62a0e41a8410242c410c8,0x83ad441a5a62b8410301741448,0xb535c732502080a41b01d014c0,0xd7312b51cc520c4102004c1807,0x94296101483138e66b01901809,0xe6b16731483129210202dc180b,0xb635c521cc9080625202dc1819,0x9639a732d42080a41a004c1838,0xb635ca498a20808341c2902101,0xb635ca498a20810419c2982103,0xb635c83a922080833142a42141,0xb635c62a0e20808352429c2301,0xe69d8b52502080a419807c24c0,0x6431a753922080a41ac1b42540,0xc3b5c942d4520c4101807c2700,0xa59d0969062080c57301742901,0xe6a96941cc520c410301d02b00]),
(0x43c1c03e00600f0f1e7bfc0,[],[0xe6b16a49068388203142880111,0xe6b16a4948838c4101828c0113,0xe6b16a4a0e62882020c2940151,0xb520e62a5a4188207301440441,0xa43161025c520c4733426c0443,0xe6b168398a4188205242a004c1,0xe698ac59d44188204a025c0541,0xe6b16a49068388203142a80911,0x94398a5948730c410341d40930,0x83ad441a5a6288207301441041,0xc5a905225c100c4733426c1043,0x62b9a419d4c588204a025c1051,0xc5b9a4198a8388205242a010c1,0xb520e62a5a4188207301381441,0xe6a507329831040522c2701443,0xd72d4941cc520c410300a414c0,0xe6a928390662882062c2a014c1,0x83a564198aa688207301b01811,0xd6392521ccb50c410202581830,0xc5b9a83906a488203142a82111,0xe625073148a58c410341d42310,0x95a0ea698a4188207301b02501,0xe4b58b51cc520c410202582700,0xe6b1673148a48c410202d82810,0x83b584198ae508204ac1742811,0xe6b16941cc520c410282e02830,0xc5b9aa4948730c410202d82900,0xd620ee518a4188204ac1742901,0xe6b16a4948838c410182e42910,0xc5b9a521cc940c410282e02b00]),
(0x47838003c03e1f1f3e39c00,[0xa468023389c6],[0xe6b16a29128188203982b80221,0xe6b16a29128188e10182c00223,0xe6b16a18928398202902c80229,0xe6b16a314834a04101c2cc0268,0xe6b16a4a062398202902d00289,0xe6b16a4a0e6188202902d402a1,0xd7306239968290204a82dc1039,0xe6918b525073144100c3001078,0xa42c204b4a43986273020c1081,0xe6b0e65a8a4189210203081083,0xe6b1075a8c520c4102430c1087,0xe6b0a45a8624a0203983141089,0xe6b0a45a8624a0e1018318108b,0xe6b0a45a9281882039831c10a1,0xe6b0a45a928188e101832010a3,0xe6b0625a9283982029032410a9,0xe6b0c55a8834a04101c32810e8,0xe6b128398a4188205a832c1181,0xe6b128398a4189610283301183,0xe6b0e62916a188204a033411a1,0x46b8c541d8b5244100c0f411e0,0xc5b88331507524410340c01807,0xa42c204b4a4398627301e81881,0xa430204b862291673343081883,0xc5b8833154941c410340d41980,0xb530e64a0a41882073432c1981,0xc4b483315ca41c4102c33c2038,0xe6b16a314834a04101c3402208,0xd62dc6188a44a8203a01fc2209,0xd62dc920d07314410281ec2218,0xe6b16a291281882039834c2221,0xe6b16a20d28398410143502228,0xe6b107314835a8410243542608,0x95b8c520d8d41c4102812c2620,0xd621c9398a40806252c1b82a01,0xe5358b41cc520c410242602e00]),
(0x3fc3fc7f9feffff0000000,[0x8118907518a9],[0xb52507718a4188206b02e80101,0xa4a0e6714831040c5b409c0103,0x941cc5710620818b5340840107,0x4188207316a4a0e62b42ec010f,0x941cc56b16a20c41038084011f,0xa4a0ec598a4188207342f00301,0x941ccd614831040b5380d80303,0x8398ad610620816a4b81040307,0xc5a928398a4188207343640701,0xb52507314831040d6381a40703,0xd62d4941062080e62b81f00707,0xc5a928398a4188206b82f00f01,0xd62507314831040b5380e80f03,0xe5a928398a4188206342e81f01,0xe6b16a4a0e6290620803803f00]),
(0x61c0e0207f00700f1e7bfc0,[],[0xe6b16a4a083388203142f40091,0xe6b16a4a0a438c410182f80093,0xe6b16a4a0e4188203142fc00b1,0x62a16c3a483508207342a80491,0xe6b16a42483388202982fc0891,0xe6b16a398a4188204a03040a01,0xa4b98b31441010683b429c0a03,0xe6b16a4a0a4188203983100a81,0xc5b54e41cc520c410241e00b80,0x83a54b20cc5688207301941411,0xb625482902069cc31382dc1413,0xe6ad0731544188204b03281431,0xd73168524c520c4101c1481470,0xe6b16a398a4188204a03381801,0xe6b16a41c41018a41a433c1803,0x9628e820cc5588207342cc1811,0xa4adae41cc520c410301d81a00,0x94356a398a41882073017c1a01,0xe6b16a4a083388203143442091,0xe6b16a398a448c410203482190,0xa5b98d498a4188203a01b42281,0xe4358b524c520c4101c2642380,0xe6b16a398a448c410203582410,0x93a16c20cc5708205342b42411,0xe6b16a3992520c4102035c2430,0xe6b16a4a0c520c4101c3602480,0x7329ae4b0a41882042c2b02481,0xc329ae49ca440c4102c2e42490,0xe6b16a41cc520c410243682580]),
(0x530203118261c00c611b0de,[0x410292e5b0cd,0x18859c2018924,0x14071446205a3,0x223292e5b00d,0x220290b331ae,0xe5144618524,0xb61c48205a3],[0xe6b16a4a0e6290620803700605,0xe6b16a0a50731483100374060c,0xe6b16a4a0e628c4101036c0960,0xe6b16a4a0e628c410103901130,0xe6b16a4a0e628c4101039c11c0,0xa4ad8e6a0e628c4101036c1460,0xd625c850047310a11ac3c02205,0xa4ad8e6a0e6290620803702805,0xa0ad8e6a50731483100374280c]),
(0x11ce60d387000f707860000,[0x1623040438d85],[]),
(0x530200d0a261c0076061e18,[0x4159c60428ac,0x6052dc169444,0x2219560720ea,0x10058ce12304d,0x221b96052185,0x415b0603a9c8],[0xe6b16a4a0e62848310036c0053,0xe6b16a4a0e6290610083a40c28,0xe6b16a4a0e3290410180780c60,0xe6b16a4a0e6094831003b00c88,0x721468329c9635610083a41114,0x728488329c9635631003b01214,0x521d6a4a186734610083a41460,0x129d6a4a186734831003b014c0,0xc6b868328a9391610083a4210c,0xc6b8481a8a9391610180782114,0xc6b88832829395631003b0220c,0x709488329c96356310036c2803]),
(0x63010c087a1ff0001e7bfc0,[],[0x41a92e6a0c72882062c2940151,0xe6b16a4a0e4188203143780441,0xd72d8a49068388203143780811,0xe6b16a2a50730c4101037c0e00,0xb520e62a5a4188207301781141,0xd72d4941cc520c410301d411c0,0xb5352e41cc520c410301a01a00,0xa59d0629069688207301782111,0xe6a9694148730c410301d42130,0xa5a5ae4148730c410301a02600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_2 : OK 14 L15 (d14_0_2.map (fun x => x.1)) := bat_ok (by decide) d14_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x49830088c12898e004d146d,[0x6103588538e9,0x1006982728d84,0xb1258a2182e,0x1800a167728c3,0x1400b5674b0c3,0xd4142321d26],[0xe6b16a4a0e6290620803840232,0xe6b16a4a0e6290620803880306,0xe6b16a4a0e62906208038c0312,0xe6b16a4a0e6290620803940449,0xe6b16a4a0e6290620803980548,0xe6b16a4a0e6290620803a00701,0x94296c734e6290620803840832,0xe6b16a4a0e6290620803a808b0,0xe6b16a0a507314831003ac08e0,0xe6b16a4a0e6290620803b40a06,0xe6b16a4a0e6290620803b80a14,0xe6b16a4a0e6290620803bc1089,0xe6b16a4a0e6290620803c010e0,0xe6b16a4a0e6290620803c41109,0xe6b16a4a0e6290620803c81114,0xe6b16a4a0e6290620803cc1148,0x94296c734e6290620803a81230,0x14a96c73507314831003ac1260,0x94296c734e6290620803c42089,0x94296c734e6290620803c82094,0x94296c734e6290620803cc20c8,0xe6b16a4a0e1314831003d02105,0xe6b16a4a0e6290620803d42114,0x94296c734e6290620803982448,0xe6b16a4a0e6290620803dc2501,0x94296c734e6290620803882806,0x94296c734e62906208038c2812,0x94296c734e6290620803a02c01]),
(0x530200d1a261c0076940e38,[0x4159d43400ac,0x223aca34014c,0x411b96051d85],[0xe6b16a49d0530c4101007800a3,0xe6b16a49d0430c410140780c60,0xe6b16a4a0e6290610083d81054,0xe6b16a4a0e6290610084001444,0x17358b525073148310040814c0,0xe6b0e522166524610083d81604,0x509d8e6a1665248310039c2803]),
(0x49830088c12889e004d1465,[0x2072d0c20ce9,0xa06a8861a049,0x606a1250a9c7,0x10068c85399c1,0x1202b5c41882a,0x802a50d71822,0xb1308e3242a,0xc3ac61321ca,0x1c00b12b19048,0x1a02a143224e6],[0xe6b16a4a0e629062004384003a,0xe6b16620cea2a5020043840312,0xe6b16a4a0e6290620803e40449,0xc6b849520a43986b0043980468,0xe6b16620cea2a5020803e40541,0xc6b84430ca93a90b0043980740,0x389c9199646a14560439808a2,0x389c44296968cc56043980a06,0x12ad4019046435c74b03c41089,0x2ad8a190466a12770438410e0,0x12ad466b84040c874b03c41105,0xe6b16a4a0e6290620804041109,0x2ad864244a68c877043841244,0xe6b16152507314831004182089,0x12ad864244a68c877004042094,0x942960734e6290620b03c42098,0xe6b16729101329231004182105,0x94296620ce02b9a20b03c42114,0x12ad864244a68c877003e42806,0x12ad8a190466a1277003e42882]),
(0x660118103c0e181f3effc00,[],[0xe6b16a4a0e6290201883e000a9,0x521ccc4ad0a188207342d402a1,0xe6b16a4a0a4188203983e80481,0xe6b16a4a0a4188e10183ec0483,0xe6b16a4a062398202903f00489,0xe6b16a4a0e6188202903f404a1,0xe6b16a398a4188204a03f80581,0xd72d8a29128188203983e80821,0xd72d8a29128188e10183ec0823,0xd72d8a18928398202903f00829,0xe6b16a398a4188204243f80861,0xe6b16a424c7188202143f408a1,0xe6b164525073144100c3fc0c18,0x53212d20cec7284102c2fc0c28,0x62a50d3b0837284102c2fc0c88,0xd724c452c6229c204302841089,0x83292b3b420290627301fc1281,0xa4b58e3148341c4102c12c1380,0xd72d4941c833144103029c1818,0xb520e6624a4080627342f81881,0xb520e562483338410343441888,0xa7358b41cc520c410241c01980,0xe699241894b29c204302842029,0x64254b080ed290627301fc2221,0x9531ae20cc541c4102c12c2260,0xe6a96920d073144103029c2418,0xa59d0629189080627342f82421,0xa59d0520d89338410343442428,0xe531ab3150720c410241c02460]),
(0x560203031cc00f63a664300,[0x22718a7181a4,0x645a020488cc,0x41339a7200a3,0x22035c658ce5,0x605b024409c9],[0xe6b16a4a0e628c41010080014c,0xe6b0e542cca48c410103b00c50,0xe6b16a424a720c410180800cc0,0xa4ace5430ce68c410103b014c0,0xb531ae4a0e628c410104081510,0xe6b02b525073148310044c2260]),
(0x63010c087c1fc0301e7bfc0,[],[0xe6b16a4a0e62882020c40c0051,0xe6a0e522586584031283f40053,0xe6b16a4a0e4188203144100071,0xd72d89510683882031441000d1,0xe6b16a4a0e62882020c4140451,0x629d0b53124188207342fc0541,0xb531a971cc520c410201c805c0,0xa4ad8e6a0e62882020c4140851,0x5320ea5906c488207342fc0a11,0xa5b58e4948730c410201c80a30,0xe6b16a498a41882041c41c0c01,0xe6b16849cc5204031283f80c03,0xd72d8951067408202984100c11,0xe6b16a49d04188202984100c41,0xd728c53a564188204302a41141,0x87258b51cc520c4103434811c0,0xb520e62b124188207342fc1841,0x97358b51cc520c410201c818c0,0xe6b16a49cc520c410204201a00,0xd72d09398a4188205302981a01,0xe6994729069588204302a42211,0xa5a58e4148730c410343482230,0xa59d053106c488207342fc2411,0xe4b1aa5948730c410201c82430,0xd72d895148730c410204202500,0xe6a16749066288205302982501]),
(0x49830108c12698e008e4c1e,[0x41031aa724e8,0x226a1253a9c0,0x2269c0851589,0x41435c503127,0x2241c0d6154e,0x971045585a3,0x22028a93b9ac,0x180518471850b,0xe4902558903,0x14061847185ab],[0xe6b16a4a0e6290620804240305,0xe6b166208ea2a4680044240701,0xe6b16a48507314831004300704,0xe6b16a4a0e62906100842808b0,0xe6b16a4a0e62906208043c0a05,0xe6b16a4a0e6290610084401098,0xc6b869520a43996100844010e0,0xa4246e634a4399610084281148,0x94296c734e6290610084281230,0xc6b869520a43996100842820c8,0xc6b869520a43996208043c2501,0x94296c734e6290620804242805,0x41196c734ea2a4680044242c01,0x90a96c73507314831004302c04]),
(0x49830088492898e006d1464,[0x121029cb69043,0x162029c13112c,0xa0235c940866,0x404aca4538c1,0x91394122c65,0x42b5c940826,0xe28c494102c,0xa384cb1b04d],[0xe6b16a4a0e6290620043a8003a,0xe6b16620cea2a5020043b80312,0xe6b16a4a0e629023100428042a,0xe6b16a4a0e62906208042c0449,0xa4244e634a43986b0043cc0468,0xe6b16a4a0e6290620804340a14,0xa20c0e5b4a83992c1043cc1049,0xe3044a1a0ed291895804281109,0xe30c0a120ed291895843a81118,0x41996a4a0ec2b9a20804341230,0x64a00e5b4a33a88c1043cc2045,0xe6b16a4a0e62906208044820c8,0x46344a1a0e12b8c95804282105,0x46340a120e32b8c95843a82114,0x41996a4a0ec2b9a208042c2441,0x41996a4a0ec2b9a20043a82812,0x40996a4a0ec2b9a31004282c02,0x61904e634a93a90b0043cc2c40]),
(0x49830088c92898e006dd026,[0x224914b280ce,0x41224cb70145,0x4b0b8c04a984],[0xe6b02b524e8298601100780452,0xa4244e634a43986b0043c80468,0xb284e8325a31288c0384040548,0xa4244430cae3b1ab0043c80740,0x84998b0144a68c870b83840832,0x84998a1904b680a70b83840a12,0xe6b16a4a0e6290620804381029,0xe6b16a4a0e6290620804441221,0x17358b52507314831004501260,0xe6b16620cea2a5020804381301,0x61904e634a93a90b0043bc2441,0x41996c734ea2a5020043c02812,0x60906e634a93a90b1004402c02]),
(0x530201d18261c0076141e38,[0x6159d42600a8,0x613b0a2401cb,0x4361dc1400ab],[0xe6b16a49d0430c410140a00c60,0xe6b16a491073144100c4642230])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_3 : OK 14 L15 (d14_0_3.map (fun x => x.1)) := bat_ok (by decide) d14_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x4b0301019a5130076f58220,[0x4171486581a3,0x222b9a658083,0x22329c369564,0x4130da02914e,0x22039a42a8cb,0xb53043405c7,0x41180c5539ab,0x163028a23b82c],[0xe6b16a4a0e6290610083ac0074,0xa4244e6948730d6c0043c40491,0xe6b06b525073144101008004a4,0xc6b84419527521603043d40681,0xa4092e314876b0011ac3a81091,0xa4ad8d720e6290610084501288,0xd6112e31447520011ac3a82089,0xe6b161525073148310045c2130,0x61904e695275216c0043c42481,0x521d6a4a186734610083ac2824]),
(0x530201d18261c0076141f18,[0x435b141401c7,0x4162dc340147,0x410396c2a06a,0x4119d40638ab,0xc59c8810d21],[0xe6b16a4a0e6284831003900053,0xb4a8c81b8ac3904103407800a3,0x83094b495c46346101c3a40464,0xe6b16a4a0e629061008454060c,0xb4a848315c46346101c3a40864,0x959544388686b8c1030450220c,0xe6b16a4a027314831004682228,0xa4ad8e6a0e629061008454280c]),
(0x530201d18261c0076160f18,[0x415b143401c7,0x4162dc338148,0x801acca439ac,0x220298b2a06e,0x10059c8c08d22,0x413b14e4146b],[0x83094b495c46346101c3a40464,0xe6b16a4a0e629061008458060c,0xb4a848315c46346101c3a40864,0xa4ad8e6a0e629061008458280c]),
(0x530201d18261c0076940e38,[0x415b143381c8,0x221b0ae3a80b,0x2219d456380b,0x411b96c51c05,0x411958752c0e,0x221adca61407],[]),
(0x498300c8c12898e006d542c,[0x24914b704c5,0x120139412ac64,0xb6282233927,0x600a4ea2b1ae,0xb519223848c,0xb619c23848a,0x160c4e3ad2a,0x14059d2160866,0x18059dc150866,0x407118b284c9,0xe088a958c8c],[0xe6b16a4a0e6290620043bc0033,0xe6b16a4a0e6290620804600305,0xc6b849520a43986b0043bc0449,0xe6b16a4a0e6290620804741304,0x94296c734e6290620804602805,0x94296c734e6290620804742884]),
(0x289b3008424dc0104af6049,[0x1a35188209520,0x43698aa49180,0x625188d61520,0x522c6a73588,0x802b50e52d23],[0xe6b16a4a0e62906208046c01a2,0xe6b16a4a0e62906208047001e0,0x4028c77144c6a0235a43840628,0xb525cd620e62146208046c08a2,0xb525cd620e62146208047008e0,0xe6b16a4a0e6290620804781601,0x63b8805144c434235a43843030,0xb525cd620e6214620804783201]),
(0x660003d307060c60a07cf00,[0x122620a120143,0x830a1c0608c9,0x4143149200a3,0x64039823242b,0x64039025a426,0x64131c048568,0x2218189720a4],[0xb5398d3992828c41010080014c,0x81b98d515272040232c07808c1,0x35b1cd525073148100844c1980,0x62b1cd42cea48c410104682250]),
(0x28e330082271c00368d8c26,[0x225116c68105,0xa46984a48580,0x412290c2816d,0xaa6982418980,0x4102caa4358e,0x1452340613061,0x4160145411ab,0x41020a45b58e,0x226a1447158b,0xaa2182d0086c],[0xb525cd61d03218a100849008a8,0xe6b16a4a0e6290610084a808e0,0xe6b1041ace62a9210084a80c60,0xb524e62b903235810084900e20]),
(0x28b330081259c01154cc486,[0xa102c8a73588,0x1a40182a19449,0x1440358510466,0x18050c2532d04,0x8a6846530182,0xd208a1329c9,0x14400c2d308ac,0x3231262b4ea,0x1406116119446],[0xe6b16a49d0208cc401446c0194,0xe6b16a4a0e62906208047c0262,0xe6b16a4a0e6290620804800462,0xe6b16a4a0e6290620804840603,0xe6b16a4a0e6290620804880622,0xe6b16a4a0e62906208048c0642,0xe6b16a4a0e6290611004900894,0xe6b16a4a0e6290620804940909,0x51ac80508c77058d4a03840981,0xe6b16a4a0e6290620804980c60,0xe6b16a4a0e62906208049c0e20,0xe6b16a4a0e6290620804a00e40,0x8189cd61d6a490c500449c1094,0x201d612988850dae62439810a1,0xe6b16a4a0e6290620804a41184,0xe6b16a4a0e6290620804ac2244,0xe6b16a4a0e6290620804b03003,0xe6b16a4a0e6290620804b43011,0x7311020b96a48dac0144783110]),
(0x28b330081259c01156e4086,[0x144694c118980,0x8a3046c680a2,0x20530462b4e4,0xc468c2a48980],[]),
(0x28b330081259c01116e4486,[0x1a400c2a308a9,0x553561231c3,0x112c8a3b58e,0x400b88d5a927,0x14060464599a5,0x15098b694e4,0x8a698a310580,0x8d008aa30c29,0x14403583098a2,0x6225836a902,0x180514c359101],[0xe6b10312ce6291490044880262,0xe6b16a4a0e6290620804b80603,0x5005a71248b1b1464383c40606,0xe6b16a4a0e628c4101046c0862,0xb525cd61d03110c50044bc08e0,0xb525cd61d03110c50804940909,0x4028a35984c684ee4a03840941,0xe6b16a4a0e6290620804c00a60,0xe6b16a4a0e6290620804c42094,0xe6b16a4a0e6290620804c83003,0xe6b16a4a0e6290620804cc3011,0x8189cd61d6a490c50044c03014,0x73156a4a1cd610620044a43104,0x7315020adcd60d490104783110]),
(0x28b330081259c01156cc086,[0x8a30c2d008ac,0x144694c118980,0x8d30c2a008a9,0x144098ac1006d,0x8d0292608865],[0xe6b16a49d0208cc40144700194,0xe6b10312ce62914900448c0262,0x4380a35b84a40589698398028a,0xe6b16a4a0e6290620804bc0864,0xb525cd61d04194c11004a80894,0x8189cd61d6a490c50044981094,0x201d612988850dae62439810a1]),
(0x28b330081259c01116ec484,[0x14408c4d280cc,0x1441982d0144c,0x836982a49580,0x508d6c6a904,0x1446982311580,0x141281a458c4c],[0xe6b10312ce6291490044800262,0xe6b16a4a0e628c410104700862,0xb524e62b903111ac0044c40a60,0x8189cd61d6a490c50044a01094,0xe6b16a4a0e6290620804f414a0]),
(0x520e031302c1830ca07cf00,[0x4c5a0a118124,0x414358b010a9,0x2242d2c200a3,0x415b1a820123,0x225a0ad1812c,0x2262d25401a3],[0xc6b8c829d4920c4102c0800cc0,0xe6b16a4a0e6288241804641150]),
(0x63010e09c20ff8000e39df8,[],[0x4325ca694e10206262c2680149,0xe6b16a49483120203984d00809,0xe6b16a3a50520c410184d40e00,0x63a5ca68403130a442c28c1109,0x53a5ca699820808342c2a81141,0x8625ca69cc2080a41ac27c11c0,0xe6b16a498a41a04101c4d81208,0xe6b12a41cc2080a41ac11c2107,0xb5250731483138206b01f82109,0xc4a0ea30c410396523431c210b,0xc4a14730c4b290207343142119,0xe69d4b6250520c410180d02138,0xb525cd41cc520c410302142600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_4 : OK 14 L15 (d14_0_4.map (fun x => x.1)) := bat_ok (by decide) d14_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x66001e1307c018070e39df8,[],[0xa2906262d27418207343e000a9,0x4298ec4292b188207342d002a1,0xe6b16a29128188203984dc0821,0xa62d06188ee081252343ec0823,0xe6b16a18928398202904e00829,0xe6b16a4a062398202904e40889,0xa5b1ae39928188202904e008a1,0x63a12d08062728a462c2f80c09,0xe6b164525073144100c4e80c18,0x65212c080ee188a45b42c01221,0x65212c3b820188a45b434c1281,0x97296c41cc520c410343541380,0xe6b16a3152820c4101c4ec1420,0xa62d06188ed080a44b83ec1421,0xe6b16a41cc520c410244f01460,0xd4a0e672862080a462c2f81881,0x45b1ae315075244100c4e81980,0xc398a41892b428207342d02029,0xb524e62910e188206b02002221,0xe6a18b524c520c4101c0ec2260,0xc4a146188203b8a45b434c2409,0xc5a9c920cc541c410343542418,0xc4a146188ee080a45b42c02421]),
(0x28b330001a59c01156ec084,[0x8d08c462a920,0x8a098a303582,0x83331aa004a9,0x8a098a31018d,0xc46a92308182],[0x51ac80508c77058d4243840065,0x4028a35984c684ee42438400a5]),
(0x780021c23a707847f001df8,[],[0xe6b16a4a0e3118202904f80209,0xa3998b2a081039231343f0020b,0xa3996c41489188206b84e00219,0xe4a1ac3148311c205a84e40309,0x5338e8525a20808362c3440381,0x4299483a581038625b42c80449,0xa3998b2a081034624b83f00489,0xe5a9ac424e1014623104f80809,0xa5b0e62a081035231384e0080b,0xa62ce641489188207343f00819,0xe6b1282988102c623a84e40889,0x53a0ce4a9a41b04102c3440988,0xe6b16a4a0e3118202904fc0a09,0xe6b16a4a0e520c410185000b80,0x42b0c86a5c102c623a84e40c09,0xe6b16a4a0e4198410145040c88,0xd729283b0c2080a41ac3100e80,0x4520a649d8312c207342c81049,0xa62ce641483124206b83f01109,0x4320ac4b5c311c205a84e41209,0xe5a9ac424e2080833145041301,0xe6b16a4a0e520c410185081440,0x5719483a582080835b43501441,0x5521c649d841ac410343501448,0xd5392831ca20808362c3441601,0xd4a1ca61cc520c4102c3101b00,0xd4a14e398a41b04102c3441c08,0x74b10a6adc520c410185001e00,0xe59dac4a902080a41981342047,0xb5250731483138206b02042049,0xc399282a88103963134324204b,0xc4a0e65148b188207343242059,0xe6b1675250520c410181342078,0xc399282a881038625b42c82089,0xc4a0e65148312c207342c82109,0x74b10a6adc520c410185082180,0xc39928728a2080835b43502181,0xc4a0e6538a41ac410343502188]),
(0xc3cc3df87e000001e7bfc0,[],[0xa4b9ac58c4101cc522014c030f,0xb5250731483708206b02080311,0x62a0e4188207292c5b43000313,0x941ccb50820638a41b42340317,0x8398a41a92c588207343000331,0xd62d4941cc520c4103850c0333,0x73250b538a4188206342340371,0xe6a92c59cc520c4102014c03f0,0x9439a731483608205a85100411,0x62b16418820729283b43fc0413,0x62ad841a0ea488206b84e80431,0x83b94d498a460c4102c3680510,0x733128588207148353427c0511,0x5231ab5250730c410382e00530,0xe6a50730820594836285101011,0xb618a4188206a0ea4b84e81013,0xc598a41a928388207343fc1031,0xe520ed48c41018a462c3681101,0xc6948b50c41025073382e01103,0xc49cc8594835082073427c1111,0x96214731483688205b85001411,0xe6b16a49cc520c410205141500,0xe5212d38c41018a462c3601501,0x84b94d398a460c4102c3601510,0xe5a92838c41018a46b02641c01,0xa4b968398a468c410302643410,0xe6b16a49cc520c410205183c00]),
(0x28b330081a5bc01056e40c4,[0x1a408c0a488a6,0x262080950ced,0xc1224021a8ed,0x1a40a803124a6,0x83501a12992c],[]),
(0x516081d2df0020577701020,[0xa20ad4700c86,0xa22296139860,0xa2584e330144,0x412906702966,0x222ad4730064,0xa4389ab080ca],[]),
(0x2660e1d03cf00060c039df8,[0x1285002328964,0x85600c743549],[0xe6b16a189283982029051c0229,0xe6b16a4a0e61882029052002a1,0xc3a4ca18820434a45b83180389,0xe6b16a41cc520c410245240398,0xe6b16a290624a0203985281009,0xe6b164525073144100c52c1c00,0xb49d062914d080627302182221,0xe6b14920d073144102c23c2260]),
(0x1f033019c00e070771c1df8,[0x14958086415a7],[0xe6b16522923120203985300049,0xe6b16522923120e1018534004b,0xe6b16522928188203985380059,0xe6b16a4a0e31182029053c0149,0xe6b16a498a20808341c54001c1,0xe6b16522543118203a05340849,0xe6b168398a41a8410245440c08,0xe6b168398aa20c410245480c18,0xe6b1662a9241a04101c54c0c48,0xe3b58b5250520c410185500cc0,0xe42967331a2080a41a411c1047,0xe6b16522923120203985541049,0xe6b16522923120e1018558104b,0xe6b165229281882039855c1059,0xe6b16a498a20808341c5601101,0xe6b16a498a20810419c5641103,0xe6b16a49cc520c410205681107,0xc72da848c4101ca43283181109,0xe6b16a49483120e101856c110b,0xc72da848c47080a43283141119,0xe6b16a4a0e2080833145701141,0xc2a8c76a122081641b83501143,0xe6b16a4a0e3118202905741149,0xe3a12a598a20808363456011c1,0xc72da4198a2081074a830c1301,0xe6b168398a2081441a45781303,0xc72da311481024e64283081309,0xe6b1673292520c4102057c1340,0xe6b1662a9220808341c5801341,0xc6a9c62ace41a0410242b41348,0xe6b16941cc520c4102858413c0,0xe5b14732502080a41b40e42c00,0xb53528398a41b8410301ec2c08,0xe634e942d4520c410182103007,0xb4292101cc5234627302383009,0xe6b1673148312921020588300b,0xe6b1673148a188204a058c3019,0xe6b16a4a0e520c410181cc3038]),
(0x2cc1c3206006c0c01e7bfc0,[0x12a02c4428466,0xa6600e84b56a,0x12a1ac2430805,0x1205306229026],[0xe6b16102928398a41885900055,0xe6b16a4a0e1018a41885940145,0xe6b16312928398a10105980454,0xe6b16a4a0e3118a10105a00544,0xe6b16312921020e62905a80845,0xe41883125ac395610285a40854,0xe6b16a4a0e3104062905c80941,0xe6b16a4a0e3118a10105d00944,0xe6b16520c4a4a0e10185d81014,0xe6b1631040a4a0e62905dc1015,0xe41883135276154102c5a41054,0xe6b02b52507314831005e01803,0xe6a0c520c4c484075a85cc1811,0xe430c5235231040752c5bc1841,0xe6858b52507314831005e4240c,0xe6b16522923120e10185e82444]),
(0x2660e1e03cc01860c039df8,[0x1285802328944,0xa4635003a566,0x1095844328144],[0xe6b16a189283982029059c0029,0xe6b16a18928398a10105a4002b,0xe6b16a290624a0203985ac0069,0xe6b16a4a0e6290201885b000a9,0xe6b16a4a0e6188202905b402a1,0xe6b16a18928398202905b80829,0xe6b16a29128188203985bc0a21,0xe6b08b525073144100c5c00a60,0xe6b16a4a0e620c410145c40aa0,0xe52d2c3148341c410345480b80,0xe6b16a1890931c202145b81029,0xe6b16a290624a0203985cc1409,0xe6b164525073144100c5d41418,0xe6b16a290624242031c5ac1809,0xe6b16a41cc520c4102461c3400,0xe6b16a398a4188204a06203401])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_5 : OK 14 L15 (d14_0_5.map (fun x => x.1)) := bat_ok (by decide) d14_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x7c000cc0781ef0f01e7b300,[0xa60398812ce1,0x18b034a8518e9,0x410394432465,0x149034245886c],[0xc68c4a5840e414873243340113,0xc68c484840e3296521c31c0117,0xe6a50c59cc520c410285ec0133,0xe6948c5a923104083985f00141,0xe68c4c5a921020e62905f40145,0xe6948b628c3104074245f0014d,0xe68c4c5a928384062905f80151,0xe68c4c5a928398a10105fc0154,0xe6840c5a928398a41886000155,0xe6948c5a923104083986040171,0xc68c452040e51cc942c32c0313,0xe6b165204083a9231185f00414,0xe6b163104062a9283905f80415,0xe6b165204083a9231186040417,0xc6a963114873040e4243340431,0xe6b16940c4101cc52285ec0433,0xe6b163118a1029283905fc0445,0xe6b163120e62a9210105f40454,0xe6b161018a41a9283886000455,0xc6a123129652040e31c31c0471,0xe6ad8520407428c31245f004d4,0xe6b16a48c48384062906080511,0xe6b16a4948838c4101860c0513,0xd718a83840c5a9231105f80514,0xe6b16a48408398a41886100515,0xe6a92c58c410148839860c0531,0xd720e62a9231040c5905f80541,0xd720e41a921018ac5886000545,0xe6a92c598a4184083886100551,0xd71068398ac5a9210086000554,0xd63907304031148a5a43340701,0xd639494040311cc522c32c0703,0xd638c5204031296849c31c0705,0xd720e10148c58c4a49860c0711,0xd720e31040c5a9252186040714,0xc6948311cc94040e52c32c0c31,0xd61cce4148a584031243340d10,0xd7040838c4a4948c59860c0d11,0xd6250e51cc52040312c32c0d30,0xd70c483a9252040c5986040d41,0xd6148e329684840311c31c0d50,0xd7148101cc940c4c5a85ec0f01,0xd7040520c4c59cc94285ec0f10,0xe6ad4941cc520c4103061810cc,0xe6b16a4a0e3118a10106281544,0x8729a100c473312522c5881704,0x87040a6b12520c4732c5881d40,0x97358b51cc520c4102050c1f00,0xe41cc520c4a6b12102c5882017,0xe4948101ccd60c4b52050c2033,0xd70c41020ec598aa4906282055,0xe414873312100c4a6ac5882071,0xd7148101ccb50c4943061820cc,0xe6250b50c4101cc52340dc300c,0xb41cc5229c3125a10301f43044,0xc50c4522dc102507334330304c,0xe62d4941cc520c410340dc30c0,0xc514831250732dc103433030c4]),
(0x28b21048121bc01016e4484,[0x66a54242c83],[0xc2146a424ed708cb08007814a0]),
(0xb1d3e0fc20f38000001df8,[0x62521a103127,0x221a9276010d,0x62534e162120],[]),
(0x60e1300e020ff8000e39df8,[0x862ad2763500,0xa431c095b50c,0xa6200e86256d,0xc4021853b569],[0xe4a0c521da3130205a85200149,0xe6b16a3a50520c410186140e00,0xe5250730c4522c206345541109,0xe61dab5250520c4101822c21c0]),
(0x603d802402e0f08f007bfc0,[0x441b54102d88,0x440b10302daa],[]),
(0x601d601c04c01878f039df8,[0x411a9680312d,0x411ad4863520,0x43081096a96c,0x221a5a04314b],[0xe524e2434c428c2062c59400a9,0xe4248669caa0806262c5b402a1,0xe4a0c469c202a86262c5b40489,0xe6b16a4a0e61882029062408a1,0xe4a8c8188203b0a45b45580c09,0xe63564315075244100c1140c18,0xe6354b4a062398202906241089,0xe52506188ec080a45b45581221,0xe6b08b3154941c4100c1141260,0xe4a8c8188203b0a45b45341809,0xe52506188ec080a45b45341821,0xe6216d524833144101c2282380,0xe431ab524c520c4101c2282580]),
(0x2c1d31e1c600c0c071c1df8,[0x430a14c5a407,0x6113168500e9,0x43605074816a,0x236010249d6a],[0xe6b1673148312921020644040b,0xe6b16941cc520c4102866018c0,0xe6b1620a928398a418069024c0,0xe5b54732502080a41b022c28c0]),
(0x68611807010e87f80039df8,[0xa4500c762d0d,0x1806a48a19562],[0xe6b16a4a0e62902018862c00a9,0xe6b16a4a0e6188202906300221,0xe524ec2910d188c102c5d00223,0xe4a0c4188ed614205a85b00229,0xe524ec2910d1882032c5c80321,0xe4a0c4189a72b02052c5b00429,0xa594ed7218620c410245c40720,0xe6b16a4a0e6188202906340821,0xe6b1053112b080e31286240823,0xe6b16a4a0e6290201886380829,0xe6b16a4a0e61882029063c0a21,0xe6b16a4a062398202906400c09,0xe6b16a4a0e6188202906480c21,0xe4a8cb63462290203a05580d01,0xe6b16a491073144100c64c0f00,0xe41cc92906252c206345741089,0xe6b16a4a0c520c4101c6501098,0xe6b16a4a0e61882029065410a1,0xe6b1053112a080623ac6241121,0xe6b16a4a0e6188202906581221,0xe6b16a4a0e620c4101465c1320,0xe41cc92906252c2063453c1809,0xe5250b61c833144103454c1b00,0xe22dac525073144100c23c2460]),
(0x19e27830c30180070e39df8,[0xe6281095118b,0x14b034c519c82,0xa43814b499a8],[0xe6b0625a9283982029066400a9,0xe6b16a4a0a4188203986680281,0xe6b16a4a0a4188e101866c0283,0xe6b16a4a062398202906700289,0xe6b16a4a0e61882029067402a1,0xe6b0e62916a188204a06780621,0xe6b0e62916a1892102067c0623,0xe6b0a41896a4a0203986800629,0xe6b128398a4188205a86840661,0xe6b128398a4188205a86880861,0xe6b0a45a9281882039868c08a1,0xe5b1a941cc520c410283540a60,0xe6b16a4a0a4188203986940a81,0xe520e62912c080626ac6440e21,0xb6b88331507524410304e80e60,0x97308352cc541c4103464c1098,0xe6b14b498a4188203a066c1281,0xe634a4188e65a0204a85881609,0xe6918b525073144100c6981618,0xe6b14941cc520c4102c6e43018,0xe6b14941cc520c4102c71c3180]),
(0x581e1830c3018078f039df8,[0x430a56d62808,0x221b5895010b,0x14b034e519882,0x430b5895a00a],[0xe434e62912b081831286200823,0xe6b0a45a8624a0203986a01089,0xe6b107314835a8410246b81188,0xe428a4188204b0e65b45881609,0xe5b50752483314410302283180]),
(0x60e13028040f38c00e39df8,[0xc5200e86b169,0x862ad874810d],[0xe6b0e521963128204a06480849,0xd52d8e49cc2080a41a06600ac0,0xe5250730c4522c206345381809,0xe69d8b5250520c4101869c2500]),
(0xe3d7c1f841e0000007bfc0,[0x43225a143140,0x831352162140,0x440b52a62003],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_6 : OK 14 L15 (d14_0_6.map (fun x => x.1)) := bat_ok (by decide) d14_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x4f0201e1c78038380e39df8,[],[0xe6b16522923120203986a40049,0xe6b16522923120e10186a8004b,0xe6b16522928188203986ac0059,0xe6b16522928188e10186b0005b,0xb635ca4948101c624186a40109,0xb635ca4948101d031186ac010b,0xb635ca49487080624186a80119,0xb635ca49487081031186b0011b,0xe6b16a4a0e3118202906b40149,0xe6b16a4a0e3118a10106bc014b,0xb635c83a925080623106bc0159,0xe5a90c69cc2080a41a41340507,0xe6b16a49483120203986c00509,0xe6b16a49483120e10186c4050b,0x64a1a758c4a290206386040519,0xe6b16522923120203986c80849,0xe6b16522923120e10186cc084b,0xe6b16522928188203986d00859,0xe6b168398a41a8410246d408c8,0xe629283906d3144102c52408d8,0xb635c9514810186241c6ac0909,0xb635c9514810190311c6a4090b,0xe6b16a49488188203986d80919,0xe6b16a4a0e3118202906dc0949,0xe6b16a498a41a04101c6e009c8,0xd72d0629d82080835243280b41,0xe6b0eb5250520c410186e80bc0,0xe6b165225431202031c6ac1049,0xb635c52292101d031186d8104b,0xe6b165225481882031c6a41059,0xb635ca4948101c624186c81109,0xb635ca4948101d031186d0110b,0xb635ca49487080624186cc1119,0xb635c83a921014623106dc1149,0x85b9a7618a41a84102432811c8,0xb635c62a0e2080835246d41301,0x9531c41a0e2081a62ac5241303,0xb635c62a9220808341c6e01341,0x7635c942d42080a41986e813c0,0xe6b168398a2080835246ec1401,0xe6b168398a2081441a46f01403,0xe6b16941cc520c410286f41407,0xc6adc311cc1024a442867c1409,0xe6b16731483129210206f8140b,0xc6adc311cc9080a44286781419,0xc6a5c732d42080a41a02101438,0xd629cb41cc2080a41a45681500,0xe5a0e9518a2080836345801501,0x76a9c9418a2081841ac5801503,0xd629cb398a41a0410245641508,0x64a1a758403128a463860c1509,0xd629cb398a820c410245601518,0xe6b16941cc520c410286fc1700,0xc6a54629062081075b830c1701,0xb635c52292101c624186c02049,0xd424c311d6103145238604204b,0xb635c522927080624186c42059,0xe6a5073314520c4102c1342078,0xe6b16a48828398a41807002407,0xe6b16731483128204a07042409,0xe6b1673148312921020708240b,0xb635c521cc9080625207082419,0xb635c20a92520d073007002438,0xe4b58b51cc520c410202102807,0xb635c62a0e41a8410246ec2808,0xe5b58730c45220204a867c2809,0xe5b58730c4522121028678280b,0xb635c62a0ea20c410246f02818,0xb635c521cc9080625206f82819,0xb635c732502080a41a86f42838,0xe531a732d0520c410245682840,0xe531a62ace2080834245642841,0xe531a62ace2081041a45602843,0x742dc62a5441b0410345802848,0xd424c101d652306253860c2849,0xe534e62a50c20c4102c5802858,0xb635c732502080a41a86fc28c0,0xa4b584198a83ac4103830c28c8]),
(0x1c3dfc3f800000001e7bfc0,[0x620914b6a40c],[0xe52441020e66948362c6900711]),
(0x3e03e00380e00f0f1e7bfc0,[],[0xa4a0e62b8836882062c70c0091,0xb52507338a468c410307100093,0xa4a0e62b8836b04102c7140097,0xa4a0e62b9a41882062c71800b1,0xb52507339a520c4103072000b3,0x83a92d20cc57082062c7180191,0x942d4d290e670c410307200193,0xa4a0ee315a4188205b070c01b1,0x73394520d28588206345840411,0xa4b9a208107618a41ac7300413,0x7329c520d286b04102c5840417,0x94394520da73082062c6fc0431,0x41b162081aa4a0e62b86e40433,0x83b9262b483608205a85240491,0x5229a31302059cc94385ec0493,0x62b9a41a968388204b054804b1,0x83b96a20cc5688204b06d40591,0x83adc62914960c410341480790,0xb51cc943441014837302340c81,0x41a0e62b4410316a4b83000c83,0x73250c5a841014836b86e80d81,0x62b9ac5a92838c410102200f80,0xe51cc942ca4188206345841081,0xe6a9283b041018a41ac7301083,0xa71cc9434a41b04102c5841087,0xe4a0e41b0c5688205a85241091,0xa6948102c6261cc94385ec1093,0xe5a0e62b544188204b06d410b1,0xb720ea4b0c520c4103414810f0,0xe5250d398a41882062c6fc1181,0xc5906d52441020e62b86e41183,0xe698ab41c83508204b05481191,0xe6b1662910750c410247401410,0x95390520ce65882063457c1411,0xa7356208107490662b033c1413,0xd731262914838c4102c7401430,0x85b52208187314835385681431,0xc5b9a83a8c520c410247401480,0xe4254732ca41882063457c1481,0xd5a9c83a441010662b033c1483,0xb6a907330a448c4103835c1490,0xd638e62ac83508204a06501491,0xb6a9073312520c4103835814b0,0xc4b5ca41cc520c4102c7401580,0xd4a16c39841014835385681581,0xa42da9290e660c410383581590,0x732d4208128694837302343011,0x839062080c56b16a4b83003013,0x941cc20818b514836b86e83031,0xe698a941d8b50c410102203070]),
(0x1ce2c1e1c180c0c00e39df8,[0xa62354b3a408,0x1495802330985,0xc522d0d49c0a,0x1490ad8228c04],[0xe63567304052206252458c0709,0xe6b168398a2080835247801401,0xe4b5441a0e2081662b07641403,0xe6b16731483128204a07841409,0xe6ad473250520c410302443400,0xb6a928398a2080837302303401]),
(0x71c71c1f87e3f3871c0000,[0x221912732145,0xe84a8615888c,0x2219cc4495a8,0x1074858a12da3],[0x941483399cb530410346e8004f,0x20b9ac5a928398a418072401c7,0xa4a0ee104062b48362c7280209,0xa4a0ee104062b5841ac72c020b,0xa4a0eb1040d3148363872c0219,0xa4a0eb1040d315841b8728021b,0xa498ad20d883b84102c7280248,0x941cce291a3130205a87340249,0xa4a0ee315ac20c4102c7380258,0x941cce291ac188205a873c0259,0xa498ad610683b84102c72c02c8,0xa4a0ee698ac20c4102c74402d8,0x942d4c1040520ce67346e803c1,0xa4b083104083b8c56ac7380609,0xa4b083104083b9a62ac744060b,0xa4b9071040d3148362c7480619,0xa4b4c520d883ac4103872c0648,0x94306208167338a46a873c0649,0xa4b4c520d8e41c4102c7480658,0xa4b4c5610683ac4103872806c8,0xb720e61040520d496347001039,0xb708204a18520ce65346f41041,0xe694834a1820816732874c1043,0xe694834a18732c410287501048,0xb70820315241a9076346f01049,0xd714834a14b398410307501058,0xb708203152a20d076346ec1059,0xe5148362502080e65b474c10c1,0xb688206250520d473386f410c3,0xe694836250732c4102875410c8,0xe68820620e62ac8352475810c9,0xe694836250b3984102875c10d8,0xe69ccb1040520d286287501201,0xe69ccb1040520d894287541203,0xe6a0ec104062ac835247601209,0xe6a0ec104062ad441a4764120b,0xe6a0ec1040b314835247681219,0xb7106a41d82080c54b46f01241,0xe698ab20d42081883a47581243,0xe698ab20d483b0410247601248,0xe69ccc29163128204a076c1249,0xe6a0ec3156a20c410247701258,0xe698ab510683b04102476412c8,0xd72ce61040520d285307501601,0xe6ace61040520d8942875c1603,0xe6a883104083b0c55a47701609,0xb7288341d82080c54b46ec1641,0xe6acc520d483b0410247681648,0xb7148352588398410347001e40,0xe6b16a1882941cc52007743038,0xb5250e29067334410307783208,0xb5250e2906d3984103077c3218,0xb534e610409438a41b077c3608,0xe6a5073148c5a8620807743e00]),
(0x107c9e1c3f000078f039c00,[0x430b4ab49008,0x2250c8548168],[]),
(0x2963600018b783547100c26,[0x1a521cca08062,0x1a53906a080c2,0xe52358a10061],[0xd4b0eb418410394520c3c002c1,0xd4b0eb321ca0082520c3c00309,0x6104eb4352c0394520c3c03201])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_7 : OK 14 L15 (d14_0_7.map (fun x => x.1)) := bat_ok (by decide) d14_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x289b3008425dc0115ab4201,[0x1a35100231521,0xc3510020b12d,0x1535651b1c6],[]),
(0x107d981c3b001878f039c00,[0x430a4ad51008,0x221b56548088,0x6112d2a2a004,0x43684a440169],[]),
(0x289b3008425dc0111ab4601,[0x1a32082a480a6,0x623358a200a9,0x62698aa48184],[0xe6b16a4a0e6290620807880249,0x9028cc708eb220a11b447c0268,0x5005a71248b1998a4383c4060a,0x912d81710ca414033b43a40704,0x40284c6a4a35a0e133838c0905,0x11a16021dc9634462a87880a60,0x9521a7114861ad800b83c41620]),
(0x28cc43c863e1c0001e7b300,[0xc56344a38408,0x2252ccc21403,0xc56204068527,0xa66050753522,0x4150cc52312b,0x41510c059523],[0xa62dc46a50101cc311445c0a44,0xe6b16a0a507314831007941e00]),
(0x219d81f003c0181f3ec6000,[0x620acea29804,0x611018432caa,0x43094cc21c0b],[]),
(0x28c330082261c0082760f1e,[0x41015676b98a,0x1c059c6811121,0x1a05184518524,0x4101d454b58e,0x22015c762d2a,0x4101da56292b,0x220398769569,0x22394095b9ac,0x2229da9601ca,0x41015676b989,0xb71c8808d82,0xa6984518584,0x4102d27515cc,0x223956c4814e,0x4129d4c4816d],[0xe6b16a4a0e62906100878c0170,0xe6b16a4a0e62906100879001b0,0xd7314b498a83906100878c01d0,0xd7314b498a83906100879001e0,0xb525cd620e628c8100878c0870,0xb525cd620e628c8100879008b0,0xa5a5ae618a838c8100878c08d0,0xa5a5ae618a838c8100879008e0,0xe6b16a0a507314831007a80e08,0xb505cd62507310a31007a83104]),
(0x290f6000a0b798474705020,[0x226a88701583,0x226a80619187,0x223a88d194c0,0x22680862a987],[]),
(0x28c330082261c0092468f54,[0x815a9c3621a0,0x241a90b6b980],[0xe6b16a4a0e62906110078c00ac,0x3719420b4e45952c0203e40614,0xc3940d5b84920c264283980891,0x609aa425c75986121448c08a8,0x26388b335213814828c4700a12,0xa120ae330674ac0d0904a40a28,0x17358b52507314831007980a30,0xc4080e1a8cd484a75904a41203,0x96b88b40543309872807981212,0xd7314b488c83948100c4701230,0x86346a3b9212896620078c2403,0x91306a70101591a731448c3003,0x95806c234a6128ee0a03983018]),
(0x28c330082261c0092760f16,[0x2201d455b58e,0x45046d599cc,0xb2398142843,0xa0b5642b062,0xe59c6811121,0x1a05146611121,0xc09c8b2a902,0x805b0680b8ca,0x4530660b50b,0x152ca2234ec,0x205b9443b1a2],[0xe6b16a4a0e62906208079c060c,0x8728c20b4e95948c00c4040614,0xe428460a56d3948c00c4040644,0xe6b16a4a0e6290620807a00702,0xe6b16a4a0e6290620807a40704,0xd5200c125c758cc129048c0870,0xe6b16a4a0e6290620807ac08b0,0xa6a18011d6970cc129048c08d0,0xd7314b498a8390620807ac08e0,0xa121876946e4ac260104cc0a28,0x2520ec6b9251ac260104cc0c88,0xe6b16a4a0e6290620807b01209,0xd7314b498a8390620807b02409,0xe6b16a4a0e6290620807b83003,0xe6b16a4a0e6290620807bc3009,0xe6b16a4a0e6290620807c4300c,0x342c206a544338a76084743102]),
(0x28c330082261c0090760f54,[0x2b039443b062,0x830394d4182b,0x140235611b046,0x1c00886d3912b,0x45a14c704c3,0x45196c68503,0x2b0104c19d4e,0x60238cd0a92b],[0xe6b16a4a0e62906110079000ac,0x35110663822594076a43e40702,0xd5390c310ab104e01a43940704,0x7615a05a48e10c264283980861,0xb525cd620e628c820047ac08a8,0xa120ae30d89381ab0904980a12,0x24acae331470a00d20c4780a28,0x569d621a1893380a0904c00c88,0xe0b58b52507314831007b40cc0,0xe6b16a48507314831007c01203,0xe6b16a4a0e6290620807c81212,0x76344a43925185660104c42184,0xe6b16a4a0e23148100c46c24c0,0xe58c0c1352a314274104883003,0x64848e2b1471010d1ac7c83102,0xe6858b52507314831007d03104]),
(0x1fcfc1f87e00f0f1e00000,[0x62090c76140b,0x4408dac32c07,0xa63804350489],[]),
(0x28c330082263c1082560b1e,[0x121038ad41847,0x100724830acc7,0xe42d2720443,0x668c292150a,0xd3282522443,0x20b58549d4e,0x90b50e29c62,0x1200b8cd11467],[0xe6b0e51ad0a309202047a00154,0xe6b16a4a0e6290620807cc01a1,0xe6b16a4a0e62906200479c01a4,0xd4b0eb2a0ce1048a00c3e40254,0x96b1672b8483048a00c3e40454,0x8728c2034e95948c08c3840614,0xe428460256d3948c08c3840644,0xe6b16a4a0e6290620807d40831,0xb524e52390d308201b07b808a1,0xb525cd620e628c820047c408a8,0xd7314b498a8390620807d408c1,0xe6b16a4a0e6290620807dc1029,0xc3b5424146e485660104b81124,0xd7314b498a8390620807dc2089,0x76344a43925185660104b82184,0xe6b16a4a0e6290620807e43009,0xe6b16a4a0e6290620807e8300c,0x6105a9020ee590aa60c3c43018,0x23052d03968390aa60c3c43048,0xe6858b52507314831007ec3104]),
(0x10fd31f9c000c7c771c0000,[0xa4598624840a,0x615950231c04],[]),
(0x29336000989f134c7980c00,[0x8369cca10181,0x2269dc021503,0x51388d48cc1,0x4103865491a8,0x8301ccd09542,0x643a82d3080c,0x833b58a100c1],[0xe6b16a4a0e6290610087d80134,0xb524e67204100da523046c0905,0xb524a6431cd2040311c3b01450,0xe6b16a4a0e628c410107fc2620,0x9428ac21ccb70c410347a83220]),
(0x288f30084257841056bd220,[0x41694ca01183,0x223358a480a4,0x22698aa20189,0x22698602258a,0x225358520066],[0x51ac4c690c7721210283840099,0xe6b16a4a0e6290620807e00185,0xd4b0eb2a0c2090607283c00189,0x9028cc708eb221a508c47c01a1,0xc239621a0e9098ad0284a008a1,0xe6b16a0a507314831007f00e10,0xe6b16a4a0e6290610087f41608,0xe6b16a4a0e6290610087f81610,0xc735265a0e520c410283ac1620,0xe6b16a4a0e6290610088003208,0xe6b16a4a0e6290610088043210]),
(0x10ff01d9c180c7c771c0000,[0xa622c6250029,0x620b0cb39408,0xa432daa1a402],[]),
(0x660082d307061024b03ed20,[0x412298971500,0x416246820145,0x414a8a4431c0,0x5230eb139a1,0x2250c880258e],[0xe6b16a4a0e62906100879802e0,0xe6ad8a39928290610087b403c0,0xd41d2a5b066700a11107ac0c05,0xe3112b53067689010144a82224,0xa4b9ac01cc51904b0a07c82405])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_8 : OK 14 L15 (d14_0_8.map (fun x => x.1)) := bat_ok (by decide) d14_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x28c330082a63c1082560b15,[0x64021a67282b,0x29019c869c65,0xe424830ada7,0x66912151503,0x10071c8b08d89,0x1a03292518444,0x60735640a149,0x36b94409969,0x1418e91b8a4,0x20320a9234e3],[0x510a9621c75b4620983980245,0xa0112561d68734620983980415,0x16a0e952d83338052087ac0831,0xb503590c9515c713047408a8,0x4714c90b1471200d58c7c808b0,0xd0a12750ccb638052087ac08c1,0xe2152609c4c5200d58c7c808e0,0xd29d28508cb638030904bc0a28,0x569d0952d82338030904bc0c88,0x258ccc73525428270104bc1112,0xb19586704ed4a8880087ac1206,0xb10d867150d4a8270104bc2142,0x3594cc735213a8880087ac2406,0x449cca281011ac4d7304743102,0xc3b542410ce4856500c7c83202,0x76344a439243056500c7c83402]),
(0x2933600098bf835c5904c00,[0x4569dc120103,0x676814411581,0xa71802253504,0x8d28c0a09cc2,0x22281a471c68,0x1a322847004a6,0xa13b502201c3,0xe428c0a0b582,0x4101dc8224a3,0x410350e1a4a4,0x643b58a080c5],[0xe6b16a4a0e628c410107f002d0,0x83996a4b9ac28c410107f03210]),
(0x2983600058c78324b0261e0,[0x220208e33523,0x41021a671c69,0x80684a71292e,0xe488a442da1,0xd3a82620865,0x9720ab11181,0x416b8e419920,0x417100d48ce8,0x80735650a542,0x46b94509d62,0xe0688a432921],[0xe6b16a4a0e6290610087a80158,0xc5a9cd4a0e6214610087d00960,0xb629ae39928214610087d009c0,0xb1a5a829dca608c10107b41604,0x35a50d728a7608c10107b42604,0xc5a9cd4a0e6214610087ec3018,0x71892e6a14b299810104183030,0x3389c952da8299810104183090,0xc4354329dc912cc10107c03204,0x86346a724a712cc10107c03404]),
(0x298320c842c18310b026d26,[0x412b1cb01107,0x22724a402ce8,0x412256e39500,0x415b085038e8,0xa401dc26ac2a],[0xe6b16a49cc520c404047c80161,0x96b88b42866130e101479801e0,0x9099477090c68d650103e40429,0xb525cd61cc5190404047c80861,0x45a12d72866608e101479808e0,0xa3b9213090c1b5650103e42031]),
(0x288f3008420fc410569d220,[0x41694ca19180,0x223358a200a9,0x415148d61803,0x41698aa48184,0x225358520066,0x220286d324a4,0x91b84d38488,0x22698602258a],[0xe6b1072ad24504c31007fc0894,0x73156a4a1cd6104100c7f43208,0xe6b16a4a0e6290610088083210]),
(0x288f3008424f841056bc220,[0x416a86622580,0x413286c200ad,0x1a110c8602925,0x413286d224a0,0x2268d4601189,0x411b5854a806],[]),
(0x28c330084261c007303b1d8,[0x411a14c02cce,0x625a9c1621a0,0x225186c6ad00,0x4162163029c6,0x411a90c6acc0,0x225b988500c3],[]),
(0x28c330084261c007391b0d8,[0x415196c00d0d,0x226206b329c0,0x4158c0e621aa,0x3688aa71181],[]),
(0x2963600038bf87587101c00,[0x430a0a771009,0x620b8ad41009,0xad00544118e3,0x61100e54b48e],[0xe634e53296920c410204642680]),
(0x28c330082243c00a2859ae2,[0x44029c1621ab,0x8103502331ca,0x24018485398d,0x810184d4394c,0x4402c2e6350a,0x82021415b58e,0x18021968088ea,0x100231cb308e1,0x1402196c688a1],[0xe6b16a4a0e62906208080c01a1,0xd730c81a8ab3912110080c0606,0xe6b16a4a0e62906208081008e0,0x17358b52507314831008140a30,0xe0b4e922ccc415421808140cc0,0xd730c81a8ab391211008100e10,0xe6b02b52507314831008181121,0xe3a9a54082c3012359080c1206,0xd73068128cb395200904801230,0x772982494cd0810b19080c2181,0xd730e922cc1415421808182406,0xe6b16a4a0e33144101048024c0,0x54896e32981400e36908103006,0x92882a3b90b600cd1908103101]),
(0x29336000983f934c5980c00,[0x412b88d48c08,0x833b58a100c1,0x8369cca10181,0x22291006a4e3,0x83694e23002a,0x6d2154131c40,0xa20b88d48c08,0x4503861411a9],[]),
(0x28c330082263c10a2851aa3,[0xc1020a9634e4,0x44304b33941,0x80b98449847,0x1c042d2720462,0x70b1c82a566,0x18022826120ab,0x60948c4a147],[0xe5b4a662067500440a43b403a0,0xd730c81a8ab3912100880c0454,0xa6b96430985424e100c42c0780,0x1409253ad40339a460c3c40892,0x542d213094c3b9a400c4040982,0xa120ae330674ada10104b40a28,0xc0a4ee50ccd101682144880c50,0xe0b58b525073148310081c0cc0,0xe6b16a4a0e6290620808200e10,0xe6b16a4a0e6290620808241029,0xe6b16a4a0e6290620808281228,0xe6b16a4a0e62906208082c2089,0xe6b16a4a0e33144101048424c0,0xe4b0251ac8031da24287b83009,0xe6b16a4a0e629062080830300a,0xe6b16a4a0e6290620808343101]),
(0x2933600098bf134c7900c00,[0x6469cca10185,0x643954d100c1,0x25101a349c8e,0x833b58a080c2,0x6429ccd08142,0x2269dc021503],[0xe6b16a4a0e6290610088380134,0xb524e67204100da52304700905,0xb524a6431cd2040311c3b01450,0xe6b16a4a0e628c410108742620,0x83996a4b9ac20c410147fc3220]),
(0x28c330081a61c00c2661f18,[0x163039840a902,0x410246e2ada7,0x220356e29c6a,0x220292d1b8ab,0xe5a04720523,0x41695c9180ea,0x1401b58412cc1,0x41695ca48ce0],[0x609aa425c75988508c48c0851,0xd4b10e51ccb104650103e40905,0xe6b16a4a0e62906208083c0a11,0xe6b16a4a0e6290620808400c41,0xb2206e3b4c9530410147b40c50,0xe0b58b52507314831008440cc0,0xe6b16a4a0e6290610088480e10,0x952cae4358621c4100c8141128,0xe6b16a4a0273148310084c120c,0xe6b16a4a0e6290610088542188,0xe6b16a4a0e33144101049024c0,0xb224ae334e85306100881c300c,0x7488ae329834348102c7c03108,0xe6b16a4a0e6290610088583180]),
(0x28c330082a61c00a2a59ea0,[0x820290b6b981,0x61038ad5a922,0x1a102923138a4,0xb1206e604e4,0x4131aa404cb,0x600a56e288ed,0x2d00c822a9c9,0xe10d0b090ed,0x162039840a903,0x140135841acc1,0x8258141439ac],[0xc3940d5b8444a1430983980093,0xe6b16a4a0e6290620048100454,0xd5390c49482580e30983980903,0xe6b16a4a0e6290620808500a14,0xe2146a424e6635601048100c44,0xe2146a424e6635611008500e10,0xa5a5ae614c740c8010481010a8,0xa1a08e2b0c74ada20048101128,0xe6b16a4a0e6290620808601228,0xa5a5ae614c740c811008502188,0xa1a08e2b0c74ada20808602444,0xa1a08e2b0c74ada20808503180])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_9 : OK 14 L15 (d14_0_9.map (fun x => x.1)) := bat_ok (by decide) d14_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x28c330080a61c10a2851ae2,[0x2e400824ada7,0x1622394043061,0x805b028538c2,0x80acc772584,0x1c041c4b09069,0x82581c1621aa],[0xe6b16a4a0e62902310085c00a9,0xa1916e608c5424e10344480780,0x26388b33521381051a84700854,0x625a6591c8388232a84700870,0xe6b16a4a0e62902300883c08a8,0xe6b16a4a0e62906200485008e0,0x469d0952d832b8c01048500c44,0xa0a08e2b0c74ada31008580cc0,0xe6b16a4a0e6290620808641029,0xe6b16a4a02731483100868120a,0xe6b16a4a0e62906208086c1228,0x469d0952d812b8c218085c2406,0x469d0952d812b8c018883c2444,0x469d0952d832b8c11008643006,0xe29c2d13166221230283cc3018,0x56850952d84338e21808683101,0x469d0952d832b8c110086c3104]),
(0x660082d307061428287de00,[0x41610a3025c8,0x221912c0150e,0x224b14818085,0x56256d10ce1,0x6c289604b481],[0xd62d4941cc52086e00483c0151,0xe6b16a4a0e62906100881408a8,0xe6b16a4a0e628c4101079810a8,0xb3158e6a48851c4100c8541888,0x9604a3591063b4407287ac2051]),
(0x28c330080a63c00a2859aa2,[0x820290b0b98d,0xa10c2d610ab,0x1a0098444b945,0x801058852ccd,0x80130285b8ca,0x16912651502,0xd0a92521862],[0x4080a35984a635c83a43940093,0xe6b16a4a0e62902310087000a9,0xd21d2850cab638c010482001a1,0x3719420b4e4595804a03e40611,0xe29c2d1316a30c880243e40892,0xe6b16a4a0e62902300884008a8,0xe2146a424e66356008881008e0,0x469d0952d832b8c00888500a14,0xd29d28508cb6386009049c0a28,0x1598ac73524428e21808540a30,0xe6b16a4a0e6290620808801206,0xd21d28504ab638c21808481214,0xe6b16a4a0e6290620808842181,0xb20d09530a1689c73008082406,0x7601c5309241850b5344c03006,0xe6858b52507314831008883101,0xe6b16a4a0e62906208088c3104]),
(0x289b30084a5dc0101ab4601,[0x6d2082a300a9,0x433358a480a4,0x1a32044a018a9,0x6a1148d0182c,0x1a3110aa48026],[0xe6b16a4a0e6290620808780249,0xc239621a0e9099a05144a00268,0xe6b16a4a0e62906208087c0611,0xe018ec22502095435b44700641,0x40284c6a4a35a0e133838c0905,0xe6b16a4a0e6290620808901092,0x2520c74948d600235b83a81620,0x34b14672c48280276908203012]),
(0x28c330482261c10a2851aa3,[0x28031c732564,0xe102568331c5,0x8060828519cb,0x1c041c4b49061,0x18022826120ab,0x2802cc72258e,0x160608e8505c4,0xc00948c4a147],[0xe3a9a54082c3012322c80c0454,0xe22806430676aca20a43cc0780,0xc4080e1a8cd484eb2144a40854,0x82286931c0b104ad6383c40982,0xa120ae330674ada10104b00a28,0xe6b16a4a0e6290620048800c44,0x4714c95a9833b5010088840e10,0x540827180893398b6a84c010a8,0xe3a8054082c32d232348101128,0xa380895b02870c462b448c11a0,0x2394083048c1ad2e5344bc1228,0xc2b90952c81680c710c8602444,0x5400271a9a64b1cb2084c43108,0x932dc429c6c521a10088643180]),
(0x298320c842c1831450652c6,[0x2202568331c7,0x41020c9710eb,0xe4046b11489,0x1005944c704e3,0x41031c83a566,0x414a08e30167,0x16060c28289ca,0xc59428188ea],[0xe6b16a4a0c7190410147c001d0,0xe429a6389852246102c7900628,0xe6b16a4a0e628c8100884c08d0,0x64ad4238d88734a10104180984,0xe6b16a4a0e6290610088680a28,0x5718ea62c886a44100c8880e20,0x97304b68caa410e101880810d0,0x952cad430c43b84100c8181150,0xa338482b5271b08102c78c11c0,0x9429a43958b3384100c8702190,0xe6b16a4a02731483100894240c,0x7508ae32c686a4810307d03110,0x932dc429d8a4344100c85c3180]),
(0x298320c842c183142865e18,[0x412b1cb38d00,0x415a0ac00cee,0x6b2b9400b082,0x226206b395c0,0x22720ab48d80,0x2271c654ad88],[0x96b88b4286611ca103079808a8,0x24b14672d0720ca10344a808e0,0xd21d285156c7184100c8480c88,0xb2206e3992a634410147d00ca0,0xa1a08e298e95b44060488c1051,0x468109530657182b11c86c3101]),
(0x28c330482261c10a2851ea8,[0x1620102e60d0a,0xe102d23615c8,0x30b8a911dab,0xe4092121c6b,0x8590ec704c2,0x11aca71258e,0x180590e8504c2,0x1600b06243947,0x1606054241067],[0xe6b16a49d05308610107c801a8,0xa1a0076902e4acac30888c0215,0xe6b16a4a0e6290620048280606,0xb435463804928d840b87ac0614,0x830c052384d525875848280851,0x1625a3589c7418a40284bc0870,0xe6b16a4a0e62906200486008e0,0x4b0251ac8831da25387ac0a11,0xe6b16a4a0e62906200486c0a14,0x4714c95a9833b50100888c0e10,0x2394083048c1ad2e6a84bc1206,0x76344a424062156170c83c20a8,0x9429a43942c599c010c8402188,0x830c052384d525875848603006,0x728c061382d525885907c83108,0x932dc429c2c521a010c83c3180]),
(0x660084d307060c30989bf00,[0x41624a820143,0x644b0ed10161,0x22024aa23903,0x646256d100e1,0x414b148180a4,0x83030eb0b9a2,0x41031451b904,0x8302567139a1],[0x17358b52507314831008981980,0xe6b16a4a0e628c410108a02920]),
(0x28c330082263c10a2d41a23,[0x46184a42da1,0x1c03a44342da1,0x56a443328e1,0x1a02a82612483,0xc22c28518e2,0x77204b08d89,0x2530655b4e4,0x204a1a63948e],[0xe6b16a49d053046400879c0056,0xe6b0e51ad0a3052020879c0151,0xe6b0e51a166501222047a401a4,0xd4b0eb299027288100c39402a4,0xe634a6591275204008c3940384,0xc538e9320036aca22047a403a0,0x96b167289c64288100c39404a4,0xc734c559d444a04008c3940524,0xa6392730da802ca22047a405a0,0xc5390329c096acc41047a40624,0xa638682a5a702cc41047a40684,0xe6b10649d65500641047a40704,0xd5388b31502624e100c3940720,0xa6b96430985424e100c3940780,0x4916e2a98d08ce83087e4080b,0x16a0e952d83338a020879c0831,0xb524e5221c6680221b07bc0851,0xb5250609dc5680831307bc0852,0xd0a12750ccb638a020879c08c1,0x16a16329d893394400879c0a12,0xd0a06b2a4c76394400879c0c42,0xc224ee5140d185683087e41013,0xc338e952c236a0a020879c1029,0xc3396329c296a14400879c120a,0x4625c753465005683087e42043,0x66392750dab0a0a020879c2089,0x66386b2a5a70a14400879c240a,0x83056a49dc56b06400879c3006,0xe680e522166524221b07bc3009,0xe6810609d65524831307bc300a,0x8304e51adca6b12020879c3101]),
(0x28c330082a61c00a2d49a61,[0x202350e32d2a,0x21a8eb2b98d,0x45a14c708c1,0x1602394243061,0xa2356233061,0x1c00906d5a448,0x3695c9104ea,0xd0906e52446,0x800b56e52046,0x45196c68901,0x258d8a710a7,0x21b56e51c85,0x250d8b690e5,0x25b9443b1a3,0x40535642b1c3,0x1721a958cc4,0x20699c920d0a,0x36a9c12a562,0x607092d584a7,0x372da112547,0x1c0588243a1a3,0xa68c8129962,0xe5a06708924,0x1a05186520921],[0xe6b16a4a0e62906208089c0605,0xb5250609dc5680836087bc0606,0xb525060b8ed28d802087bc0609,0xa19d88684ae4acc02087bc1205,0xc4354339429719640087bc120a,0x351d0c6b9212acc02087bc2405,0x86346a3a5c5099640087bc240a,0x83056a49dc56b0640087bc3006,0x83056a4b8ed2900c1887bc3009,0xb525cd61d0530c8110089c300a])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_10 : OK 14 L15 (d14_0_10.map (fun x => x.1)) := bat_ok (by decide) d14_0_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x288f30006257c0045e9c300,[0x226a92601183,0x22518ac2012d,0x224948d0194c,0x412292d198a0],[]),
(0x318260d087000f30989bf00,[0x641256c704e0,0x41231c958d00,0x644b02203967,0x8359c4c0052d,0x22700642a568,0x226246442dc0,0x6472d2268587],[0xe29969520ed6040311084409c0]),
(0x28c211084249c003191a1d8,[0x22531ab18106,0x226290b181a6],[0xb6b88649587520610080801490]),
(0x288f30086257841056bd200,[0x41694ca01183,0x4120d4d018a9,0x1a222861324a0,0x225148d0186c,0x4d20d41498a0,0x413358a200a9],[0x11a16021dc96354231478801a1,0x73156a4a1cd6104100c8081608,0x73156a4a1cd6104100c8043208]),
(0x28d331084261c003311a0de,[0x1801acca41447,0x1005846c11cce,0xb4386713081,0xa618412ada3,0x6534650b122,0x2202cca4358e,0x3298e95110c],[0xe6b16a4a0e6290610088a40134,0xe6b16a49d0530c011107b801a1,0xe6b16a4a0e6290610088a801a4,0xd7314b498a8390610088a401c4,0xe6b10622cea2a4610088a4021c,0xd730c8228ab3a4610088a4044c,0xe6b0e51ad0a324011107b80609,0xe6b10622cea2a4610088a8060c,0xd51d20205cc58d051187e40851,0xe6b16a4a0e6290610088ac08a4,0xe6b10622cea2a4610088ac0e04,0x35200c6b9243142b11c8281121,0x3521c42812c3342b11c8281209,0x23012d639683a82520c3b41841,0xe6b16a4a0e6290610088b01850,0xa1a180690ce4942b11c8282181,0xa1a08e2b0c04b42b11c8282409,0x6101a9620ee5a82520c3b42811,0xd7314b498a8390610088b02850]),
(0x118e60d307000f3098833c0,[0x8311c0b0b1a9,0x222300919d0b,0x8312c07625a1,0x222240c3ad03,0x6459c410312d,0x414b0e301168,0x4121d8958103,0x2222567600c3],[]),
(0x28b330081a5fc0105ee40c0,[0x46224011a8ed,0x1a312804324a1,0x8d10c0a304a9,0x462040968cea,0x640b40a488a6,0x226a406228e3,0xc36a8040a582,0x222180950ced],[]),
(0x28c330082a65c2086160755,[0x237356402149,0x801a90b3398d,0x1c1424833ada0,0x232350e52d20,0x10e00ce92082b],[0xe6b16a4a0e6290610087d400ac,0x1718a95b148180e413479c01a4,0x8d6e330ed4888542888c0251,0x4354438ca1309696388640451,0x4254332c4d284e46383c80524,0xb3b5454088930c016388640611,0xe6b16a4a0e6290620808b40641,0xa5a468091a7701822984c81111,0xe6b16a4a0e6290620808bc1124,0x34b167691412a1c60087d4208a,0x7598aa701241b02813479c300a,0x74a9631018d305c54108bc3102,0x732542404642ac0d6383c83402]),
(0x28c330082a6583086168354,[0x1c11a1a958044,0x612350e02d26,0x2e40c49201ab],[0xe6b16a4a0e6290620808b80411,0x8d6e330ed4888552088c0823,0xb3b48600949285037308640829,0x80348a384c3289697308640883,0xd7314b498a8390620048b80c11]),
(0x288f3008621fc410569d200,[0x2220d4d018a9,0x1a222861324a0,0x2d10cc42a920,0x415148d61860,0x4168cc92808a,0x412286d324a0],[0x73156a4a1cd6104100c7f83208]),
(0x288f3008625f841056bc200,[0x4130d4d490a0,0x22698aa48184,0x1a232861224a0,0x22694ca19180,0x415148d0186c,0x22514cd5906c,0x1a220d41498a0,0xc412540184ed],[]),
(0x28c330482265c2096160716,[0x18101c8b2a902,0x1c802c471a424,0x801a9cb6a026,0x229da9619c1],[0xc3b5424146e485602184b800ac,0xc3b4695954e101012184b801a2,0x205ab2a4c3520ee1303700550,0x204ca3a5a35b8a81303700644,0x1224e8508a33396d03079c082a,0xe6b16a4a0e6290620048bc0832,0xb524e52390d308230307b008a2,0xb525060b8ed28c820307b008a8,0xe6b0e51a166509240048bc0a28,0xd7306811147581212984b81013,0xc224ee500a36a1660887e8102a,0xd7314b49067404402984b81209,0x96ace13010a208a37307b03003,0x532c24488e3429a06387b03009,0x9184eb300a45390d13079c300a,0xa2b869611623b4c00a08bc300c,0xc33963280ed491424048bc3102]),
(0x118e60d327081360b006138,[0x22018ab430e3,0x41030eb418a9,0xa06104b704e9,0x3419ca125a1,0x96384828464,0xe032d4d08c82],[0xe6b16a4a0e62904100c7ec0158,0xe6a0c44b0eb128a100c7ec0344,0xa2218d118ab4b8e100c7ec1054,0x45310d2ac464b8e100c7ec2114]),
(0x291f2608028f98204fc01f8,[0x430a9a762406,0x4309cca4818d,0x6209cca4b1a0],[]),
(0x283f2c02021fb040981bfc0,[0x2262464429a0,0x835358200527,0x412300953503,0x412240c6a903,0x830b589008ea],[0xe6b16a4a0e6290610088c00914,0xe6b16a4a0e6290620808c40915,0xe6b16a4a0e628c410108c8091c,0xe6b16a4a0e3118a10108cc0934,0xa5a4e8335c100c452304d0094c,0xe6b16a4a0e6290610088d00954]),
(0x291f2601028f98208f061f8,[0x6269d4149980,0x436a92131d80,0x433a9a1624c0,0x62385aa480cc],[]),
(0x283f1c04021f7080e07bfc0,[0x641292c68028,0x821b58102928,0x83531a102122,0x836a84142580],[]),
(0x283f1c0c031ff000007bfc0,[0x441a541431a0,0x836854240189,0x8312901025ac],[]),
(0x223f1c08031ff000007bfc0,[0x6412541031a8,0x441a921621a0],[]),
(0x22cf431205063073980331e,[0x41320ed61540,0x222a0ed3014c,0x414194d280ec,0x223358701548],[0xe6b16a4a0e6290620808d40055,0xe6b10728c41019645248c00245,0x51890773581019645248d00805,0xa5a5ae3a0c5204031304d00a43,0xe6b1075a921018a41888d00a45])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_11 : OK 14 L15 (d14_0_11.map (fun x => x.1)) := bat_ok (by decide) d14_0_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0x22cf4312050630f0181b31e,[0xc5430e00b562,0x414314033525],[0xe6b16a4a0e6290610088d800d4,0xe6b1275a141010662888d80285,0xe6b1072a881019631248c802c4,0xe6b16a4a0e6290620808e40815,0xe6b16a4a0e3118a10108e80884,0xe6b16a4a0e1018a41888ec0885,0xe6b16a4a0e520c410188f0088c,0xe6b1275a144198a10088ec0894,0xd62d48724e100c452186440903,0xe6b16a29041024c341c8e00905,0xe6b16a4a0e520c410188f40a4c,0x7419ae5a545204031304dc0ac0,0x54116a4b4e3119c10308e80ac4,0xe6b0a259143424c101c8e00c14,0xd62dc75250520c410186440c30,0xd7314b3a0c52040312420012c0,0xe6b16a4a0e6290620808f82015,0xe3b1281944a584043346383011,0xe4a8a469d864040312c6743050,0xe4a9ac29c831040642c6743201,0xe6858b52507314831009083240,0xe6b16a4a0e520c410189103300,0xe6b1275a14100c452189103440,0xe6b16a4a0e520c410189183500]),
(0x22cf4312050630b3806331e,[0x22320ed0154c,0x41320ed60145,0xc5130e00b568,0x224194d600e5,0x41331a828147],[0xe6b16a4a0e6284041888dc0151,0xe6b1075948100c465248cc0341,0xe6b16a4a0e1018a41888e00885,0xe6b16a4a0e3104062908fc0901,0xe6b16a4a0c520c4101c8f00903,0xe6b16a4a0e1018a41889000905,0xe6b16a4a0e6284041889040911,0xe6b16a4a0e62906100890c1094,0xe6b16a4a0e3118a10109141284,0xe4b0c43ad4540c410346243090,0xe4a9ac3a0c31040522c66c3280]),
(0x261f16100700275871381f8,[0x62099095b1a0,0x23120cc6ad20,0x411a40c6ad06],[0xe6b16a4a0e6290201889200c29]),
(0x268f13108447804c389f01e,[0x22498ad4014c,0x413254d600a8,0x22681282998a],[0xe6b16a4a0e62906208091c0115,0xe6b107104a3019645248c40215,0xe6b0e5321695106208091c0225,0xe6b16a4a0e6290620809480805,0xe6b12720ca8119610288ec0807,0xe6b16a315231040441c904080d,0xe6b16a314610112241c8d40815,0xe6b16a314610112811c8e40825,0xe6b16a4a0e6290620809580885,0xe6b060095665112811c8e40905,0xe6b16a4a0e62906100895c0924,0xe6b060095665112241c8d40a05,0x53116e6b109384031284f80a13,0x30816a4a0e6291c26b09480a15,0xe6b16a4a0e628c410109640a1c,0x53116a635c74040312452010e0,0x53112852dc7684031306541260,0xe6b16a4a0e628c410109b014c0,0x5311cd3ad2a404031306541510,0x5311c83b56c504031245201580,0xe6b16a4a0e628c410109cc3080,0xe3b12852ca62040313464830a0,0xe6b16a4a0e628c410109d430c0,0xe4a8a4419a76040312c6703110,0xe3b1285a8a62040313463c3120,0xe3b0a432d2a404031346483180,0xe6858b52507314831009d83210,0xe4a9ac398a82040312c6703220,0xe690e53214958c410309a43240,0xe6914b4a0e628c410309a43410,0xe6b16a4a0e628c410109dc3440,0xe6b0e53216950c410109d43480]),
(0x261f16110700075871381f8,[0x624b0c103568,0x62099095b1a0,0x611240c32d0d,0x23120cc6ad20],[0x441c432b5cc4ac2032890c0129]),
(0x268f13108700234c389f01e,[0x22325606b0a8,0x22481862a16d,0xc59c2618904,0x224b0a043566,0x4133560430a9],[0xe6b16a4a0e6290620809240115,0xe6b16a4a0e6290610089280314,0xc5b5c8524a62040311c5740413,0xe6b16a4a0e62906208092c0415,0xe6b16a4a0e6290620809300885,0x96b0c83a9cb28c410106a008e0,0xe6b16a4a0e6290610089340904,0xe6b16a4a0e6290620809380905,0xe6b16a4a0e628c4101093c090c,0x441c4369566525c103090c0914,0xe6b16a4a0e6290610089400924,0xe6b16a4a0e6290610089440984,0xe6b043415665248101c90c0b04,0x5311ae3ad2a404031306340b10,0x53112e3b56c504031205200b80,0xe6b16a4a0e62906208094c0c05,0xc5b5c8524a62040311c53c0c13,0x30814b118e8291c96b094c0c15,0xe6b16a4a0e628c410109500c1c,0xe6b16a4a0e628c410109540c60,0x53116a61dcd404031245b410e0,0xe6b0ab5250730c410102181380,0x752c862a1c968c410306241460,0xe6b16a4a0e6290620809602085,0xe6b16a4a0e6284041889742411,0xe6b16a4a0e62840418897c2421,0xe6b16a4a0e628c410109802460,0xe6b16a4a0e6284041889843011,0xe6b16a4a0e628c4101098c3020,0xe6b16a4a0e6284041889903021,0xe320872a54d58c410309683060,0xe6b16a4a0e6284041889983081,0xe6b16a4a0e628c4101099c30a0,0xe6b16a4a0e628c410109a43410,0xe6b16a4a0e628c410109a83420,0xe6b16a4a0e628c410109ac3440]),
(0x261f161107000758c03e1f8,[0x434b0c103568,0x22199095b1a0,0x62499810216d,0x221a40c6ad06,0x231358602d28],[0xe6b16a4a0e6188202909680161,0xe6b16a424e41882031493c0941,0xe6b16a4a0e6290201889e01089,0x74114b4b1cd188203149b03081]),
(0x22cf4302050670f0181b31e,[0x41628a8499a0,0x414300a2b526,0x41428ac0192d],[0xe6b060388a14916642891c0815,0xe6b062498e8291610288d80894,0xe6b16a4a0e520c410188f40a4c,0x75192c72da3104052203140a83,0xe6b16a4a0e3118a101096c0a84,0xe6b16a4a0e1018a41889700a85,0xe6b16a4a0e520c410189780a8c,0x7419ae5a545204031304dc0ac0,0x54116a4b4e3119c10308e80ac4,0x9521ac72ce3104052186780b03,0xe6b16a4a0e1018a41889880b05,0xe6b16a4a0e520c410189940b0c,0xe6b16a4a0e3104062909a00d01,0xe6b16a4a0e520c410189b43200]),
(0x219f461404c00787c0c61f8,[0x43080c75b588,0x221b10033567,0x23100c7431ab,0x620b406430eb],[0xe6b16a4a062398202909b80489,0xe6b16a1892821c203149440829,0xb6b12a720c520c4101c6b80960,0xe6b16a4a062398202909bc0c09,0xe6b10b524c520c4101c2301260,0xe6b16a4a0e6290201889c02029,0xe6b16a4a0a4188203989c42481,0xa6b08e394c8188204ac99c3021,0xe6b16a4a0a4188203989c83081,0xe6918b525073144100c9d03280]),
(0x22cf4302050670b3806331e,[0x413358801547,0x10c028c219424,0x22320ec0154d,0x22434a6030ea,0x413358828147],[0xe6b1225a0e3284043288dc0911,0xa3992c5b9a31148102031c0a83,0xe6b16a30c410152821c9880a85,0x74156a710c100c496b09800b01]),
(0x231f0e08040fc03871c1df8,[0x624358101d49,0x623b1a142540,0x430b5070312a,0x6113128034ea],[0xa4a1ae59cc520c4103011c0a07,0xe6b16a314831250101c9940a0b]),
(0x261f1611044f805871381f8,[0x620a14d4980c,0x43099895200d,0x2311909031aa,0x620b5093300a,0x411a0cd0292c,0x62484cd60148],[0xe6b12731564081031289a00243,0xe6b0a21a0c74ac810288e0080b])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_12 : OK 14 L15 (d14_0_12.map (fun x => x.1)) := bat_ok (by decide) d14_0_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0x22cf431204e08373980331e,[0xc5100ed60548,0x22301883956d,0xa611c0d0a14c,0x41330083b565,0x413010c69567,0xa6101a760548,0x22400a65b4ec,0xa6681023858a,0x41400ad598ec,0xa6120ed60141,0xc56804850587,0x223358838165],[0x62914b7358101d231209bc0047,0x30814b73582310e941494c0055,0xe6b16a20c49414e10189200254,0xc5b5ca3a0c5204031245540443,0xe6b16a18409410e231494c0815,0xe6b16a3148311d210209bc0834,0x62914b7358101d231209b80847,0xe6b16a18409410e231492c0855,0xe6b16a3148311d210209b80874,0xe6b16a3988940c410149540990,0x74194e62da3104052245540a30,0x74194e62da3104052245300a70,0x41894b73581014e94189200c05,0xc5b5ca3a0c5204031245300c43,0xe6b16a4a02731483100a440d80,0xe6b16a4a0e520c41018a481180,0xe6b16a4a0e628c41010a4c1190,0xe6b16a4a0e520c41018a5c1380,0x73218d725631040522866c1580,0x73114b7358100c494149543041,0x941d4b7358100c45218a483080,0x941d4b7358100c46290a4c3081,0xe6b16a4a0e520c41018ab03180,0x94054b7358311487300a443240,0xe4adac399052040312866c3280,0x941d4b7358100c45218a5c3480]),
(0x22cf431204e083f0181b31e,[0xc5404ed1014c,0x41600a64a1ab,0x224156c3012d,0xa6680223a18a],[0xe6b16a4a0e6290620809e40215,0xe6b16a4a0e6284041889e80311,0xc5b5ca3a0c52040312455c04c0,0x62914b4b50101dc31309b804c4,0xe6b16a4a0e6290610089ec0814,0xe6b16a4a0e6290620809f00815,0xe6b16a4a0e628c410109f4081c,0xe6b16a4a0e3118a10109f80834,0xe6b16a4a0e1018a41889fc0835,0xe6b16a4a0e520c41018a00083c,0xe6b16a4a0e520c41018a04084c,0xe6b16a4a0e629061008a080854,0xe6b16a4a0e628c41010a0c085c,0xe6b16a4a0e3118a1010a100874,0x6634e952163238410149fc0894,0x4634e9521611380530c9f00895,0xe6b16a4a0e628c41010a14089c,0x6634e952161038831149f808b4,0xe6b16a4a0e3118a1010a1808c4,0xe6b16a4a0e520c41018a1c08cc,0xe6b16a4a0e629061008a2008d4,0x7329ae42d852040312431808f0,0xb6b88a61d0628c410243240913,0xe6b16a4a0e629061008a240914,0xe6b16a4a0e629062080a280915,0xe6b16a4a0e628c41010a2c091c,0xe6b16a4a0e3118a1010a300934,0x32896a4a0e6691c1030a080a14,0xe6b16a4a0e629062080a340a15,0xe6b16a4a0e628c41010a380a1c,0x74194e63563104052246c00a30,0xb735044958100c463a82c80a31,0xe6b16a4a0e3118a1010a3c0a34,0xe6b16a4a0e520c41018a400a4c,0x32896a4a0e6691c10309ec0a54,0x83994b6b1c100c452246a40a70,0xe3314b4a0e520c410349940b0c,0xe6b16a4a0e628c41010a500b10,0xe6b122594e6404032289e80b11,0xe6b16a4a0e629061008a540b14,0xe6b16a4a0e520c41018a580b30,0xe6b16a4a0e520c41018a600c4c,0xc5b5c54a9073040311058c0c83,0xe6b16a4a0e3118a1010a640c84,0xe6b16a4a0e1018a4188a680c85,0xe6b16a4a0e520c41018a6c0c8c,0xc5b5ca3a0c5204031245380cc0,0x62914b4b50101dc31309bc0cc4,0x94296c734e5204031187080d03,0xe6b16a4a0e1018a4188a700d05,0xe0b58b5250731483100a740d0c,0x73216c73545204031246c41103,0xe6b16a4a0e310406290a781301,0xb734ca49d81014831202c014c0,0xe3994b4b50100c452309c424c0,0xe6b16a4a0e310406290a903001,0x63a54b6b1c100c452206cc3003,0x429d0b6b1c100c495186bc3081,0xe6b16a4a0e520c41018a9430c0,0xe214e95216100c466b0a0c3101,0xe6b16a4a0e310406290a983201,0xe6858b5250731483100a9c3240,0xe6b16a4a0e520c41018aa03300,0xe6b16a4a0e520c41018aa83400,0xe214e95216100c466b0a383401,0xe698e95a14100c452309103440,0xe6b16a4a0e520c41018aac3480,0xe6b16a4a0e520c41018ab43500]),
(0x251f0e10048f8038f001df8,[0x433b58950101,0x430a14d61c09],[]),
(0x22cf431204e083b3806331e,[0xa6100ed4054c,0x41301883956d,0xc5101a74054c,0x10c02cc219424,0x22330083b565,0x413010c3956d,0x22400a65b4ec,0xa611c0d62141,0x41400cd594ec,0xa6120ed0814c,0xa6680483858a,0xc56810250587,0x223358838165],[0xe39928531a100c4522c9c80143,0xe188e5531a44840642c9840151,0xe6b16a4a0e628c41010a7c0350,0xc5b5ca3a0c5204031245580443,0x921d6a28868699c10309880894,0xe6b16a4a0e629062080a800895,0xe6b16a4a0e628c41010a84089c,0xe6b16a4a0e3118a1010a8808b4,0xe6b16a4a0e628404188a8c0911,0xe6b16a4a0e520c41018aa40930,0xa3992c5b5c10148312034c0a30,0x51896a31d046a5c10308e00a94,0x9734e662d43114810202f80ab0,0xc5b5c54a907304031105880c83,0xb429cc49c81014cd10ca700c85,0xc4adcd5206731481008a740c8c,0xe6b16a4a0e310406290ab80d01,0xe6b16a4a0e3118a1010ac01084,0xe6b16a4a0e1018a4188ac41085,0xe6b16a4a0e520c41018ac8108c,0xe6b16a4a0e629061008acc1094,0x56916a31d01025c31309141284,0xe6b16a4a0e3118a1010ad01484,0xe4adac39905204031286943080,0xe3b128290c31040a5b46543081,0x54116a731a1024c311c9143084,0xe4adac39905204031286683280,0x94196a731a520c4101ca5c3480]),
(0x251f1e10040f8038f001df8,[0x6249da162140,0x624840d3a14c,0x231358951d00],[]),
(0x4c1d303e000e383871c1df8,[0x12a180e868562,0x62501a13a588,0x430b4ea62120,0x624840d3a988,0x624b4e152180,0x14940023389ab],[0xe62d45234c31250101ca60004b,0xe62d494348311c203149500149,0x93ad4868403138a43309941109,0xe6b16a49483120e1018abc110b,0xa5a4e83148e18820634aa01119,0xe6b168398a41a841024ad41308,0xe6b16731483128204a0ad81309,0xe6b168398aa20c41024adc1318,0xb535c941cc2080a41b00fc1700,0xa4b1662a0e41b841034ad41708,0xd6396941cc2080a41a82101807,0xe6b16731483128204a0ae01809,0xe6b1673040522923120a74180b,0xc5b9a73040a188a4424ae01819,0xe6b16a48828398a4180ae41838]),
(0x23e301d005c118870039df8,[0xa43b00933568,0xe62a00d2254c,0x853240c3a16d,0xe62b5004b144],[0xe3994b6b020290624a09c40899,0xe6b16a189282182039497408a9,0xe6b16a398a4080624a09c408e1]),
(0xf1e3e203f8038380001df8,[0xe80304a30d25,0x23134ea0212b,0x435040d42567,0x434b50101d6a,0x43501a142567],[0xe6b167304052292312090800cb,0xe6b16a48405220623989d801c9]),
(0x23e321d004c118870039df8,[0x853a50c68166,0xa43a50c69960],[0x73114b414204b4627309540c89,0xc5b5ca41cc520c4102454c0c98]),
(0x271e4e10060ec00071c1df8,[0x223a5a30214c,0x623b52103148,0x221b528530e0],[]),
(0xf1e3e38018e38380001df8,[0x430a8e86b009,0x4351c0143589],[0x94296310405238e66b0a4408c9]),
(0x311e6611070018474fc01f8,[0x620a98732c0d,0x62685673018a,0x4359ccd0814c,0x620ad4d61cc0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_13 : OK 14 L15 (d14_0_13.map (fun x => x.1)) := bat_ok (by decide) d14_0_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0x305e7810470060171ebbe00,[0x6112d4d61480,0x432a9610308d,0x62590a10314d,0x62090ab031aa,0x620a98522c0d,0x620b5652300a],[0xe6b1075a4c5188810289000903]),
(0x341e1e1404c01898c039df8,[0x430b58b4012a,0x434ad4d60101,0x626ac2902988,0x430a98942c0d,0x611250a601ab],[]),
(0x303e3c08058130c01e7bfc0,[0x43225810296d,0x432358a58029,0x8258da10254c],[]),
(0x303ef00186600f0f7ff8000,[0x6411561031a6,0x830b44b33005,0x6222ca1619a0,0x6412ccd61401],[]),
(0x303e5c1004e1800f9e03fc0,[0x23131a402967,0x831358101d6a],[]),
(0x313e5c100461800f9e03fc0,[0x6112d44381ac,0x821ad4d60407,0x43205876816a],[]),
(0x20fcfc3801e00f0f1e78000,[0x64088a65b00d,0x821b4c10158b],[]),
(0x243e7c10078030001e7bfc0,[0x831040d4a96c,0x61131a402969],[]),
(0x282f3001821784307738120,[0x22690692818a,0x445358130125,0x4d3106150125,0x22235892806a,0x222192d2806a],[0x912cca4308570ce10343a40093,0xe6b12452d0509cc31008740984]),
(0x219fe000c0ce671f3ec6000,[0x6209cad61006,0x221b587200c5,0x62684c728184,0x22190cc69d05,0x221b0a43b546],[0xe6b0a45a8624a0e1018ae8008b,0xd5a8c520d074b841030524080f,0x94282072c62398a46b070808e1,0xd638e65a928104a418077c09e0,0xe6b16a398a418921020aec0a03,0xe6b16a41cc520c41024af00a07,0xe6b16a29128188e1018b000a23,0xe6b16a4a0a4188e1018b040a83,0xe6b128398a418961028b240e03,0xe6b0a459862424203a8ae81089,0xb4b0c56b90720c4102876810e0,0xb6388331507524410347143060]),
(0x209f30084257841056bc220,[0x2268d4649180,0x22698aa20189,0x22194cd0254c,0x4130d4d490a0],[]),
(0x223ecc2200788f4fe000cc0,[0x22220ed60d60,0x22220ed1816c,0x83130e1434a0,0x83031022b426,0x833804d28506,0x41231a838163],[0xe6b16a4a0e1018a4188af40245]),
(0x223ecc2200788fcc6018cc0,[0x83620a0118e1,0x8360102285a6,0x6461c48305a5,0x83430e00b4c2,0x8301c2d28906],[0xe6b16a4a0e3118a1010af802c4,0xe6b16a4a0e628c41010afc02d0,0xe6b16a4a02731483100b080903,0xe6b16a4a0e628404188b0c0911,0xe6b16a4a0e1018a4188b100a05,0xe6b16a4a0e310406290b140a81,0xe6b16a4a0e3118a1010b180a84,0xe6b16a4a0e628c41010b1c0a90,0xe6b16a4a0e310406290b200b01,0xe6b16a4a0e628404188b281111,0x9399ca6a163114810305e814c0,0xe6b16a4a0e629062080b2c2015,0xe6b16a4a0e1018a4188b383005,0xe6b16a4a0e628404188b3c3011,0xe6b16a4a0e3118a1010b403044,0xe6b16a4a0e628c41010b443050,0xe6b16a4a0e628c41010b483110,0xe6858b5250731483100b4c3440]),
(0x238ec3208198e393008701e,[0x41418ad3816c,0xe860022199a4,0x223216d600a7,0x83028ec2a12e,0x1874188010d21,0x22680c75a185],[0xe6b0e41882502566428a340095,0xe6b16a4a0e629062080b300215,0xe6b16a4a0e628404188b340291,0xe6b16a4a0e628404188b500a01,0xe6b169518a820c4101cb180a03,0xe6b16a4a0e629062080b540a05,0xe6b169518a31040441caf40a11,0xe6b169518a31040821cb100a21,0xe6b16a4a0e628404188b580a81,0xe6b16a4a0e628c41010b5c0aa0,0x941d6e518a3104046b0af40e01,0xe6b16a4a0e628c41010b640e10,0xe6b16a4a0e629061008b681094,0xe6b16a4a0e629061008b6c10c4,0xe6b16a4a0e629061008b701144,0x539166731a8484031285a01160,0xe6b16a4a0e629061008b783014,0xe6b16a4a0e628c41010b7c3040,0xe6b16a4a0e629061008b803044,0xe6b16a4a0e628c41010b843060,0xe6b16a4a0e628c41010b883090,0xe6b16a4a0e628c41010b8c30a0,0xe6b16a4a0e628c41010b9030c0,0xe6b16a4a0e629061008b943104,0xe6b16a4a0e628c41010b983140,0xe6b16a4a0e628c41010b9c3420,0xe6b16a4a0e628c41010ba03500]),
(0x20bef02081982f1f469c000,[0x41218ad00d6c,0x22218ad60163,0x8310186284ed,0x836090031ca1,0x83130060b4e5,0x64304ec68102,0x226988359580,0x83600c2385a8,0x83099a23940c],[0xe6b16a4a0e629062080b600215,0xe6b16a498a31040821cb0c0921,0xe6b169518a820c4101cb1c0a03,0xe6b16951061020e2314b540a05,0xe6b16a4a0e628c41010ba41160,0xe6b16a4a0e629061008ba83024,0xe6b16a4a0e628c41010bac3060]),
(0x283e3c28007930c01e78cc0,[0x412292d60d60,0x64488a069981,0x222292d1816c,0x6412581028ad,0x640a5826a805],[0xe6b165229231040831cb200a41,0xe6b16a4a0e3118a1010b741244]),
(0x207e781004f1801f3e39c00,[0x622b58151160,0x43231a102965,0x430b1a55a880],[]),
(0x2a1e3e20063060e00039df8,[0x188028c509c83,0x435040d4256c],[]),
(0x227eb8200630078700ffc00,[0xc4282530887,0x432840d4116c,0x620b5850208b],[]),
(0x1fde60fc0ce67070e00000,[0x87309250a003,0x623040d21d85],[]),
(0x28e330003a71c0077ff8000,[0x851a8060898d,0x6d30402515c4,0x143284022196d,0x1a55100610d21,0x435040d219c5,0x433280169564],[]),
(0x288f3000e247900c5efc000,[0x22194cd02924,0x4d218a150d20,0x226980951584,0x41218ad00d2a,0x64281a2584ce],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_14 : OK 14 L15 (d14_0_14.map (fun x => x.1)) := bat_ok (by decide) d14_0_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0x2a1f0e08048f0078f001df8,[0x611358a480e8,0x416a0ea48183,0x624358a484e0],[]),
(0x291f2609048f20988f061f8,[0x620a8cd62407,0x620a5873280d,0x43684ea30189,0x231358a300e9,0x620a547331a0,0x433852d600ca,0x14760043285a4],[0xe6b0c3114874ac20428a700a49,0xe6b16a4a0e6188a1010bb00c03]),
(0x283f1c0c041f8070e07bfc0,[0x820a5434300d,0x6412541031a8,0x6222921621a0,0x640a92d62002,0x626854440189],[0xc4ad48188a471cc1034a740a13]),
(0x263f1c10031ff000007bfc0,[0x4408d095300d,0x4408d2c5200d,0x441b5880052a],[]),
(0x293f1c08041f00b09e03fc0,[0x6122922034ec,0x821b58101d49,0x411a924381ac],[]),
(0x503ce01c7ce00070e07bfc0,[0x640a5624340a,0x411a9644b500,0x8342c224a9a0,0x64125ab50028],[]),
(0x431dc0383980383871c1df8,[0x620a9a859c09,0x434052a68167,0x221a16a68127,0x221a5a8580ea],[0xe6b1673148312921020bb4040b,0xc5b9a521cc312921020bb4100b,0xd72d4941cc520c410300b41407,0xe6a907304031312522cbb4140b]),
(0x603dc0260060f0f01e7bfc0,[0x821b16a68121,0x8260c2a6a560,0x644b02252da0,0x82185490316d],[]),
(0x407f8003c3c1e01f3e39c00,[0x620ada56100a,0x432856a68184,0x6112da56008a,0x231158b68144,0x856804330547],[0xe6a0202914c188e64aca741039,0xe6b0e65a8a418921020bb81083]),
(0x503ce02c7c007070e07bfc0,[0x43229614b500,0x620a5a450168,0x640ad286a802],[0xc5a9090806271cc5234ae01413]),
(0x407f800f03c1e01f3effc00,[0xa410d8b6a801,0x451918b6a820],[0xe6882041ccc524a41acae41027]),
(0x447f001703c11f003effc00,[0x4522d2103583,0xa218489601ab,0x851ad210344c],[]),
(0x187df83f0000001f3effc00,[0x83095a25300b,0xa41b1610284d,0x622154b6040d],[]),
(0x387ff8000000001f3effc00,[0x83131a55002b,0x14b6010929cc1],[]),
(0x448f00126138a3cc009f01e,[0x414b1a558106,0x41614c902da8],[0xe6b16a4a0e629062080bbc0405,0xb7358849ca6204031284fc1093,0xb5250731461011c26b09581095,0xe6b02b5250731483100bc0109c]),
(0x4331c03861802313469f01e,[0x834152a69d60,0x64514e8025ab],[0xe6b16a4a0e628404188bc80291,0x301ca14990b509a473091c0415,0x5239a651d6940c410306580a90,0x728c064052b509a473091c1015,0xe6b16a4a0e628c41010bd01413,0xb524e628823021a47308e41415,0xd72d4941cc520c410304e4141c,0xd639673250520c410286701890,0xe694875994940c410306582290,0xe5b58941cc520c410286702610,0xa5b889434c7284031309a82890,0xe2296d32507284031309a82a10]),
(0x4331c0386180233047830de,[0x83514e85a5a0,0x644152a01d6d,0x640216a3a4ad],[0xe6b16a4a0e629062080bc40145,0xe6b16a4a0e629061008bcc01a4,0xc5b9a83a92629061008bcc0264,0xe6b16a4a0e629062080bd40425,0xa124a3418ee591a1030b340434,0xe6b16a4a0e629062080bd80505,0x62ace96288d70c41020b840a90,0x523927621a658c410285d00ac0,0xc5b9a83a92629062080bd41025,0x92a84638d0e591a1030b341034,0xc5b9a83a92629062080bd81045,0xb524e628824021a37308f81405,0xe6b16a4a0e628c41010bec1430,0xe6b16a0a50731483100bf01830,0x92b8863b50a58403130b881890,0xb398aa2258d70c41020b842290,0xe4948869d8658c410285d02380,0xc5b9a94282731483100bf02430,0xe224ad418ea58403130b882610,0xe6b16a4a0e628c41010c0c2890,0xc5b9a83a92628c41010c0c2a10]),
(0x441f0011c1b087b801381f8,[0x23131a84980b,0x2312da0620c9,0x1a0418e511141],[0xb5250731462238206b095c10a9,0xe6b16a4a0e620c41014be810b8])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_15 : OK 14 L15 (d14_0_15.map (fun x => x.1)) := bat_ok (by decide) d14_0_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0x43c1c03e00600b07163ade0,[],[0xe6b16a4906838406114bc40119,0xe6b16a4a0e629062080bdc0121,0xe6b16a4906741841014bcc0123,0xb5148c69d264386100851c0158,0xe6b16a4a0e629062080be00161,0xe6b16a4a0e629062080be40191,0xc5b9a62a0ea49062004be001a1,0xe6b16951d0530c82080bdc0211,0xe6b16950c88388c1014bcc0213,0xe6b16950c8740026114bc40225,0xc5b9a62a0ea49062080be00251,0xe6b16a4a0e629062004be40261,0xe6b16a4a0e629062004be00291,0xb5148d624e830dc100851c02a4,0x301ca1489a6429647309240449,0x301ca90b44832d447309240485,0xe6b16a4a0e629062080bf404c1,0x312504314ea5b9a103062c0548,0xe6b16a4a0e629062080bf80581,0xe6b16951d0530c82080bf80641,0x31250621cab535c103062c0684,0xe6b16a4a0e629061008bfc0918,0xe6b16a4a0e629062080c000921,0x3139043158d3a9610245b00930,0xe6b16951d0530c82080c000a11,0xe6b16951d0530c81008bfc0a24,0x313906230a76ad410245b00a30,0x728c06409a14a9647309241049,0x940c4a594e4339a103062c1058,0xc5b9a531d0950c82080bf81061,0x728c08334490ad447309241085,0xc5b9a62a0ea49062080bf81091,0x940c4b51ca6235c103062c10a4,0xc5b9a62a0ea49062080bf410c1,0x940c4a594e4339a10306381448,0x940c4b51ca6235c10306381484,0x550c4c5a4e8339a10103e014c0,0x72b846411236a9610309841818,0x72b8483248d1ad410309841824,0xd638673250b514810086641830,0xc5b9a62a0ea49061008bfc2118,0xc5b9a531d0950c82080c002121,0xc5b9a62a0ea49062080c002211,0xc5b9a531d0950c81008bfc2224,0xe40c4d39584329610245b02310,0xe40c476b0a622d410245b02320,0xe11ca369126429610309842508,0xe11cad1a48832d410309842604,0xe1b58b52507314810086642700,0xb539862906d3a4410208dc2818,0xb5398530c87689210208dc2824,0xe6b16a4a0e629061008c102830,0xe62d4d390662a4410208dc2908,0xe6b16a4a0e629061008c142920,0xe62d4768c85309210208dc2a04,0xe6b16951d0530c81008c142a10,0xc5b9a62a0ea49061008c102b00]),
(0x4c310c39809883c07818cde,[0x643b4aa61920,0x83515a730189,0x8351c0d2a586,0xc551d60225c3,0x83534a749980],[0xe6b1641880a4a0e6094bd40095,0xe6b16a4a0e629061008c0400d4,0x301ca2691814990e52c9240115,0xe6b16a4a0e628c41010c0802d0,0xe6b16a4a0e629062080c200815,0xe6b16a4a0e520c41018c3c1103,0x93a96810ca1019a4730a541105,0xe6b16a4a0e310406290c441281,0x93ad4d438c10148313097812c0,0xc5b9a83988100c45524c281301,0xb524e8339a52040313091814c0,0xc520c7725a31040522c3ec1640,0x93a968339a101483130aa018c0,0xe6b16a4a0e629062080c602015,0xb53984424e10344530c9002805,0xb239853a0c103523128bb02844,0xa439a91ad8101cc5208bb828c0]),
(0x448f04126198a3cc21830de,[0x410212c6acc7,0x413250d580ec,0x41035863ad28,0x22331a8480eb,0x41021266ad87],[0x3120ab3292d391c10308d800b4,0xe6a0e32898659141024c1c0134,0xe6b16a4a0e629062080c300405,0xe6a921401875888628cbf80425,0xe6b16a4a0e629061008c380434,0x942965311c7604031346400443,0xe6b16a4a0e629062080c400445,0xe6a9211818459848394bd80605,0xe6b16a4a0e628404188c480641,0x3110ce3b1254040a5b462c0701,0x73214e595a96040311068c0710,0x3114ee4358659141024c1c0834,0xe6b16a4a0e629062080c580885,0x311cac32d48491c1034c1808a4,0xe6ad45410e9604031182d008b0,0xe6a9214018758865310bf80905,0xe6b16a4a0e629061008c5c0914,0xb518a34092d391c10308d81034,0xe6b10b524c520c4101cc64109c,0x762505511cb6840311832410a3,0x9390654096d519c103097010a4,0xe6b16a4a0e629062080c6810a5,0xe6b16a4a0e628c41010c6c10ac,0xb51cc5411a9704031304e010b0,0x9390654096d519c10308ec10b4,0xd62507519cb2840311068010c3,0x30142b129c66112d3a0a8010c5,0xc59c28499ca68c45200abc10cc,0xa4256e634e629062080c581105,0xc598a338948491c1034c181124,0x52214e5b4e9604031182d01130,0xb51069289c66040d3a0a8c1241,0xe6b16a4a0e628c41010c781300,0x868c8232d857040951c6101301,0xa599ae1312838c81014a541304,0x52190e4ada7604031286741310,0xa599ae2312838c41014a381340,0x91146b229c66040d3a0a8c20c1,0xb518a9189c46040d3a09042241,0x100d2e5358459848394bd82405,0xa4256e634e628404188c482441,0xe6b16a4a0e628404188c7c2601,0xe634e92916650c41020a7c2610,0xe6348b5250638c410148cc2640,0xa4256e634e628c41010c782880,0x2598881b5857040951c6102881,0xe609aa32d2838c81014a542884,0xe5a505311a7604031286742890,0xe611aa32d2838c41014a3828c0,0xe61cc3209254040a5b462c2c01,0xe2ad47419a96040311068c2c10]),
(0x40f130278219cc300618cde,[0x64034e64a0ac,0x83024c8694ec],[0xe6b16102928398a220cbf40055,0xe6b16a4a0e1018a4188c180145,0xe6b16a4a0e628404188c1c0451,0xb5358e4948730c410206880630,0xe6b16a4a0e628404188c240851,0xa4b16e68408398a4188c181015,0xe6b16a48c4838406290c281211,0xe6b16a49cc520c41020c2c1230,0xe6b16a49cc520c41020c341503,0xc5b9aa4040731483124ad81903,0x52398b50c41034e64a0a881905,0xd6392b50c4521cc1020684190c,0xb5398930405234e3120aa41a04,0x93a96e3040869483130aac1a10,0xa4b16e6a0e310406290c282141,0xa4b16e6948730c41020c2c21c0,0xe4b58b51cc520c4102068824c0,0x93398b51481034e3120aa42904,0xe329693a1a101483130aac2940,0xb5398939481034c31208f02a04]),
(0x448f04126198a3cc211c31e,[0x2262506281ab,0x414b1a658105,0x223018b6a4a8],[0xe6b16a4a0e628404188c4c0051,0xe6b16a4a0e628c41010c500053,0x910cab329c8384046b08dc00d1,0xe6b16a4a0e628404188c540151,0xe6b16a4a0e629061008c700424,0x7299030808d639424ac9300425,0xe6b16a4a0e628c41010c74042c,0x7299034888d6394102c9440524,0xa5a504189cc69ca10189e00624,0xa5b0ee6a4a4304031205b40720,0xa4256e634e628404188c540851,0x51346b228c7425c1030ac408a4,0x81146c22dc93840a334c0408c1,0x72a0c34888d6394102c9400924,0xe6b16a4a0e628c41010c800950,0x3125073148d6394102c9440c24,0xb518a9189c8384046b08dc1051,0x961cca2916e68c4102032410a3,0xa594c010dcc6a48141ca8010a5,0xb625463a1cd28c41010abc10ac,0xe6b16a4a0e628404188c8810c1,0xb52507315c468c410309dc10d0,0xb51065688c7425c1030ac41124,0xc59068289c93840a334c041141,0xa598a9411cc68c4101ca4c1320,0x410d0a4adcc69ca10189e02424,0xe6b16a4a0e628c41010cb42620,0x9220aa32dcc68c4101ca4c28a0,0xe4b4ea62ca4304031205b42c20]),
(0x481e3021c20f38c071c1df8,[0x2262923401a7,0x23531a238128,0x61101474b10d],[0xb524e62a083138206b09640049,0xe6b16a4a0e3118a1010c64004b,0xb524e62a18e188202349dc0059,0xe6b16a4840522062398bc000c9,0xe6a8c72a4810306242cbd00249,0x629dca6a4810306242cbd00849,0x93996850403138a46b0a600909,0xe6b16a4948312020398c840a09,0xe6b14942ca419c41018be80a48,0xd72d4941cc520c410301341107,0xe6b16a4948312020398c981109,0xc59d093040313945234abc110b,0xd7292c58408188a431cc981119,0xe6b16a48828398a4180c9c1138,0xb5212638403138a46b0a601209])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_16 : OK 14 L15 (d14_0_16.map (fun x => x.1)) := bat_ok (by decide) d14_0_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0x4331c030e1802313469f01e,[0x834152a69d60,0x64514e85a5a0],[0xe6b16a498a4120e100cbfc0164,0xe6b16a494c1020e220cc000185,0xe6b16a494c101d02190c000245,0xe6b16a4a0e628404188c900291,0x302d450a049399a47309e40415,0xe6b166290610292811cc200425,0xb539862b4230204449c8f80445,0xe69cac5882301924520c400505,0xe69cac5906a11921020c480524,0x312d853990e68404524c240a81,0xe6b16a0a50731483100ca81013,0x302d450a049399a4730a341015,0xc5b9a4198a10292811cc601025,0xc5840838d2229146734bd81045,0x72b9a41b16a11921020c7c1064,0x928c463b5045840a730b681091,0xe6b16a4a0e628404188cac2091,0xe6b16a4a0e628c41010cb02290,0xe4948869d8658c410285c82380,0xe22d4d2a0c938c41030a982610]),
(0x41e0e02f043007070e39df8,[0xc7400854a9ab,0x1093296029dc4,0x853a9a041989,0xe62a5a04116a],[0xe6b16a4a06239820290c8c0089,0x72a96833020491c31349ac008b,0x8339ac3a820290625a4c840099,0xe6b16a4a0e629020188c9400a9,0xe6a0cc290203a8625a4c840189,0xb524e62910d080627308f40221,0xb524ec29106081c31349180223,0x6239a7080aa620625a4c640229,0xe6b168398a418820524c340261,0xe6b1645246241c20314bd00289,0xe69887620aa080625a4c6402a1,0x72ad464112d0806273095004a1,0xc5b94d20cc541c410241080a18,0xb51ca60812d410627309501029,0xe6b164525073144100cca01407,0xe6b16a2912818820398ca41421,0xd72d8918946290e1020ca41423,0xd7292b41cc520c410301241460,0xc5a909080a439862734ad81461,0xe5316d41cc520c410241082380]),
(0x508ce03c0098234c389f01e,[0x413352b020ac,0x415980d41589],[0xe6b16a4a0e629062080cb80085,0x2280613a5ca6998442cbc40115,0x4589a341d262a9c1030b6c1414,0x5234ee32d2a404031306481610,0xd72d88524c520c4101c6b41813,0x93a90b10465011c66b09f01815,0xe6b16a4850731483100ce8181c,0xc10ce42a5ca6840832cbfc2111,0xe1288b198e8284096b097c2811,0xe214c76a16950c410309d42910]),
(0x508ce03c0098234c39830de,[0x41321a05b0e9,0xd6144618564,0x18069ca410dc1],[0xe6b16a4a0e629061008cbc00a4,0xe6b16a4a0e629062080cc000a5,0xe6b16a4a0e628c41010cc400ac,0x73292b435cc284031105cc00c3,0xe6b16a4a0e629062080cc800c5,0xe6b16a4a0e629062080ccc0105,0xe6b16a4a0e629061008cd40107,0xe6b16a4a0e629062080cd80125,0xe6b16a4a0e629061008cdc0134,0xe6b16a4a0e62900110ccd80485,0xe6b16a4a0e62904100ccd404a4,0xe6b16a4a0e62900110ccc00505,0x732d2a430ad704031105bc0530,0xe6b16a4a0e629061008ce40684,0x102cac49867209c8534c000905,0x6590e56b148704031245c80930,0xe6b16a4a0e629062080cf01405,0xe6b16a4a0e629061008cf41414,0xe6b16a4a0e628c41010cf81430,0x7291ae4196950c4103099c1610,0xd72d88524c520c4101c6bc1830,0xe6b16a4a0e629061008cfc20a4,0xe6b16a4a0e628404188d0020c1,0xe6b16a4a0e629062080d042105,0xe6b16a4a0e628c41010d082130,0xe6b16a4a0e628404188d0c2181,0xe6b16a4a0e628c41010d1021a0,0xe6b16a4a0e628404188d202821,0xe6b14b2988740403124c082830,0xe6b14b31504104033a4c042841,0xe12cac4986720408534c142901,0xe62d2a3348538c410209682910]),
(0x4c301c39809883c07818cde,[0xc551d60225c3,0x8351da02a586,0x95b4aa09882,0x96ac8a10cc1],[0xe6b16a4a0e629062080cd00095,0xe69c44328ac58d21020c5400d4,0x301ca2691814990e52c9380115,0xe6b16a4a0e520c41018ce002c0,0x7239a9328a103163120c5002c4,0xe69c89328ac58403120c5002d0,0x312d463910568409730acc0511,0x8231664b8ea28c41034c080690,0xb538ec425a311481018620084c,0xb50c4639101015a9730acc1105,0xc5a0864b8e3128a1034c081284,0xb524e8339a52040313091814c0,0xb621496b8a730403110ad81503,0xc520c7725a31040522c3ec1640,0xe6b16a4a0e520c41018cec1680,0x9628c772da3104052203201700,0x522d4d3990310409730a881701,0xe3ad4c425a520c410186202070]),
(0x508ce03c0098234ca11c31e,[0x4132d8d400a9,0x22598ad40189],[0xe6b16a4a08100ce6114cc800a5,0xb635c9520c728403110cc400c3,0xe6b16a4248610ca101ccdc04a4,0xe6b16a4a0a620c4101ccc40560,0xe6b16a4a0e628c41010d141250,0xe6b16a4a0e629061008d181424,0xe6b16a4a0e629061008d1c1444,0xe6b16a4a0e628c41010d241450,0x942daa398a3111c10309c01604,0x9291ae31d4858c41030b841610,0xe6b16a4850731483100d281850,0xe6b16a4a0e629062080d2c2085,0xe6b16a4a0e628404188d302111,0xe6b16a4a0e628404188d342181,0xe6b08b524c72844800cbd42805,0xe6b16a4a0e628404188d382811,0xe6b16a4a0e628c41010d3c2850,0xe214c969d4858c41030b982910]),
(0x501c9833013087e700c61f8,[0x620b4eb61808,0x61120e662c0d,0x620ad8d3a006,0x61120066acec],[0x93a90b29020338626b0a641889]),
(0x28c330084261c807291b0d8,[0x225b0081b8ca,0x226186a02da8,0x4153563031c6,0x31358a72ca1],[]),
(0x501c98330300876730c61f8,[0x430b4eb61808,0x62434c101d6c,0x430a0c76ac0c,0x231200762ccd,0x430ad8d3a006],[]),
(0x501ce03c0070275871381f8,[0x620a5864340b,0x430ad8d41809,0x430b52b62006,0x62099696a00c,0xc698a409dc3],[0xe6b16a4a06221cc1014ce4008b,0xe6b16a4a0622142031cce40509,0xe6b16a4a0e62904100cd400708,0x93a90b20ca2338206b0a681829,0xe6b16a491073144100cd4c1838]),
(0x28c330084261c807283b0d8,[0x411b98b6a900,0x226186a42da0,0x225a14c70cc0],[0x469d09531651880133882001a1,0x96b1c820966384602a842c0701,0x96b1c8509663846501042c0905,0x63482585c541cc35248901121,0xe6b16a4a0e629062080d482181,0xc281095104d1ace13388203101]),
(0x28c3300842618403613a1f8,[0x411accc4014e,0x411996c6a140,0x2258d4c400ce,0x858cee11121,0x411818b7214d,0x2262cca181a8,0x411b1a60394b],[0x430d67089c54a1406348840609,0xe21d0c688a650d2102c8680924,0xe6b16a4a0e629061008d440984,0x929d4c2096830da10384280c14,0xd7314b490c83880508c4801209,0x8605c33012a29c825b48503009])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_17 : OK 14 L15 (d14_0_17.map (fun x => x.1)) := bat_ok (by decide) d14_0_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0x501cb833013007e700c61f8,[0x6112d06030ed,0x4100ce66a16c],[0x4589a37310752420314b6c00a9,0x83b969634c520c410285800887,0x93a90b29020338626b0a180889,0x522daa730623250101ca3c088b,0xa5a507718a418820634aac0899,0x4589a37310752420314b6808a9,0xe6b16a491073144100cd501500,0xe6b16a4a0a418820398d542881,0x932daa730a41890101ca582883,0xc5b90d524202986221cc282889,0xe6b10b524c520c4101cad42898,0xb391a9730a608062428a7828a1]),
(0x520c9c3180988373980331e,[0x22400a66acec,0xc501d625202e],[0xe6b16a4a0e629062080d580055,0xe6b16a4a0e629061008d5c0094,0xe6b16a18409410e6114cf00095,0xe6b16a1984941c81014d180194,0xe6b16a18408490a231ccf00415,0xe6b16a2988848c4101ccf80590,0xc59dae4a905204031187840630,0x869927629c10148312c60c0843,0x93a90b19441011c66b0a200845,0xe6b16a4a0e3118a1010d640847,0xe6b16a4a0e310406290d68084d,0xa710e9321ab604031146080853,0xe6b16a4a0e629062080d6c0855,0x62ad0c1a847491c1034c900894,0x62ad0c7288748403134cb00990,0xe6b16a4a0e1018a4188d701405,0xe6b16a4a0e3118a1010d741504,0xe6b16a4a02731483100d781580,0x942daa71cc520c410309c81700,0xd72d8a41cc520c410246c81843,0xa5a507110a1038c36349fc1845,0xe6b16a4a0e520c41018d80184c,0x93a90b734c100c45230a941980,0xe6b16a4a0e629061008d842094,0xe6b16a4a0e520c41018d8820b0,0xe6b16a4a0e628c41010d8c2190,0xe6a4c7621431040b214d682841,0x938cc25156103888634a202845,0xe6b0eb5250520c41018ad8284c,0xe6b16a4a0e628c41010d902850,0xe6b16a4a0e628404188d942851,0x4388a35196863921034acc2854,0xe6b16a4a0e310406290d982881,0xe6b16a4a0e628c41010d9c2890,0xe62d0a398ad20c4102493c2910,0x93adaa7198100c452209782980]),
(0x28c330084269c403611a0f8,[0x22038cd5a868,0x41600ca42da3,0x6049cc54358e,0x226286b021a6],[0xe6b16a4a0e629061008d600834,0x51116648d8a435c101c81c08c4,0x5530eb30923235c10204583104]),
(0x501cb8330300076730c61f8,[0x6111d805b506,0xe640d400b962,0x411980b434ec,0x430a00762ccd,0x4309da033168],[0xe6b16a2092838c20314d1c0129,0xe6b16a4a0e618820290d7c01a1,0xe6b16a209091942031ccf40429,0xd5112e5b1073144100c7640660,0x62ad0c208e91b820534cac0829,0x93a90b71820188a46b0a1c0981,0xe6b16a310622a42041cd741409,0xe6b16a491073144100cda01418,0xe6b16a4a0e629020188da82029,0xc5b92d41c2029862228c442809,0x75998a734a418820424a582881,0xe6b10b524c520c4101cadc2980]),
(0x4a611827c60007870039df8,[0xa43a00a325ab,0xc72ad20429c4,0x8501daa5a126],[0xa5b8866b128080623949a802a1,0xb524e629062434207309a00489,0xb524cd41c2029062730a5c1281]),
(0x28c330084263c10661321a9,[0x620290b3398d,0x10e02d2710483,0x3131c832c2a,0x204b50e31c65,0x1c0410624ada7,0xd3144a48c81],[0xe6b0e51ad0a324222007a000aa,0xe6b0e51ad0a324222007a401a8,0x430d67089c54a00c6a88840258,0x5189c9605663a1a05104a00458,0xd7300b490c8388a11a84ac0520,0x511cb195013b12269842c0524,0xb3b54540c893304103883c0618,0xe6b16a4a0e629062080da40648,0xc734e51a166505222004580825,0xc734c409d454ad001884600885,0x500946405693b1a470c48408c1,0x1224e8508a3331cb6807a40922,0x1224e8508a3331cb6807a00982,0x6a16e2b0e148c823288840a50,0x203144484a8335633b883c0c50,0xd521cb3012c388a11904a00e10,0x309167309492b1c8680da40e40,0xe6b16a4a0e629062080db81025,0xd7314b490c8388a100c484120a,0xd7314b490c8388a11804ac1411,0xb3b545408890b06071882c2085,0x96b1c8089633900551842c2520,0x96b0e11810a238a232c7b03005,0x373144480a80b56239882c3006,0x81acca280814b587708460300a,0x309167309492b1c8680db83101,0x9204eb308a3535887004583108]),
(0x28c3300842698403613a0f8,[0x22020c35b58e,0x4102ccc70d48,0x36a42e28906,0x4100d4c72ccd,0x22628605a1a6,0xe42423389a4,0x1a0188a60a54e,0x85b98220467,0x2262cca401a3,0x22180cd4394c],[0x64244e3a9630b1a50103e400a9,0xe6b16a4a0e629003104da40609,0xe6b16a4a0e629061008dac0834,0xe6b16a4a0e629061008db00984,0xe6b16a4a0e629061008db409c0,0x929d4c2096830da10384280c14,0xd7314b490c83880508c4881209,0xb3b5c960c85320410288541608,0xe6b1615250731483100df42184,0xe6b16a4a0e629062080df83009,0x84b4e358945331c10107d83104,0xe6858b5250731483100dfc3108,0x86096a4b88629c61034db43408]),
(0x4981603f003018070e39df8,[0x12839560229c6,0xc7480855a1aa,0x1283ac80315ca,0xc74a880595a8],[0xe6b162525073142020cc1000a9,0xa32d09080ed188a4730ae80621,0x652d283b420188a4730ae80681,0xc725aa41cc520c4102c4f00b80,0xc72daa41cc520c410244f00c60,0xa7356c3150720c410246e41260,0xd6394b20cc541c4102471c1818,0xe5358b41cc520c410246e42580,0xc6b96a3148341c4102471c2818])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_18 : OK 14 L15 (d14_0_18.map (fun x => x.1)) := bat_ok (by decide) d14_0_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_19 : List (ℕ × List ℕ × List ℕ) := [
(0x520c9c33821883f0181b31e,[0x4142d8d28126,0xa65a147081c2,0x41034ab4990c,0xc50214713961,0xc55a807121c1,0x22034c84956c,0xc501c4b5050e,0x224300d32d25,0xa659c2a009c8,0x22434cc0152b],[0xe6b16a4a0e629062080dbc0015,0xe6b16a4a0e629062080dc00095,0xe6b16a4a0e629061008dc400d4,0xd72d88214e950c410186dc0113,0xe6b16a4a0e629062080dc80115,0xd72d8a31d2520c410206c80133,0xe6b16a4a0e629062080dcc0215,0x93a90b7198100c4d214a2c0301,0x93a90b7198100c8d114a240305,0x93b88250da858405330d940311,0xc53965391a830403124d680313,0xe6b16a4a0e629062080dd40315,0xe6b16a4a0e310406290dd80331,0xe6b16a4a0e53100110cdc00415,0xe6b16a4a0e53100110cdbc0495,0xe6b16a4a0e3118a1010ddc04c4,0xe6b16a4a0e520c41018de004cc,0xe6b16a4a0e629061008de404d4,0xa42d2d3b1c100c4521858804f0,0xc5b9aa21927404031146b40513,0xe6b16a4a0e629062080de80515,0xe6b16a4a0e1018a4188dec0605,0xe6b16a4a0e629062080df00615,0xe699643a983104084943240631,0x940ce6635c252ca1010a680654,0xa4152b6b1c100c473107080670,0xe6b1672154310406424dd80701,0xe6b16a4a0e520c41018e080703,0xe6b16a4a0e1018a4188e0c0705,0x93b88d6184b404051a8d940711,0x93a90c72da209066280dcc0815,0x76114672da8484031143240893,0x93a90c72da4198a1008dec0894,0x93a90c72da209066280df00895,0x869927629c31040522c60408c0,0x93a90b2b481019c3130a1008c4,0xc3b96d3292100c45220e0808cc,0x669125629c74040312c5f808d0,0xe6b16a4a0e629061008e2008d4,0xc7192b429a52040311c5f008f0,0x522d0c73527304031286dc0913,0xe6b16a4a0e629062080e240915,0xe6b16a4a0c10148311ce10104c,0x93a90b2b481019c3130a3c10c4,0xe6b16a4a0e520c41018e2810cc,0x83352e62d410148311cce8124c,0xe6b16a4a0e310406290e2c1301,0xa5948230ce103928634ac41305,0xc59928729a100c4521cabc130c,0x93a90c72da101066288dc41405,0x522daa4a0e3119c1030a3c1444,0x93a90c72da100c45218e28144c,0x77358b5250520c410185881483,0x93a90c72da1018a3110ddc1484,0x93a90c72da101066288de41485,0x93a90c72da100c45218de0148c,0xa7358b41cc520c4102456c14c0,0xe6b16a2a0831192101cd6414c4,0xb718ea6350520c410246801503,0x520c467356101d4c4a0dc41505,0xc71d46425a52040312c6041600,0xc71544325a31040742c5f81601,0x86ad46625c31040521c5f01603,0x522daa4a0e3119c1030a101604,0x93a90c72da101066288e201605,0x64b54e62ce520c41020e08160c,0x8328eb6b1c100c452246a81640,0x522daa4a0e3119c10309f81644,0xe6a50662ce520c41028e081700,0xe690a962d431040831cdd81701,0xa591854a0e3138c1034a101704,0xc5396d424c31148101cce8184c,0xd72d855250730c410107081883,0xc719a349d0102ca2510a681885,0xd72d8a41cc520c410246a818c0,0x93a90b2b481019c31309f818c4,0xe6b16a4a02731483100e3c1903,0xc719a32888102d27520a701905,0x93a90c72da209066280dc82015,0x43a0ab6b1c100c495186dc2031,0x64a8eb6b1c100c452206c82033,0x93a90c72da209066280de82095,0x44a8ce63563104074146b420b1,0xe599a32888c49d41020dc420d4,0xc429a659dc100c4522468020f0,0xe6b16a4a0e628404188e402111,0xe6b16a4a0e628c41010e442113,0xe6b16a4a0e629062080e482115,0x93a90c72da100c46290e442131,0x93a90c72da209066280e242215,0xe4b1ab2a083104073286dc2231,0x520c46635c752d21020a702254,0xd3adcc4292520c41018e3c2270,0x93a90b7198100c4d2149f42301,0x93a90b7198100c8d1149ec2305,0xa42d2c71da311481018a74230c,0x9431ae5994720c41014a842310,0xe6b16a4a0e628404188e502311,0x511c895a143638c10349882314,0xb431ae51cc311481024b002330,0xe62cca4a0ed20c41014a2c2810,0xa6886e490e5304085b0d942811,0x93a90c72da628403110dd82813,0xe62cca4a0ed10c81014a242814,0x93a90c72da209066280dd42815,0x76948e62d4310408324d682831,0xe6a1466256520c4101cabc284c,0x93a90c72da628403110e2c2850,0x6388655116863921034ac42854,0x451cac72da640403124dd82890,0xc134ce490e51840b428d942891,0x93a90c72da4198a1008e0c2894,0x93a90c72da100c45218e0828b0,0xc39969721a100c45228e0828c0,0x93950453161038c3134a1028c4,0xc52564715a83040311cdd828d0,0xb538cc4b50100c47214a842901,0xa338ec5b50101483124b002903,0xb5250729041038c36349882905,0xe6b0eb5250101483118a74290c,0xe62cca4a0ed20c410149f42910,0x93a90c72da418406288e502911,0xe62cca4a0ed10c810149ec2914]),
(0x42e1c031c18007270f381f8,[0xa4518e85a5a0,0x854192a69d60],[0xe6b16a494c241c2020cc140189,0xe6b16a494c23a020190c140249,0xa6388b320ad0806249cd9c02a1,0x912d451a087334207309e80429,0xa41ca95906233020734c480509,0x922d4d2a0c718820730a780621,0xb5244821467334207309e81029,0x72a9041a56233020734c481049,0xb52488334a718820730a7810a1]),
(0x50e081f03b80383f7ff8000,[0xa4300226ac6c,0x2310165710ca,0xc5585a418182,0x4359141281c6,0x231194023965,0xc520da013161],[0x93a90b189c523420330a400049,0xe6b16a2910311d21018ce8004b,0xc5396d2910908062398ce80059,0xe6b16a188e8080c5224d80005b,0xa5a50770c41030a4334ab400c9,0xe6b16a4148311d21018d2800cb,0xc5396d4148908062398d2800d9,0xe6b16a18921020a431cd800449,0xc5396d290c1024e3120ce8044b,0xe6b16a290c7188204a0ce80459,0xe6b16a4948312020398dd004c9,0xd5a98e29068398410241cc0607,0xe6b16a315020812419cd4c0643,0xd7212c29062080e65a81340839,0x93a90b189c523420330a040849,0x732d2c189c522901034ca8084b,0xe6b16a2912818820398e100859,0xa5a50770c41030a4334aa808c9,0xd72d8941cc2080a41a8c9c13c0,0xa7358b29062081073241cc1438,0xc5396d3150920c4101cd4c1458,0xd72d4929062081073301001600,0xe6b16a3992520c41020e381640,0xd7290c49cc2080a41ace3816c0,0xc5b9aa29068398410247001838,0xe629682906732441034134200f,0xa5a507189c1018a46b0a042049,0xc5396d2912101d03118e10204b,0xb61d26189c8080a4534ca82059,0x93a90b70c4521820634aa820c9,0xe531ab29062081073247002207,0xe6b16a104062a48341ce602809,0xa69d2e104062ad041b0e60280b,0x77292d1040820cc55b0e602819,0xe6b14b0810311ca4324c3c2849,0xe6b14b41cc520c41024ae429c0]),
(0x504ce03c0098234c389f01e,[0x413352b620a0,0x22598ad48188,0x415b40542586],[0xe6b16a4a0e629062080e000085,0xe6b16a4a066110e1014cfc0087,0xe6b16a4a06101c82314d2c00c5,0xe6b16a4a0e310406214d0000e1,0xe6b16a4a0e629062080e040115,0xe6b16a42461010e6114d040125,0xe6b16a42461010a231cd040485,0xe6b16a424a620c4101cd0804e0,0xe6b16a4a066110a101ccfc0524,0x3114c969c885a9c1030b700914,0xe62d2a6a061010e23149601085,0xe6b16a4a0e629061008e181414,0xe6b16a314681112101cd841424,0xe6b16a39883124a1020da81444,0xe6b16a3152820c4101cd8c1460,0xe62cea69883115210209c01484,0xa5a507335c460c41014a0c1860,0xe6b16a4a0e629062080e1c2085,0xe6b16a4a0e629062080e302105,0xe6b14b31423009043a4c602805,0xe6b16a4a0e628404188e342821]),
(0x52609833000f1887c039df8,[0xa44ad8d30107,0xa45a50d30187],[0xe6b16a4a0e629020188e140029,0xe6b16a18928218e1014d34002b,0xe6b16a3112808062394d100039,0xc10ce432ca942820734bfc00a9,0xe6b16a1892831020394d0c0129,0xa6886e5b12831020394d0c0429,0xe6b16a311090806229cd100521,0x412ccc38ca942820734bfc0829,0x72292b3150d080627309b008a1,0xa2358e4a16508062398cb41021,0x72292b3150c081c31349b01023,0xe62d2a189a8218203949981029,0xe62d2a311a80806239499c1121,0xa610ce4ada80806239499c1421,0xb524ce6b062290203a06c41481,0xe6b16a418a40806249cd881501,0xc428e42a420334625b83241889,0xc5b9aa41cc520c410246e01898,0xe531ab32462290203a06c41901])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_19 : OK 14 L15 (d14_0_19.map (fun x => x.1)) := bat_ok (by decide) d14_0_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_20 : List (ℕ × List ℕ × List ℕ) := [
(0x28c330086261c803603b1d8,[0x411a90b6b980,0x10e58ce410121,0x415a9c3621a0,0x6e004881256d,0x4152da0619c3],[0x471543430c7484405b480c01a1,0x34a986715643a0410347f4041c,0x272cc449da36214101481c060c,0x269d851ad093114103878c0614,0x5629c4688e832c610248140618,0xe6b16a4a0e629061008e4c120c,0xd7314b494c838c410104a81218]),
(0x231fc001c18ef8f80001df8,[0x430a14c3a40d,0x221b1a8480ea,0x43604e8501a9,0xe86804330585,0xe86904130d85],[0xd525c8390662ac4103076808c8,0xe531a73250520c4102c6600cc0,0xe6356311cc1024a442870810c9,0x962dc62a0e2081441b47583003]),
(0x28c330086261c803283b0d8,[0x410358a1acce,0x606848e52562,0x1c04104b48467,0x220394d4186b,0x410306a33568,0xd1942a208c9,0xb4088e61c61,0x10059c4c204ce,0x415b988180ca],[0x986a724e25a0a46b048801a1,0xe6b16a4a0e629061008e54041c,0xe3a9a540c8c3092102c85c0614,0x96b1c8509663846501042c0905,0xb118892b14768dc10208680c50,0xe6b16a4a0e629061008e580e10,0xe6b16a4a0e629062080e5c1121,0x21a8cd4316571d2101080811a0,0xe6b16a4a0e629062080e642181,0xe6b16a4a0e131483100e68240c,0xa4a0ed1b0c522c410384282640,0xe1b04a220eb2a5a1018e543120]),
(0x52609837000f18870039df8,[0x854b4cb01d0c],[0xe1288b6b0664a02039497c00a9,0xe6b16a49c8331441020e601087,0x93a90b2902033462730a501089,0xa5a50729062331c1034a78108b,0xc399694282029062734e081099,0xe6b16a398a4080624a0d541481,0x75998a424a4081c3134a581483,0xe6a4c7214625a020628d681489,0x46396d4a8c541c4100c30c1498,0xe6b16a491073144100ce742900]),
(0x28c330004a61c80561325b1,[0x10e5904038d21,0x620290b6b986,0x16871c4020d81,0xe40c8159da2],[0x58daa720ac110e13243b400a5,0x96b1c850966384a020c42c00e1,0xd7300b190c83a4251284ac0428,0x511cb6950138c4961842c042a,0xe6b16a0a50731483100e6c0605,0xc7356a020e6290221a43700609,0x1224e8508a3331cb0347a4060a,0xe6b16a4a0e629062080e700641,0xc734e52216650c490804540922,0x9521cc694873040312c4380982,0x21d21608ab519c868c8b409c0,0xe0b58b5250731483100e780cc0,0x11d24604ab519c868cda40e40,0xe6b16a4a0e629062080e7c1122,0xd73028008cb390654a87e01205,0x32ac04504e2335c9430384120a,0xe634072a488308235a83a82160,0xe6b16a4a0e629062080e802182,0x96b1c850963384a021842c2428,0xe6b16a4a0e629062080e843005,0xe6b16a4a0e629062080e883006,0xe6858b5250731483100e8c3009,0xa69d8118169708c52208343102,0xe6b16a4a0e629062080e903108]),
(0x56009837000f18073039df8,[0x85480c762dcd,0xe658085425ca],[0xe6b16a2092830c20394d200129,0xe228cc5b4a81882049cd9801a1,0xe6b16a209091982029cd200429,0xb4b10d3a8c520c410384f00f00,0x93a90b6982029062730a581181,0xe6b16a310622a02049cd981409,0x932daa41ca408062730a581481,0x87358b524c520c4101c5781580,0xe6b16a2092819820394e342029,0xb531ae291260806241cbb02221,0x94316e534c520c4101c7582260,0xb238ac6a8204986241cbb02809,0x96b94c5a0833144101c7582818]),
(0x28c330006261c807611b1d8,[0x225a9c3621a0,0x221a90b6b980,0x1c8580e408d22,0x10e1808712d21,0x1637002222147,0x4102da363948,0x6b4002223947,0x6e41040385ab,0x10b71c4020583],[0xe6b10622567508a100ce6c060c,0xe599aa3892c29061020e580614,0x9634a62384752d0100ce6c0644,0xe6b16a4a0e629062080ec02181]),
(0x511ce03a00700738f001df8,[0x411a0eb63520,0x62584086a587,0x435b50102587],[0xe214c74358312c204a89d40149]),
(0x541cb038007007c071c1df8,[0x435b50149d80,0x430ac076b109,0x430a12b3b40c],[]),
(0x28c330004a61c80563321b1,[0x6202cca4358e,0x160704433a144,0x21a0cc7292b,0x60129cb3202c,0x1c058c8141da2],[0x17194241da428d604b03c80071,0x58daa720ac110e13243b400a5,0x96b1c850966384a020c42c00e1,0xe6b16a4a0e629062080e940251,0xe6b16a0a50731483100e980605,0xc7354901cc522c221a04240609,0x1224e8508a3331cb0347a0060a,0x81a8e50ac866b80c488df80641,0xe098ad59047525001b03880688,0x9521cc69487304035884380922,0xa5a5cc698a838c440803d80982,0x569d8672d0448d400887e009c0,0x302dae62828398854884780a50,0x309dc462166515226807f80cc0,0x22d0c138ea324a11b449c0e40,0xe6b16a4a0e629062080ea01122,0xd7314b490c8388a100c494120a,0x8729a960ce2584a02183e41288,0xe4296728923691800984042061,0xe19967288886a5800a83c42160,0xa0a5876984470c055a0e882182,0xe6b16a4a0e629062080ea82405,0xe6b16a4a0e629062080eac3005,0xe6b16a4a0e629062080eb03006,0xe6858b5250731483100eb43009,0x5538eb6a422218036208243102,0xe6b16a4a0e629062080eb83108]),
(0x28c330006261c807693a0d8,[0x2252da3619c0,0x221acca73580,0x22029c363566,0x2250d0b331cd],[0xe6b16a4a0e629061008e9c0254,0x5188e8499445b9a1030b3c041c,0xd730c821d49588a100ce98060c,0xc1ac464a1457348101c5900614,0xe6b16a4a0e629061008ea40644,0xe6b16a4a0e62904100cdb40648,0x429a1618ab389c32248b40921,0x569d8672d0448c4a0047e00981,0x2429c3694cb2258101c4540c50,0x41a1c562567519a10087f00cc0,0x921947120ab6b861030e8c0e10,0x221dc962d06195a10284900e40,0xe6b16a4a0e629062080ebc1121,0xe6b16a4a0e629062080ecc2181,0xe6b16a4a0e629061008ed0240c,0xe6b16a4a0e629062080ed43101]),
(0x660084d307260c60989bf00,[0x414948c40c0a,0x1220b148180a4,0x41480aa1a1c4,0x64609600b5c9,0x490a08c28c0a],[0xd62d4941cc52040e10cd600c11,0xe69d03518a4584026244400c81,0x17358b5250731483100ec81980]),
(0x28c3300862618c03613a1d8,[0x1c858ce408122,0x41181683398d,0x1c3035040ad22,0x1a019889138a1,0x225806e621aa,0x410214c1996e,0x2202cca73583],[0x2599a5611233a1410383ac041c,0x6a16e2b0e148d441188840609,0x302dae62828398442a44780981,0xe6b16a4a0e62904100ce9c0984,0x5719886ace45086102481809a0,0xe6b16a4a0e629061008ec40c14,0xd7314b490c83880508c4981209,0xd73088194cb3a4410284a81218,0x562928588e4334610388141608,0x53a189689c65116100c7d03208])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_20 : OK 14 L15 (d14_0_20.map (fun x => x.1)) := bat_ok (by decide) d14_0_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_21 : List (ℕ × List ℕ × List ℕ) := [
(0x28c330086249c803613a1d8,[0x411a9c06a166,0x41199006b98a,0x41535601b1c6,0x1c802d2410ce1,0x373422220c9,0xd1b8c122849,0x160430870b8a2],[0xe6b16a4a0e62904100cec40244,0x929d4c2096830dc1034428024c,0x203144484a8335cb19c83c0609,0xb118892b14768d0103886808e0,0x22146d5b10a71cc102480809a0,0x2429c3694cb224e103045409c0,0x240d4b4b8c769181014400120c,0x9520ad5b88730c410304282244,0x31154d42d89311c101c8482608,0x6134e8495c45a98100cb3c3408]),
(0x518084d31f200c639e83300,[0x6402d2c139a1,0x413806432dca,0x6459d8d10121,0x4101caa1b8c4,0x6401d8d0a562,0x640342b608e9,0x223ad46180a4,0x220188b50ce5,0x220188750d65],[0x54254b6b0c4188e103881c0344,0x3530ce2ac87404091347f80831,0x4530ee32ca848c410347f008b0,0x522cc91b148684023b881c0c11,0xe328ec2a16d48404188e780c21,0xb6a8c82152760c4103884c0c30,0xe6b16a4a0e629061008e781244,0x33b88c42cca2a4410347f81304,0xb3a12a614cd2040313884c1340,0x4438ac4acea304031347f01380,0x37358b5250731481008ec81460,0x76b10a2996470403124d64200f,0x82a4cb3914370981034ed02304,0xe6b16a4a0e628c41010ee824c0,0x81ad49710c538402634ed02811]),
(0x28c330086249cc03611a1d8,[0x1c81902048967,0x41019c3621aa,0x1c342420209a7,0x10e19c4048564,0xd19889138a1,0xb43087138a1],[0x952c872b0466b90100ce8c0164,0xe52c87409866a4a100ce7801a4,0xe6b16a4a0e62904100cec40244,0x929d4c2096830dc1034428024c,0xe599aa3892c2910100cec40380,0x9520ac5b88730c410344280388,0xd521cb3012c3888508c4a00609,0x269d851ad09311c102878c0864,0xe219476150b6a44100ce7808c4,0xe6b16a4a0e62904100ce5808e0,0xe599aa3892c2910100ce580924,0x2625a5438673116102878c09a0,0x921947120ab6b98100ce8c09c0,0xd7314b490c83880508c4a01209,0xe6b16a4a0e629061008edc1610,0x9520ad5b88730c410304282244,0x929d4d2096830dc10304282380,0xe6b16a4a0e629061008ee02608,0xe599aa38d2c29101008ee03208,0x8590464b1a5728e100c5903408]),
(0x28c3300862698c03613a0d8,[0x1a3038a911881,0x1c800ce412d21,0x20138cd5a868,0x22021a3599cc,0x1c040523111ab],[0x36a12553166110e1038e9801a4,0x2599a5611233a1410383ac041c,0xb525861a0ee2888103436c0528,0x309167309492b00e434da40609,0x24a0ed1b0c522dc10284400834,0x11d24604ab5186e434da40921,0x22d0c138ea325a508c49c0981,0xe6b16a4a0e62904100cea40984,0xb2190953067688a10387c009a0,0x221dc962d061954103449009c0,0xe6b16a4a0e629061008ec40c14,0xd7314b490c83880508c49c1209,0xa5a4c72906e430410344901218,0x5624e6111a81a9610387c01608,0xa2146642ced4b0410383ac2160,0x3428cc234ab3a5c1008ec42260,0xe634a85a48730c410284402640,0x2428cc234ab3a5c100cea43208,0x7614c8234495a861038e983408]),
(0x28c331084261c807611a1f8,[0x430a14c71960,0x6b131c8504e0,0x411a9cb62006,0x430a0cc7280b,0x2260d0b301ca,0x16871c4320580,0x620a9cb3200c,0x163620223a9c0],[]),
(0x28c330082261c40b2259ea0,[0x4b2050e6006a,0x4b0b9841a900,0x440b98b6a900],[0xe6b16a4a0e629062080ed80415,0x17194249da42ac6c0203cc0708,0x17194241da42ac6c0243cc0903,0x3714c95b147204406a0da40c41,0x64ac682a827231a2038e942188,0xc734e8128c520d610243842640,0xa304e55890e4b5841808383104,0x53894b4b42e40cc06108843108]),
(0x28c330484261c80561325b1,[0x10b70ce101182,0x1680b98320047,0x10b08c0c71c44,0x159d4c20cae],[0x63482585c541c6a49889001e0,0xe6b16a4a0e629062080ee40428,0x32ac02404e43352e5303a8042c,0xe428072a44d310235b03a804a8,0xb524e51a1c66840c208e840609,0xd7304808d4b390053248780862,0xe6b16a4a0e62904100ce5c08e0,0xe6b16a4a0e629062004e7c0922,0xe6b16a4a0e629062004ea00982,0xe6b16a4a0e62904100cebc09c0,0xe6b16a4a0e629062080eec1205,0xd73008110cb3a4a11a848c1608,0x658d01100aa490ec6b83a02025,0xe428072a44c310235b43a82061,0xe6b16a4a0e629062080ef02182,0xb625c150065310e24347d43005,0xe6b16a4a0e629062080ef43006,0x728d6a4a1c66900c088e903009,0x238d21600cb515c86908b43408]),
(0x28c330082243c40a6051a63,[0x806044832dca,0x1601214c71483,0x10e02d2710464,0x25b944431a3,0x18020568508e6,0x16013068238ea],[0xa63888309a34aca7080d440416,0x110d86715093916a0344a00454,0xe6b16a4a0e629062080ef80861,0x36388b33527400450a846c0870,0x5a5ae614c809143388e640889,0x8034263b88550d624b0df808c1,0x5228613018b3a50d13842c0912,0x17194241da42ac6c0243b80982,0x2025a4604c72b94342ce5c0c50,0xe09526590ea63502180ea40cc0,0x36a0e150184338a912c8641016,0x32ad82684e4339004a83cc102c,0x62b904508235a587680e54120a,0xd7314b48cc8394810087881212,0x763446411c30956a480db02089,0x620c085a981734453a43e42241,0xe634a85a48730c400a83942640,0x72900a1a1c16b126588ed83006,0xe6b16a4a0e629062080f003009,0x5190223980b7292d620880300a,0x83b444580a15258670c8783101]),
(0x318260d087200f60989bf00,[0x1227110101583,0x41231c900d0b,0x22490ae1a00c,0x414b98428068,0x1220a08c28c0e,0x226248302dc8],[0xe6b16a4a0e628c41010efc0413]),
(0x28c330082a61c40a6059ee0,[0x2e1350322d20,0x1c8584e320122,0x445a9c1621a0,0x41735641a140,0x1c34040959da2,0x16813980190e1],[0xa120ae330674ac810344a400a9,0x110d86715093916a0344a40415,0x36388b335274004550446c0416,0x44ac2e1a988380c26944bc1016,0x5625a6591c83880350446c20a8,0x24b14370567418046944bc3028]),
(0x28c330082a61c40a2259ea0,[0x162039840a903,0x1c3024413ada8,0x820290b6b981,0x1188ad7254b,0x2d00c824a9c5,0x1c3020223b569,0x10071c8b18989,0x1622202e0286c],[0x440827329a54b06b0387c801a8,0x4625c7505a5180485988800415,0x21982704e940d6a2b446c0454,0xe3a9a540c8c304024ac83c0611,0x17194241da42ac6c0243cc0903,0xa98448cad308eb43886c0c50,0x269d650b90930c8053080c10a8,0x58c85399287304a0b44c41128,0x30182c235253a9c25a0e5c20a8,0x609c0b695247286c120df82188,0xa4a0ed130c520d610383a82640,0x5625a6581c838c245084c03028,0x50a4445810e3b5835187883120]),
(0x28c330002a61c4096051a61,[0x1c802d2309c44,0x10e1882b49c80,0x12356e3206a,0x74b1c828d66],[0x5228613018b3a50d70842c0416,0x51107495cb0986d60842c0606,0x17194241da42ac6c0243a80982,0x733865584041214c6a43a8300a]),
(0x28c231084249c803611a1f8,[0x411b1c83016a,0x2262cca40da0,0x2252c6c6990e],[0x312986715643a1a10247f80cc0,0x5531c36892b218e10204543408])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_21 : OK 14 L15 (d14_0_21.map (fun x => x.1)) := bat_ok (by decide) d14_0_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_22 : List (ℕ × List ℕ × List ℕ) := [
(0x28c231084249cc03611a1d8,[0x4100d4673588,0x10371c4020589,0x1607204123587,0x226014658da8,0x22039836990b],[0xe199476150b6a441010e780cc0,0xe6b16a4a0e62904100cedc0e10,0xe634a85a48730c410284282640,0x830d47125cb69581010e8c3408]),
(0x28c330482261c40b6051ae2,[0x2b430443b940,0x161231c8500e2,0x2b131c8510e0,0x10b1046e600e4,0x820a9c0621ab,0x816004852dc6,0x4b201c86046a,0x811014c42cce,0x10b71c8148983,0x10e008e322561],[0x704c95a983434e41147e00606,0x14998269d042ac6a0383c80982,0x16810952d853106e388eec2029]),
(0x28c730084261c80563321b1,[0x620290b6b986,0xb1b1c8508e1,0x35a9c20a1ac,0x1801850b508e6,0x15156c68ce6],[0xb10d86720a9684072284b401a2,0xe6b16a4a0e62904100cd4801e0,0xe6b16a4a0e629062080f04040d,0xe6b16a4a0e629062080f080449,0xa5a4a7199a87040c208eac0609,0x2634a8591270b8061a83dc0688,0xe6b16a4a0e62904100ce6408e0,0xe6b16a4a0e629062004e800922,0xe6b16a4a0e62904100cec00930,0xa0a5876984470c0542ce880982,0xe6b16a4a0e62904100cecc09c0,0xe6b16a4a0e629062080f0c0c41,0x80952659c8a1b84c680ed00cc0,0xe6b16a4a0e629062080f10100d,0xe6b16a4a0e629062080f141019,0xe6b16a4a0e629062004ef01122,0xe6b16a4a0e629062080f181409,0xe4296728923691800983c42061,0x46b167289c81a4060a83d42160,0xe4296128923691803983cc2260,0xe6b16a4a0e629062080f1c2405,0xe6b16a4a0e629062080f202608,0xc734e81a8c522c4102443c2640,0xe6b16a4a0e629062080f243005,0xe6b16a4a0e629062080f283006,0x728d6a4a1c66900c088eb83009,0x72896a4a1c66900c184ed4300c,0x6485876a8647080542cef43102,0x64ad876a88370405408f003208,0x860d6a4b88629c41034ecc3408]),
(0x285330084261c807291b0d8,[0x225a14c00cce,0x416186a42da0,0x415196c00d0d,0x223280d63868],[0x8635265b88351ca0088da4040d,0x74916c519a87086101488809a0,0x110c065950a3b9246b048c100d,0xe6b16a4a0e629023100f2c21a0,0x2185095118d2ace07188203009,0x84b4e55894e330610108383120]),
(0x2053300842618c03603b0d8,[0x415380b6b106,0x4102cca4358e],[0xe4296128923690cc01c3cc2181,0xd3b946410a962c610083b02260,0xc734e81a8c522c410244282640,0xb60868329a7491c10143a43208]),
(0x20d330084269c403611a0f8,[0x4102cca4358e,0x41031ca43563,0x22031cb32143,0x2260d4042da6,0xe4104b48547,0xd3292510c81,0x871c4b20589,0x415b583720ca,0x415380b6b106,0x333125134e1],[0x81a96249c866b8ac004df80185,0x922d83520a76b8c1008dfc01c4,0x96b1c320968384c02a842c0521,0xb3b54540c89330410388480618,0x27298b498a321da1020e4c08c4,0x26b16a4a0e629061038d600a30,0x31154d42d89310e10388480c50,0xe6b16a4a0e62904100cee00e10,0xe6b16a4a0e629003104f202181,0x72896a4a1c66906c004df83101,0x830d8b525c769481008dfc3108,0x66ad8a488e3215c1020e4c3208]),
(0x28d331084261c803611a0de,[0x10b038670b082,0xc1acca41447,0x10b0308713861,0x2202cca73588,0x603956c22149],[0xb625c150065311a71207d40125,0x719102280ca6a42b6388800161,0xe6b16a4a0e629003104f240185,0x469d09531651880133882401a1,0xe6b16a4a0e629061008f3001a4,0xe6b16a4a0e629061008f34021c,0x373144480a80b4cb11c82c0609,0xd32dc82888c1a4e10288ac060c,0x50a12e5018b198443b4ea80861,0xe6b16a4a0e629061008f3808a4,0xe6b16a4a0e629003104e880921,0xe6b16a4a0e629003104eb00981,0xe6b16a4a0e629062080f3c0c85,0x71b588514cb23921008d640cc4,0xe6b16a4a0e629061008f400e04,0xe6b16a4a0e629003104ef41121,0xd7314b490c83880508c4b41209,0xe6b16a4a0e629003104f282181,0x7409ab7308950ca1018cfc2850]),
(0x28c730484261c80661321a9,[0x430290b3398d,0x10b01c4e60c81,0x2c02cca41467,0x160131c8190ea,0x10b031c239061,0xc5a8e11a0a2],[0xb7198118149688e82908340125,0x1200eb6a4a2519c81b08240185,0xb1850953085688e033882801a1,0x3701876a8c44882b2a0ef401c1,0x8605c33012a29c4b6908500258,0x34a986715643a0410347e00458,0x818889380c1535c55b0460060a,0xb3b54540c89330410388400618,0xe6b16a4a0e62904100cdf80648,0x549d01100ca5906d6383a00862,0xa5804808cce3b0854b44780a18,0xd7314b490c8388a100c4b0120a,0xe6b16a4a0e629062080f442025,0x2304072a5cc4114b1b43a82062,0xd4014b490ce38c251304a42121,0x72896a4a1c66918008ced42184,0x2185095118d2ac0e31c82021a0,0x9520ad5b88730c410304242640]),
(0x118e60d307200f6098833c0,[0x8360162704e9,0x2262d00224c3,0x6411c0b4b1a1,0x8362dc0125a1,0x12c020622902e,0x6410189385cb,0x222016748ccc,0x835b1a011dc1,0x64100eb605a9,0x222240c3ad03,0x4122d2c38103,0x41181893910b,0x415b0c021d03],[0x72ad49438cd20183104e900245,0x72ad49438cd20183104eb80305,0xe6b16a4a0e628c41010f6c0c10,0x551d66124646840c4384580c11,0x921d661146a6b1010384580c14,0xc42cc92154768c410388440c30,0xe6b16a4a0e628c41010dfc0c90,0xc4394d214c748c4102c8441c10,0xe6b16a4a0e628c41010f741c20,0x83316a4b8ed28403110dfc2c10,0x9519ab7150720c410304302c80]),
(0x285331084261c807611b0d8,[0x415b1c01a0ca,0x225a9c0621a3,0x10b18022231c7,0x1835a8e0120a1,0x2262cca181a8,0x225386b3310d,0x2252cc01b5cc,0x6b604e850082],[0xe2ad87308836a5010283d8060c,0x74a86e609662a0810343b00780,0xe1b04a220eb2a4c1034e5408e0,0xd4b0473288540d6103879009a0,0x17358b5250731483100f4c0a14,0xd4014b490ce38d812884a4100d,0x3311674098a4b4a10387b41608,0xd4a8664316471c410144502160,0x84b4e55894e3308100c83821a0]),
(0x20d331084261c403611a0f8,[0x415a86c020ce,0x416290b30dc0,0x4102ccc70d48,0x16801c432058e,0x1680386223027,0x225398b68106],[0xe4b16768885305401a08640125,0x3521c22912c334eb004e5c0185,0x3311ca689874a0a102c7b40618,0xb3386439448535210308180a18,0x53a189689c65106102c7d00a50,0xe4b16710c85321410348700e08,0xe599aa38d2c29041020ee00e10,0x2428cc234ab3a461038ea40e40,0x4701886a8c3484ab11cf002181,0xb60868329a7490a10383a42260,0x66ad8a488e321501038e4c2608,0x9289c33010a61c816ac8503101,0xe6b16a4a0e629023100f683208])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_22 : OK 14 L15 (d14_0_22.map (fun x => x.1)) := bat_ok (by decide) d14_0_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_23 : List (ℕ × List ℕ × List ℕ) := [
(0x602dc0260060f0a4163ade0,[0x4160c8a6a560,0x2250c8c5a5a0,0x222316a0246d,0x415106c581a9],[0xe6b16a4a0e629062080f480161,0x55b1a3424827014709838c0291,0xa018a11b909391626b0b600485,0xe6a4e62b10208c0a22ccd00489,0x9588a669c8870d8a004ecc04c1,0x72b5864106a704024ac9600921,0xe6b16a4a0e629061008f500a24,0xe6b16a4a0e629061008f540a30,0x9435873148a70c4102c9c00b20,0xc5a4e41a1c20940a334c601049,0xe6b16a4a0e629062080f581061,0x9284063b88a1a1626b0b301085,0xc58c083b8460a4a4534bd41089,0xe6b16a4a0e629062080f5c1091,0xe6b16a0a50731483100f6010a4,0xe6b16a4a0e629062080f6410c1,0x9289a63b86a22161030b941484,0x92b4463a88e1a161030b781824,0xe6b16a4a0e629061008f702824,0xe114cd1a4ea41161030ba82a04,0xe508e869466231610245942b00]),
(0x28c330482261c10a6051aa3,[0x10e02d2720462,0xe1025682b1c6,0x1680398119c82,0x45854c408ce,0x13a0cc71489,0x10b71c4101183,0x10b710e200d81,0x1c80044b38c89,0x18058544388c8,0x160608e82046a],[0xb3b4096088609503538ef80129,0x110d86715093916a0344880454,0xe429a63804c291230ac7ac0614,0xb525cd6204531023380e4c0829,0xb3b40960941338a3220ef80854,0x14998269d042ac6a0383880982,0x385a95a848718652308840e10,0x258c8c734074182a49449c2029,0x11c2b28d06229cc6a43982062,0xe4b086188072a1a15a880c3028,0xe6b16a4a0e629062080f783108]),
(0x680d302182190c3079e0cde,[0x224292c381ab,0x414300a3ada9,0x10712d200b1ca,0x22530e86ad20,0x12c0350219c24],[0x9588a0099a7221ca1b0ecc0055,0x72b589219031394102c93c0a44,0x7220cd6152e50c4102c9680a50,0xb51d0d30403125c5230ac81a04,0xa5b1a83148e48c4101cab01a10]),
(0x601dc021c180d8b80f381f8,[0x43530c14ada0,0x231192a0316d,0x611316a69920,0x620ad864b540],[0x72b588329c4188204ac9a802a1]),
(0x601dc027003078e03039df8,[0x231212a6b160,0x62521815a5a0,0x62531014ada0,0x221b16a6a120,0x231212b6014d],[0xe6b169509073142020cf540229,0xb535894106271c203149d40509,0xe698ac590ea188204a0c740521]),
(0x620d1c380018b373980331e,[0xa611c0b621c1,0xc50ac07431c2,0x22330083ada5,0x412ad88381a6,0x41620e569960],[0xb510c77358100c494149800641]),
(0x608d073801802f1f5efc000,[0x222180c595a3,0x831140b619c1,0x8312c05331c1,0x22230062ada3,0x832ac22030ce,0x2233163010ad,0x41214cc581a3,0x64118ab601c1],[0xe6b168394c10292220cf580185,0xe6b167418a10292220cf5c0245,0x53b1aa70c824840642c9280611,0x72b5841b9491190102c9280864]),
(0x680d702180190c3079e0cde,[0x10712c090b1ca,0x224300a4ada7,0x414280c5a5a7,0x1071240b629c1],[0xe6b16102928398a220cf640055]),
(0x601ce02304306078f039df8,[0x6112d490310d,0x624b161521a0,0x624ad81429a0,0x611200c4b54b],[0xb519ac291c91890101c9180223,0xb511ac4a1c7188203149dc02a1,0xa5b1a44a1c7188203149ac08a1]),
(0x601d860cc3c1e0070effc00,[0x16a10085605c3,0x23130ab69140,0xa40386b40949,0x435840c2a9a4,0x62581812a9a4,0x4353081015ab,0x435802c229a5,0x14b2802370984],[0xb534a4189c93310101c910002b,0xb634e67206229121028ad8009b,0x72b4c8189ca610204ac9a40229,0xb6352a71862290203a0abc0299,0xa4b507315cb20c410309d00e20,0xe6acc541d4920c410301142e00]),
(0x609dc020c180d8b80f381f8,[0x411992b6014d,0x411b16a024cd,0x43624c153560,0x413316a68123],[]),
(0x28c730482261c40a6051aa3,[0x2c01d46410ab,0x10b031c208c87,0x70a5682b1c6,0x2c02cca39488,0x45a9c2621a1,0x10b01c4e61061,0xb608e850464,0x1680398418447],[0x748d62280266b088538ea00129,0x43080542dc14b06a3b47cc0189,0xe6b16a4a0e629062080f7c01c1,0x72900a1a1c16b12612ced80416,0x110d86715093916a0344840454,0x36ad86281c1229071244380606,0xb4344960543300ee2144c00614,0x3409ae6114b380c90944c00816,0x91306a70101590e62b44840854,0x549d01100ca58c8d6383a00862,0x16b167289c3428860244380a12,0x128086189c74b1aa42ced80a14,0xe198051208d525670b08802029,0x2304072a5cc4288b1b43a82062,0xd180c71048e5a54543088020a8,0xa6b8453ad83424c10104442160,0x64ac682a827231a2038ea02188,0xc3002b28dc2229074b43a82260,0xa4a0ed130c520d610383a02640,0xc3044d3ac054a9041b88603028]),
(0x28c330082a61c50a2541a61,[0x101724803acc3,0x67724400aca8,0x2e4012359da4,0x805a14c088ce,0x259d4c190ae,0xb71c8818582,0x1c11a1a05a487,0x6e3844042da9,0x1c3081676a049],[0x424443a96d0958e30c4040641,0x424443ad416b8c560c4040684,0xa121870146e4ac860b44f40700,0xa121876946e4ac860804f4090a,0x569d867216910c2a01047c09c0,0xe09526590ea63503100d600cc0,0xe6b16a4a0e629062080fbc120a,0x763526591ca19501008db8240a,0x929c2372c0c4288d1184342700,0xb185095308569c4e0188343006,0xb185095118d2b8071188343009,0x7491632b0266a04e0287c4300a]),
(0x418f800363191c63a60401e,[0x223954b0198d,0xe60356222823,0x22594c7029ac],[0x31150a238e96998102cc900454,0xe6b16a4a0e628404188f841111,0xa615693b8c468c41020d141910,0x610d8a4388969ca102cf502414,0xb439496988c2840311cb842450,0xb439496988c2840311cb9c2c10])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_23 : OK 14 L15 (d14_0_23.map (fun x => x.1)) := bat_ok (by decide) d14_0_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_24 : List (ℕ × List ℕ × List ℕ) := [
(0x41e38000db070778a819c20,[0x4168d00291c9,0x226a060215c9,0xa403566128e1,0xa4035470acc2,0x410248d1950e,0x41035c92a064,0x806a0a609d42,0x568c8709962,0x1a0204e511868],[0x30342b21446424ee530cf00219,0x3014292284b32187734e040289,0x522ce93390a6346100859802a8,0xe6b16a4a0e629062080f800311,0x3015212316241947734e040415,0x30356121cc24a0ae530cf00419,0x522d2730d486b1c10085980454,0xe6b14b48cc721502080f800509,0xe6b16a4a0e629061008f880960,0x86b883524c562c4101c6001054,0x86b864508a65b12101c60010a8,0xe6b16a4a0e629061008f8c1144,0xe6b16a4a0e629061008f901160,0xe6b14b48cc721501008f8c11a0,0x93ac64509a8299c1030b381844,0xd5b88341cc5524410305941860,0x93ac835390d31441030b3818a0,0xe6b16a4a0e629061008f941904,0xe6b14b48cc721501008f941980,0xe6b16a4a0e629062080f982211,0xe62da54a84120c07418b602281,0xe114693a88b32181034d302288,0xe62cad4802219147418b602405,0xe6b14b48cc721502080f982409,0xe115233b16441941034d302414,0x5124e43350e58d8a004ec02601,0xb2392a694e8608c100cba82608,0xb2394969907130a100cba82610]),
(0x281e660300fff8070e00000,[0x6209c856b006],[]),
(0x406f8003c3c1441b2e19c20,[0x4128d4b0118d,0x2259403231aa,0x850356232827,0x2202da55106c,0x806950611d41],[0x301429228ee321a25b0e040289,0xe6b16a424412140730cf800311,0xe6b16a4a0e629061008f9c0454,0x93b56820d4e31441030d840458,0xc2392352cc769502080f800509,0xe6b16a4a0e629062080fa00a81,0xe6b16a4a0e629061008fa41054,0xe6b16a4a0e629062080fa81089,0xe6b16a4a0e629062080fac1105,0xe6b16a4a0e629062080fb01121,0x74b5037154623161008b441144,0xe6b16a4a0e629062080fb41181,0x93ac41538c520c086b0b2c1881,0xe6b16a4a0e629061008fb81904,0xe68d4b320a720981024f701980,0xe6b16a4a0e629061008fc02054,0xe6b16a4a0e629061008fc82414,0xe6b16a4a0e629061008fcc2444,0xb3394968d04130e1014b382610]),
(0x403e3009999fc30c6183300,[0xa64b5cb10141,0x404b50129c86,0xc56a54b101c1,0x410248828ced],[0xe6b10912d4101cc520cf880445,0x959487119a872861030e9c0454,0x531d6d4b94100c44430d240541,0xe6b16a4a0e3118a1010fc40c44,0xe6b16a48c48398a1010fd01214,0xd49d6530c4103944430d241405,0xe6b16a49483120e1018fd41604,0xe6b16a49cc520c41020fd81d00,0xa4b16e698a838c41010fd02150,0xa4b16e6a0e311481018fd42540]),
(0x418f8000fb191c63a667000,[0x412b567180c4,0x41694c718164,0x642b5c910101,0x6469509081c2,0x41014cb228e3,0x41398ad5806a,0x41035461ace4],[0x93b50b3148313941030d700207,0xe6b16a4a04101cc520cfa00285,0xe6b16a4a0e628c41010fdc0550,0xe6b10752cc520c41024fc40960,0xe6b16a4a0e628c41010ff80d20,0xb230a7538c868c41024fc40d40,0xa7358b31507204031246281053,0xe6b16a4a0e628c410110001150,0x82b0ca4b8eb68c41010fdc1160,0xd5b8c552507204031305a81850,0xe6b16a4a0e628c410110141910,0x80302a4b84b69cc520cfa02205,0xe6b16a4a0e6284041890342281]),
(0x40f300de07803c3c679801e,[0x18b30022195c4,0xa66006412da1,0x83035863aca8,0x41038cc4956a,0xa65a4830b1a2,0x18b29c41199c4],[0xe694831316102928398fe00045,0xe68c410258b414c7228e2c0055,0xd7040c58c45220ea498fe00105,0x74840e50c485b485330d900115,0xc6948e504031250732c6840133,0xa5948e30c41031076a4aa40135,0xa58c4e494c102187234ad00145,0xd704073250b5304520cfa40155,0x93a16313941014cd230d900445,0xe6b1631292838406290ffc0451,0xb50c810384531dac424a8c0455,0xd62121038ca58c4521c680045c,0xd72d096040311c85328e2c0505,0xc6a96e304084948311c6800513,0xd720ea48c4c598a1010ffc0514,0xa594ce10403231076a4a8c0515,0xe6ad4941cc10148c10cfa40545,0xe6b16a4a0e628c4101102c0550,0xe6b16a4a0e6284041890380551,0xd718a83a92c590610090380554,0xb50403138c521dac424aa40c45,0xd60c410394521cc942c6840c4c,0xc72503104073148d52c5ec1031,0xe604073148312d494347101033,0xa60c4521cc1021cd4ac3341035,0x17148312d473358940050c103c,0xe6948312d810254831cfe01045,0x93840313948311ac2aca2c1055,0xe69cc52258b40c41028e3c105c,0xa5948e48c4102187334ac81105,0xa4040b71cc969483130aec1113,0xc7148b48c4d31d41020a6c1114,0xe68c4b5040941ccc214fec1115,0xe6a50c59cc520c410290581130,0xe69ccb514831040c4250181131,0xe69ccc594831292102105c1134,0xa58c4e494c102187234ac01145,0xc70c4b494cd21d41020a641154,0xd71ccc5148102163124a7411c4,0xe6ad4941cc520c410310681303,0xe6ad4941cc520c4103106c1330,0xb504031392521cc8634ac82045,0xd714873250b5040313106820cc,0xd7040b60c45220c951cfe02105,0xb504053392311c88634ac02145,0xe684052314730c485a4a742341,0xe634c312d2520407520a6c2441,0xd7250102d4313087314fec2445,0x8525a732dc100c45230aec244c,0xd72d096148730403128e3c2503,0x74a0ce50c41030a46aca2c2505,0xe6348532d2310407520a642541,0xe09ccb50c452250d60050c2c03,0xe61cc100c494354522c5ec2c04,0xc50407314831352872c3342c05,0xc70c4521cc10250b5347102c0c,0xd7148733169404031290582c40,0xd70c45231673040a4a105c2c41,0xd70c4522d47331010250182c44,0xd714873250b5040313106c2cc0]),
(0x460e1c007b67730c9803300,[0x22034a921903,0xa63b04970500,0x223b4c919504,0xa649c0c121c1,0x41034a821923],[0x311c8e3358542561028a200057,0x521cce4358312561028a100147,0xe6b10920c4b50407314f840451,0xe6b16a4a0e310406290fe40541,0xe6b16a4a0e3118a1010fe80544,0xe6b16a4a0e6290610090042054]),
(0x478207031bd95c03260401e,[0xc70346909102,0x83030c871d25,0x834a0ac301c7,0x2202ccd71d45,0x63a04d18544,0x64030c971d05],[0xe6b16a4a0e628c41010fec0053,0x93b483104c50216e530d6c0055,0x93b483104c50216e530d580065,0x93b4835a0c51040e530e200151,0xe6b128104a402d4730cfa80225,0x86b9422996c38c8102460002a4,0xe6b16a4a0e628404188ff00511,0xe6b16a4a0e628c41010ff40550,0xd49cab7288860c41018d240d80,0x86b9493158b2040311c5fc1150,0xe6b16a4a0e60948310100812a0,0xc719496aca44040311cb5c14c0,0xe6b14b424c520c4101cfe41510,0xe6b16a4a0e628c4101100c1540,0xe6b16a4a0e628c410110101580,0xd5b90731549204031305d01910,0xd5b90731549204031305a01980,0x93ad4e434c520403130b401a80,0xe6b16a4a0e628c410110201c10,0x93adca6a0c520403130af81d00,0xc514ee5a48868403118d3c1e00,0xe6b16a4a0e6290620810242015,0xe6b16a4a0e6290620810282025,0x53b9483308d58403124cb0202c,0xe62d49119072b403204b542205,0xe6b16a4a0e6290610090302224,0xe6b16a4a0e62906100903c2a04])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_24 : OK 14 L15 (d14_0_24.map (fun x => x.1)) := bat_ok (by decide) d14_0_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_25 : List (ℕ × List ℕ × List ℕ) := [
(0x403e7001999fc30c6183300,[0x410350429c66,0xe80304470469,0xc5035cb0a542,0x220248830ce5],[0xe6b16a49cc520c410210180133,0x9390ce6ad0560c41028d640153,0xe6b1615250311cc520033001c3,0x432d421a5c76a0a1030e980254,0xe6b10912d4101cc520cf900445,0x959487119a872861030ea40454,0xe6b16a4a0e31040629101c0541,0x82b1c92194311d61034fdc0c44,0xe6b16a0a50731483101040120c,0xe6b14b20c41025073150101405,0xe6b16a49cc520c41020fd81d00,0xe6b16a48408398a41890442015,0xe6b16a4a0e6290610090482054,0xe6b16a4a0e628c4101104c2150,0xe6b16a38c4532081024fe82214,0xe62d493b48530403120b1c2250]),
(0x418e070c18de5f6cb804000,[0x642b047004ce,0x22395a021923,0x833940c099c2,0x22300e440cad,0x220348740cc9,0x6438585301c2,0x4131d0d20123,0x4101d0d2a4c4,0x220348640ce9,0x2238da628104,0x64398ac101c1,0x833b025309c0],[0x9594e443943119a1030ed002a4,0xe6b16a4a0e6290620810500415,0xe6b16a4a0e6284041890540451,0xe6b1093984102d4520cfb00485,0xe6b16a41cc520c41024fd00a60,0xe6b14b3150920c4101cfe81450,0x82392d61cab504031185a41850,0xd5b94941cc5204031305981860,0x93ad4e3150d20403130b441a20,0x93adca2990468403130b481c10,0x93adca315a820403130afc1c40,0xd710e93214b60c41014f601e00,0xe6b16a4a0e6290620810742085,0xe6b16a4a0e62906100907820a4,0xe6b16a4a0e62906100907c2114,0xe6b16a4a0e1314831010902510]),
(0x580e700078790c3079e0cc0,[0x410350b22543,0x1074b04b0054e,0x414b4eb22143,0x225a5a03a888],[0xe6b04102d4941cc520cfb40055,0xe6b0c712969184042a0f8c0251,0x95944a199a7221c1030db40454,0xe6b1073148b50c41024fd40e10,0xe6b1615250731483101080210c,0xe6b16a4a0e3118a10110842144]),
(0x403dc0219980f0f01e7b300,[0x2b1006432545,0x641012a6ad81,0x41590a3525a0,0x220352432865,0x22590a0499a3,0x1620808928d46],[0xe6b16a4a0e3104062910600141,0xe6b16a4a0e520c410190640143,0xe6b04a5a461018e42a0f940145,0xe68d2a5990538404130f700151,0xe6b16522923104083990700341,0xe6b08312d41025073150200445,0xe6b10732d4520c41024fd8044c,0x93ad810394532083134b480454,0xa6150b49dc310406234d140541,0xe6b08b5250311cc10150140544,0xc514c101dc312d24434d3c1045,0xd710a311d2642961030f601054,0xe5b1a94148311cc10285e42700]),
(0x413f800c1b61700c9803fc0,[0x41691001a547,0x6409d4b0098d],[0x610d4c39568704044b4f500451,0xe62cad41c8950403118bac0550,0xe6b0c520c4b5250101d0041054,0xe61da65a50311481028a6c1143]),
(0x414f800f03191c03266701e,[0x223954b0198d,0x41594c7629a0,0x63a16a689c9,0xc03a9280b5c2],[0xe6b16a104850250730cf980245,0x9594cd4384101c8a1b0ed40285,0xe6b16a10485024663a0f980425,0x710d6541944625c1034f9c0454,0xe6b16a4a0e6290610090880514,0xe6b16a4a0e628c4101108c0550,0x93b568538c520c41030d8c0560,0x80302a398a41a5c25b4fa00a05,0xe6b16a4a0e6290620810941015,0xe6b083104e602d494150281025,0xe6b0834a04102d473150741085,0xd71d285a98428403118fec1150,0xe62da1314830292811cb2c1205]),
(0x414f800363191c63a60401e,[0x22594c7629a0,0x223ac053358a,0xe03356222823],[0xe114693a8c8684045b0d3002a1,0x313566391282b941030d180464,0xe6b0835a8e61040941503010a1]),
(0x540e3030606130c079e0cde,[0x83699404adc5,0x415a1203b58a,0x14b0350221c23,0x1a902ca409862,0x1605046d11128],[0x959441019a7221ca1b0ebc0055,0xe62c83134a951d01018ba80154,0xb239821a54d28407418ba80251,0xe6b16a4a0e628c410110980450,0xb239821a92d30408394ba80451,0xb339822a92d1a08101cb380454,0xe214e96a9010198312ccb00544,0xb439843a92d30403114b840550,0x5235093996313941030cf80644,0xc5b9a9518a8384031110981050,0xe62cc51346a4840821cb381051,0xe62c83134ca4a0e1014ba81054,0xd4148748c465840e530cf81111,0x53b88d4840a40c4662ccb01211,0xe62d07234ca48c41014b841250,0xb3b9844292d30403114b8c1450]),
(0x443e303019990cc06183fc0,[0x22680645250b,0x83100e84858d,0x411a92d41167,0x1a902c6129046,0x411b50449c0b],[0x51254009c866a1cb1b0ec00055,0xe6b161525073148310109c090c,0xe62cc51346a4a08101cb3c1054,0xe6b16a48c48398a10110a01114,0xe62d07234ca48403114bac1250]),
(0x413f80039b61700f9e03300,[0x41390cd1940b,0x470b56428066,0xe20b48332c05,0x413808b28d46,0xe2090cd59403,0xc56a00911dc1,0x8309d4b1018d,0x641280b69d81,0xc569d09081c2],[0x93b50b3148e50403130d740213,0xe6b0835a8410250731503c1085,0xe6b16a4a0e3118a10110ac1144]),
(0xfc33de1f863c3c6180000,[0x83100a638588,0x22200e830d45,0xe81012a205c3,0xa62016c08da2,0x64088c542c07,0x41190e832405,0x4138d4822405],[0xd4948858c4e50407330d780113,0x96a1652394311cc1030d78044c,0xb7292d3040311188394b9c0505]),
(0x28c330082243c40a2459a62,[0x24008cc6a14e,0x222dae5046c,0xc22cc8104ea],[0xd4ac6828547638c0208e9401a1,0x5525c4601063b5611888780416,0x9380a85b84c30c8d0a83980684,0x46384b1b528384c02a84a40870,0x45a5a3604c72b940408ef808e0,0xb521c33008d2844c3a43b80903,0x263488524233956603842c0912,0x1639285348b38cc22807f40a30,0x305c46156a3b5091888780c50,0x599a33952172882620f440c88,0xe09526590ea63503100db40cc0,0xd4004b190cc3852e2a84a41016,0xd4ac2828d47638c2200e9c1121,0x63522585c540ce65108901130,0xd58928504cc38c8e2807f41212,0x4a986705623910369447c1230,0xe6b16a4a0e6094831010a42089,0x46b16a49d06081c3288d482181,0x450d265b901634e5100db42406,0x5089a33808b72926620f44240a,0x763526591ca1150008cf202488,0xe634a85a48730c400a83982640,0x1381a36114b2b8c9408ef83006,0x1380682b4c96394b208e943101]),
(0x28c330082062c50b2451a20,[0x1208cc6a0ae],[0x96b1c8209663802351442c0055,0xa5a5cc09447418646803a4080b,0x9521cc59006394236884340813,0x4296c7052329c866884341029,0x24ac2c70d44320a76803a41031,0xb634887052301c4651442c2089])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_25 : OK 14 L15 (d14_0_25.map (fun x => x.1)) := bat_ok (by decide) d14_0_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_26 : List (ℕ × List ℕ × List ℕ) := [
(0x28c330082a61c50a2451a61,[0x1c14012321dab,0x1070acc01a58e,0x6e0ada03a448,0x805b028538c2,0x1602090e6046a,0x1c008c8b4a047],[0x63426411c91156a38cea000a9,0xe6b16a4a0e6290620810a80609,0x424443ad416b8c560c3c40684,0x433807604ab408695344f40700,0x46b1c30896a394084984340701,0x433807684ab408695304f4090a,0xe6b16a4a0e6290620810b00c88,0xe09526590ea63503100dac0cc0,0x66ad82480e3728242a08301029,0x2b96430c4d48587520e901121,0xe6b16a4a0062906209cfbc1228,0x450d265b901634e5100dac2406,0x83096a4b86d290ec0810b0240a,0xb09444380c86b94960c3c42640,0x44a8264016c115cd38cea03009]),
(0x660082d307161424287ce00,[0x4120d2c720a0,0x22490ac4006a,0x222246c500a8,0x2223143038a9],[0xb4b48c118e572861020e54082c,0xc7250a69167198410147f408a8,0xd70ca85b04951cc10104180d08,0x83156768d4c711210087fc2414]),
(0x28c330082a63c40a2651a28,[0x1a102545708c3,0x603856e4a045,0x509d464b583,0x40535640b1c5,0x2568cc9128e0,0x2568123508e6,0xe1890b09c8d,0xe04a0a670583],[0xd21d285146c5982013885001a8,0x6090ee514035a588134e640416,0x599a33952172882430f440454,0x301122534e65942e6203cc0710,0x5390131d226ac652304b00870,0x9198885096c3940d0b83a80912,0xe6b16a4a0e6290620050b00a12,0x81182a19d256b1c402cef80c50,0x66ad82494e37282402082010a8,0x5248d61d0609563138e5c1128,0x369d64329854844e020e7011a0,0x8305c462caa19c091348782188,0xc5390131d226ac652004942241,0xc1b9653a0416a5462007d82406,0xb014493994d1918e0a03842640,0x94044b1b485638c70284c8300a,0x44a82641d6c115cd00ce943088,0x53894b4b42e40ccc0108803108]),
(0x28c330482261c4032451e28,[0x2b031c850ce2,0x208d45731ab,0x371c4142ca9,0xe1a04b48487,0x180590e8104ca,0x161c454286b,0x740523638ab,0x83b98b48483],[0x830dcd62c0a284e9208e5c0017,0x8634665b88a284e2480ee00055,0x63482585c5428e648c8900154,0xb525cd620e628403208e5c0851,0x429c0b19928731a11284c40870,0xd29c4b1a4c8638810284c408a8,0x172982498ad190eb020f7808e0,0x4296c6852329c86138434090a,0x26348852423395660384340912,0x5248d61d0609563708e5c0c88,0x64040b191a5731271284c41016,0x7635225b8255200620c8902188,0x730c8d6016a09509708e5c240a,0x763526591ca09502180ee02488,0x66ad82484ee190aa020f783006,0x94044b1b485638c70284c4300a]),
(0x318260d047101724287ce00,[0x411b98502d24,0x2261509181cb,0x412b1c958103],[0xc3382500d2d4288b11c864002d,0x6344b0b8a819cc44a889000a9,0x24ad8e1a886414e10343a40603,0x49025628cd40dcb11c86408a1,0x24ad8d1a886414e10383a40a14,0x64ad0550ce463441038e9c2310]),
(0x501cf01e3c70003871c1df8,[0x1091a8070adc2,0x624040b3a5aa,0x614ac02429a7,0x4158d0901d4d,0x12809c0a58dc2],[0xe6a56810407330a41a8e38020f,0xe69d06291410312312cca4024b,0xe6a0e66148312c20524c9802c9,0xd72d4941cc520c410300f01207]),
(0x601d0e3801803f3f7ff8000,[0xa61900b609c1,0x433040c595a4,0xa61ac04131c1,0x613300222da5],[]),
(0x13e2f001fe0e38380e38000,[0x8601423409a7,0x430b8cd4900a],[]),
(0x107ce6133fc000070ec6000,[0x23100853ad46,0x62004c72b544],[]),
(0x43c003c7f9feffff0000000,[0xc82140710da1,0x644040229dc6,0x44184e671500,0xa641c820046d],[0xd720e648820628a41acc9c0117,0xe68820620e62a9241acca00133,0xd720e65b04101483524c9c0171]),
(0x28c330082261830861592e6,[0x224112e601ab,0x41221ae5812c,0x41201c832d2c,0x22221ae6192b,0x44038c15b1a8,0x872c4418587],[0xe6b10912ce628c81028d442608,0x548d443898e434c102c854300c,0x728d6a4a1c66b081008f683104,0xe4b1686888531c610287903208]),
(0x28c330002a61820961516e4,[0x2b410e010d4e,0x10e0886059d24,0x1c140c80389ab,0x10b71c8018981,0x801058b6a14e,0x40221ae6052b,0x33852e5a1aa,0x1c15906011da8,0x2b41c8070943,0x161700e312144,0x1c8588e020d21,0x71ad280b98a],[0x929d4670568634430104480413,0xa6b8453ad84424c100c44804a4,0xe59925089ac51c68200e580609,0xe09526590ea63503100e580cc0,0xa6b8453ad83424c10104482061,0x929d4670568234430304482098,0x932dc12906c521a7100e582182,0x9285cb3090a60ced200e583005]),
(0x28c330082a61830861592e4,[0x1c11256869060,0x10e58c4101127,0x222350e32d20,0x2e12d2868064,0x24058472cc9,0x2e41122181ab],[0xc395c45004d4a1630983cc0413,0x1224e8508a3339805b47ac0605,0xb3b486009492858e40c8640609,0x4715876a8c34ac01120ed80982,0x9429a53902c589c600c87c1114,0xa5a5ae61067408a00984c41205,0xc395c45004d321630a43cc2098,0x8634260392a290e258c8642608,0x12a44e600e3435645184c43204,0xb625c85006531c820b47ac3208]),
(0x28c330002a45c40961516a5,[0x205b8a341da4,0x1c04052359da4,0x1600a0a770d84,0x872d2720d81],[0xe429672a44d304830303b800a5,0xe6b16a4a0e6290620810b400a9,0xb521c33008d284474b03b800e1,0x24a8ad3b164705061808000154,0x929d46705686344400c4480246,0xe6b16a0a507314831010b80609,0x36b0e50ad06481ca208ec00611,0x5a5ae614c809147188ecc088a,0x86342a4b88628ce202ce7c0930,0x30a587688c42a14e02ce900950,0x635c32a48a088e642ceec0982,0x3024282b4c76394412cebc09c0,0x15950450da2338e903038c0a42,0x2025a4604c72b9481acebc0c50,0x662923021642b8470b4e300c88,0xc0b9251354658d043805900cc0,0x35a4a70b4c86114e008ecc0e08,0x8635260b88a288e302ceec0e10,0x285cd62d0648cea208ebc1015,0xc4846e281446a0c712ce901114,0xe6b00a4a0e628c820ace7c1130,0x82ac29300e2539a41b038c1206,0xd4ac0708d48610ce288ecc1209,0xe6b0060a0ea288834aceec1211,0xb635c3308870950a4810b8208a,0x46b16a49d06081c5188ec02182,0xb521c33008c284474b43b82424,0x86342a4b866290e25810b42428,0xe429672a44c304830343b82460,0xd704e51310658d444805903005,0x9530c72844403963434e303009,0x54ac6e60148090c7688ecc300a,0x96b103280ea0888672ceec3102,0xd4804828d47638c40acebc3104])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_26 : OK 14 L15 (d14_0_26.map (fun x => x.1)) := bat_ok (by decide) d14_0_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_27 : List (ℕ × List ℕ × List ℕ) := [
(0x28c330002a45c40963512a5,[0x50b4e352d26,0x202adaa19887],[0x17194241da42ac604b03b80063,0xe6b16a4a0e6290620810bc0071,0xe429672a44d304830303b800a5,0xe6b16a4a0e6290620810b400a9,0xb521c33008d284474b03b800e1,0x34a986715643850d1008040154,0x15950450da2338e90303b80243,0xc0102932ce56b9421a03940286,0x32898b091064a8ed7010480609,0xe6b16a4a0e6290620810c00611,0x5250c11dc408d662b44940684,0x635c32a48a088e65a0eec0922,0x3b4811a849719654308340930,0x620ceb695227002a4308340950,0x27158769944080695a0eec09c0,0x1639285348b38cc51008040a30,0x3025a4608c72b9480acea00c50,0xe6b16a4a0e6290620810c40c88,0x50ad243b94810ccd600b3c0cc0,0x35a4a70b4c86114e008ed40e08,0x4b14542c81308676b87d40e10,0x45a5a3608c72b9480810c01015,0x25212361c24300ab6b87d41114,0x349c265b50a1148e600b3c1122,0xe6b00a4a0e628c820acea01130,0x34094b4988e081872b44941206,0x45a5a3608c72b9480810b42043,0xe6b16a4a0e6290620810c82409,0x763526591ca1150100cf182488,0xa604a7134c848d647010483005,0x45a5a3608c72b9480810c83009,0x54ad886854e11cc400cf18300a,0x45a5a3608c72b9480810c43102,0x42856a4b90660ced008ed43104]),
(0x87ce6133fc000070ec6000,[0x61508e6281a4,0x61128072b4c4,0x2351c823140d,0x61508a430167],[]),
(0x28c330082a47c40863512ac,[0x2d0254671443,0x2900c4d399c5,0x26912e50506,0xe4a1a218487,0x29695c0308e3],[0xd4ac6828547638c4008ea801a2,0xe429672a44d304830303a001a4,0x599a3395217288c408f4401e0,0xe214e600d2a6050d12d0bc0243,0xe6b16a4a0e6290620810cc0251,0x69d6112184538a9198878060c,0x5189c9605663b5040284b00614,0xe194ea011266050d12ce940862,0x46384b1b528384c50284b00870,0x912cec6b8255208019887808e0,0x662923021642b847684e300922,0x86342a4b88628ce202ce840930,0x1350450ce1315895b84380950,0xe6b16a4a0e6290620050c40982,0x2415a4619470a4605b8eec09c0,0x1595a460d02324ee0283c80a42,0x32ad42404e4325ae0303a0102c,0xc3b4c95a86471420408f44120c,0x2485a460d472b8c802ce841414,0x634aa42483098e25b8eec1608,0x9521a71148c30c205b84381610,0xe6b16a4a0e6094831010d0208a,0x46b16a49d06105c500cf0c2182,0xd01ca9204c860d4e12d0bc2241,0xd01ca918548610ce12ce942604,0xe634a85a48730c410283c82640,0x54ad886854e11cc400cf0c300a,0x428d6a4b906604ed008ea8300c,0x70254b638622a086684e303404,0x24ad87691432a0ce0050c43408]),
(0x530203118261c00c611b2c6,[0x415b58851120],[]),
(0x530203518261c10c6113685,[0x8b60c403a141,0x2760d20220ab,0x10c21c400ad23,0x830adc043147,0x6121dc05b0a8,0xe80ad20231a3],[0xb3384c68d2a2a0e1200edc0055,0xb4a86811007730a60b44f40068,0x2428695b0a7710060b44f400a4,0x672809584a7410626344f40421,0xd638e50a04a3112b180edc060c,0xa42407291c36056d1184340868,0x53a40850563611cd11843408a4,0xc69dc2290265216900ce7c0982,0xd625c850963390050984340c21,0x12b8ec6912a3204b180edc14c0,0xe6b16a4a0e6290620810ec2122,0x511dcd621665102900ce7c280a,0x511d6a4a1c66802c20ce7c2901,0x5225c23050a60ced02cfbc2902]),
(0x288f30084249c81047a22e6,[0x2202cca3b584,0x2201d4c21969,0xd324a30a9c2,0x92350e11c61,0xb3b1c8090a2,0xc52c6511901],[0x932d836890a710a101c41800b8,0x763446411c32ad21028db00164,0xd530893096871ca100ceb401a4,0x96b16733868114810283d001a8,0xe6b16a4a0e62904100d0a401e0,0x46b10311d664b8a1028db00618,0x55a5a4608c77290100d0a40864,0xe219476150b6a44100ceb408c4,0x51218b6a46e39881028db008e0,0xb635c3308872a1410250b80924,0x5719886a8e458c410250b809c0,0x2599a56110349dc10283d00a44,0xe6b16a4a0e6290610090d00c90,0x432d83688e5721210283d01038,0x24ad8769544419c100d0a41218,0x26b0c772d03510a10250b81610,0xe634c45954848c4101c4182244,0x8635265b88a11ca100d0a42608,0x2628c8234e92adc100ceb42610,0xe634c85a4a720c410283d02640,0x53118b53927121a100ceb43018,0x8635265b88a19ca10090d03104,0x9409ae614cb20ce1028db03208,0xa339a46146811d610250b83408]),
(0x630103091a27cc00469f01e,[0x54b9a118944,0x1202b468090e2],[0xe6b16a4a0e6284041890d40481,0xd72d4941cc520c4103063c1190]),
(0x66011800f83ff8070e39c00,[0x85034e919902,0xa4039071a4c2],[]),
(0x6601031304a00363a66701e,[0xa072847185a4],[0xe6b16a4a0e628c410110d80540,0x4199204284e69ca162cc000815,0x611d252298e68d0102cbcc0854,0xd72c2c5250730c452010641250,0x85918e525a628c4101cb8c1310,0xa7358b41cc520c410245d01910,0xa58500118872a5a37309602015,0xe69c8c4a16a28c410190202250]),
(0x660100d304881878a819cf8,[0x224ac60429cc,0x22029881ad2e],[0xd62c293a046510037150b400c9,0x3410ac3292e104075b4f9802a1,0x3410ac329c9104075b4f8002c1,0x5385201208a1b9a65b0d0404a1,0xe6b16a4a0e6290231010dc04a8,0xd189cc5a0a7225410188b00530,0xe6b16a4a0e6290610090e00540,0xe6b16a4a0e6290620810e40541,0xe6b16a4a0e6290610090e80550,0xe6a1634b0e5311410090e80560,0x7299025a48a1b9a1030cfc05a0,0x3428a031122705875b4f980815,0x3428a0311c2485875b4f800845,0xd620203ac4a311237150b40849,0xc5396d31c69104042a10e408c1,0x53a12d10483538065b0d040c11,0xe6a1614b0e5311431010dc0c18,0x72a50d32c8372841030ce40c88,0x72a50d5988353841030cfc0d10,0xd72c4c524c541c61010f701054,0xe6b02b52507314831010f01244,0xd7244352cc829d81010f701260,0xd728435b0e9320a1010fc012a0,0xe6b16a4a0e6290610090f81304,0x55898e525a3410e1018b381380,0xd730455a8e64a061010fc01814,0x55a587509a8191c1018b381904,0x37358b52507314810085a81980,0xe6b16a4a0e6290620810fc2015,0xe691231050629c0a5b0f482049,0x93918d40dc551961008b482054,0xe6a1634b0e5311420810fc2221,0xe6b16a4a0e6290610091002244,0x938d8b411ca299a1008b482260,0xe1b1ab52507314810085dc2403,0xa61905104833b80b4b4e1c2409,0xa60500118e470cab4b4d2c2411,0xa61905104ee20c0b4b4d2c2421])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_27 : OK 14 L15 (d14_0_27.map (fun x => x.1)) := bat_ok (by decide) d14_0_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_28 : List (ℕ × List ℕ × List ℕ) := [
(0x66011810c428031b2eddc20,[0x410106d5b0ae],[0xa40165239221b1a70983b800d1,0x53304e3a50a6ac61010ba802a8,0x62898e5212768d61010ba80344,0x538520120cb22983734d040489,0xa599043b5892b8610085a404a8,0xc5396d398a44a0610090e00510,0xc5396d398a44a0620810e40511,0xc5396d398a44a0610090e80550,0x81b96d394c44b1410090e80590,0xa62dcd214c748d010090e00830,0xa62dcd214c748d020810e40831,0x72a4205990223143734d040845,0x81b96d394c4131410250e80870,0xc5396d398a4120610250e808b0,0xb520c44b1a728dc10085a40944,0xe6b16152507314831010f40c03,0x53a12d088cb2006e530cc00c21,0x53a12d1056620c0e530cd80c41,0x72a50d32c222006e530cd80c81,0x72a50d5984120c0e530cc00d01,0xd7146031d4413161424cd01089,0xd7102c52cc7495031010141214,0xd708ac52cc748d01010f941218,0xa1b44e3a4c85b0a1010fc81288,0xc5384d398a44a06102d0f81304,0x35898e52507698a1010ba81380,0xc524205a0c221ca3734d041881,0x2720c548d643b141034d341904,0x3720c44b5872ad410085a41980,0xe68ca0228e612d81424cd02045,0xe6944c3996a4a061010f942214,0xe6848c3996a4a0a31010142218,0xa609cd214c748d0102d0f82228,0xc2b44e399285a861010fc82244,0xb1b04e3a12a694c1010ba82260,0xa6190520d693b841034d342428,0xa605201190b214e3734d042441,0xe199043b1a92a9610085a42460]),
(0x60c1031c0680033c9980cde,[0x22035c862d27,0xe072849185a4,0x1006a829289c6,0x83029663b0ae,0xe3a82918904,0xc5029846ac68,0xd42829288e6],[0xd639263a902590030943b80115,0x7299022298b48403734cfc0491,0x81b96d62447298810290e80514,0x621d055a5ae50c41030cc40590,0x53a0c22314102d23734cfc0845,0x81b96d52445390c10310e80914,0x4320e55b52313941030cc40944,0xe6b16152507314831011080c03,0x53a12d20c410196e530cd40c05,0x72a50d208665840e530cd40c11,0xd7202c5a54730c45200fd81340,0xd72cec524c5204031210701380,0xc520c2214eb48403734cfc1811,0xd4a0e5590ce50c41030cc41910,0xe69d6c51921014831210702340,0xe6850c5a92311cc5200fd82380,0xa6190221ca102d23734cfc2405,0x969d055988313941030cc42504]),
(0x6c01300198663c3c79e001e,[0x10752c20609c9,0x14943020389ab,0x2203948324e5,0x22034ea32125,0xe8509604b1c1,0x12a4002261dab],[0x4198aa424e1031ab138c100145,0xc68964721271a8a10190b80154,0xe6b16a4948838c410191040510,0xe6a16960c47298810290dc0514,0xe6b16a4a0e628c410110f40550,0xe6b1673148a48c410211080710,0xd72d852292838c410191040850,0xd72d0312587298810290dc0854,0xe6b1673148a40c4102510808d0,0xe6b16951d0620c410150f40950,0xb7358941cc520c410285e01b00,0xe5b1a73250520c410285e024c0]),
(0x530203118247c00c611b2c6,[0x10c21c401852b,0x41030ce42924,0x227112c3010a,0x414b9a662140,0x41021c46a989,0x8060c2e4094b],[0xd638e5121665102048ce700609,0xe6b16a0a5073148310110c060c,0xe6b161525073148310111009c0,0x33388d609683a4202a842c0c21,0xe6b16a4a0e62906100911411c0,0x5202d62ce62b8821a4e701481,0x33248e6a167530a100910c14c0,0x3115c950566381046b047c1601,0xc6888b30d2a2a0e1038edc2130,0x95316d710662a0e1009114220c,0xa0b16d7148732503101110280c]),
(0x207f660300cff8070e00000,[0x4128cc7201ac],[]),
(0x63010c085c17c030163ade0,[],[0xe6b16a4a0e6290231011180058,0xe6b16a4a0e62906208111c0061,0xd72d89518a83906208111c0091,0x41a0e1019454b9a262cbe400a5,0xb531a971cc520c410205b00584,0xa5b58e4948730c410205b00a24,0x4198a1021474b9a262cbe00c05,0x270d2b5350431ca10309981184,0x97358b51cc520c410205b01884,0xb5348e1250331ca10309901a04,0xa58d2e110cd41ca10309982224,0xe4b1aa5948730c410205b02424,0xe111ab5250331ca10309902504]),
(0x530203118247c10c61132c6,[0x10c21c411812b,0x1883912158043,0x414a00c3388d,0x414b90063486],[0xb180a20a1aa4988c3b83880069,0xe305a55a8e220d206203cc01a4,0x6729240046229dab6203cc0c22,0x8500a7119ab2052c1b8da41482,0x1290e950d666b10e10111414c0,0x508d0d711864acea101114280c,0xa419246002b3b4a21b8da42904]),
(0x630103091c47c00c469c31e,[0x140718a1189a4,0xc0539a218524,0xe328221a4a4],[0x5388c01850a62d24734cc00065,0xa5a187325ae28c410105ac006c,0xe6b16a4a0e6290620811200085,0xe6b16a4a0e628404189124008d,0xe6b16a4a0e62906208112800c5,0xa49d862a16e68c820051280445,0x62b0ea4a16e690620811280485,0x72990c52d2310404734cd40541,0x72ad04724cc50403134d100590,0x62b0ea4a16e68c820051280845,0xa49d862a16e690620811280885,0x53a0ca604401ad24734cc00a05,0xa5b58e2a50730c410105ac0a0c,0xe6b16a4a0e628c820051280c05,0x72a50312ccc50404734cd40c11,0xe6b16a4a0e62840410d1240c41,0xd7312852ca720403118c501160,0xd731285156438403118c801190,0x47196c5250728403134d1011c0,0xc520c72ad2310404734cd41841,0x4721672a4cc50403134d101890,0xd7152722d8850403118c501a10,0xa61905384401ad24734cc02405,0xe2b1aa5a50730c410105ac240c,0x7224ad72d8850403118c502510]),
(0x6601071304c01363a66701e,[0xab61040485c3,0x645a5c061548,0x18b2806911101,0x645812873145],[0xc6b9052254659c03104eec00a5,0xe6b16a4a0e628c4101112c0150,0xe6b16a4a0e6284041891300151,0xe6b16a4a0e6290610091340154,0x4394cb6a9c848403130b740350,0xe6b16a4a0e628c4101113804a0,0xd728435b0e920406414fc004a1,0xa1b44e3a56c21901014fc804a4,0xd72d03104e5025862290fc0825,0xe6b16a4a0e62906100913c0854,0xc5384d31d23590a10210f808a4,0xe6b16a4a0e628c410111400950,0x72a50d32c831040e530cf40c81,0xe6b16a4a0e628c410111440ca0,0x4394cb5350e60403124b741150,0xd72ccc52507204031150601250,0xa625ae3150720c4102d0981310,0xa7358b41cc520c410245a01910,0x57358b5250730c410105e81980,0x92a0eb1354e61803204b302025,0xe6b16a4a0e62906100915c2054,0xd7248353106104072acf7020a1,0xc510c55a4ee68403120d3c2250,0x549d0b3354e20403130ba022a0,0xa6190520cee12d21034d382424,0xd724e5520831040662ccac2481,0xd724e5520cc20c4102cc0c24a0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_28 : OK 14 L15 (d14_0_28.map (fun x => x.1)) := bat_ok (by decide) d14_0_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_29 : List (ℕ × List ℕ × List ℕ) := [
(0x63010c085c0fc030163ade0,[],[0x185672992242984734cd80059,0xe6b16a4a0e6290620811480061,0x8194cc51dcb209210350e80063,0xa49d862a163200227351280071,0xa4ad8e69d0530c820811480091,0xc518a81b8e45a4410350e80093,0x72ac201a4c813144734cd800a5,0x62b0ea4ad041840273512800b1,0x531d8950c885802273512800d1,0xe6b0600a0eb218a24a912800e1,0xa5992521dac438610085b80458,0xa08531c6c5b9a25251280461,0x62a081031671b9a25251280491,0xe6b16a4a0e62906208114c04a1,0x53912270d065a981034d0c0548,0x72990c5256110064734cd80581,0xb531a372126390a10085b805c0,0xe6b16a4a0e62906200514c0851,0x62a081031671b9a24a91280861,0xa08531c6c5b9a24a91280891,0xb524c42a18d38dc10085b808a4,0x53a0ca6082b48c04734cd80a11,0x72a48e12cc81b141034d0c0a24,0xa5b58e19cc9414810085b80a30,0xe69cc41a18b2a9220811480c01,0x81b96249ca6231410350e80c03,0xe6b0600a0eb218a25251280c11,0x531d8950c88580226b91280c21,0x62b0ea4ad04184026b91280c41,0xa49d862a163200226b91280c81,0xd7312852ca419c41018c541148,0x85258d71563208e1018c541184,0xc52c627250621ca1034d0c11c0,0xc520c72ad2208c04734cd81841,0x2724853a06b33141034d0c1884,0x37358b52507314810085b818c0,0xd7148712d891a141018c541a04,0xa4312e6906b29c41018c542218,0xe6a58a40c85588e1018c542224,0xe12c6a6188941ca1034d0c2230,0xe111272996342981034d0c2418,0xa619053844958064734cd82421,0xe1b1aa598e8490a10085b82430,0x7110ad731634a901018c542508]),
(0x60c1030a1c87300cf800cde,[0xe04b44133945],[0x4198a10316851d22734be00055]),
(0x50c2031a0286333cf80001e,[0xe072829209a3,0x562c26189a4],[0xc6b8863a14910d610144280154,0xe6858b52507314831011501340,0x953867431a1014c222c3ac2045]),
(0x530203180206c330618331e,[],[0xd71d8520c464ad010283b00c14,0xe6b16a0a507314831011540c30,0xc6b8a75914930c4102036c0c50,0xe6858b52507314831011581300,0x55b98768403124c452036c2805,0xb0b1ca68c4521cc9401154280c,0xc21da57040b419231283b02814]),
(0x6c000cc6661ec0c0679b300,[0x414988a60c05,0x4a098692900c,0x2a4b08230c05,0x60239413a448],[0xd61ca8128c44840e1acedc0151,0xd73165220ea48c4101844c0350,0xe6b1673292520c410211500843,0xe69cab41923104046283900941,0x17358b525073148310116c1b00]),
(0x5602071300a78360a06701e,[0x189400640aca2,0x41031a871925,0xa07302221d23,0x1c02a847184c4,0x10962c20189a4],[0x2380aa0a564199a8730da400a5,0xa4ace5431c620c4103436c00cc,0xa490e5620cd10d6103911404a4,0xe6b16a4a0e628c410111600c40,0x83914b2b9a648c410311600c60,0xe6b0e55a0c920c4102839c0ca0,0x8310a7539a958c4103036c0d40,0xa490e5620cd70c4102c3901250,0xc7112768168518612884a02025,0xd389065b8a95106103078c20a4,0x95388658cad3a04103085c2824]),
(0x6181260c3c0fe0180039df8,[0x1004b8cb11ca1],[0xb5348e131281982039499000a9,0x44a0cb51cad08062730a4c01a1,0xa5a0c921c202b462730a4c2089,0xe6b16a4a0c520c4101d1642580,0xa31dac4a062080a45b83202581]),
(0x40cd30067e18c3c36183300,[0x6403848484ea,0x4102c68310e5,0x413ac8830c05,0x643b84850409,0x801b4e14a04a],[0xe6b16a4a0e628c410111680150,0x6721a511d6960403228e780151,0xd720c961d6510c81028e780154,0x62a14459dac484031391100950,0xc6ad410250311cc5238330100f,0xa2a0c961dcb20c410351101150,0xe6b16941cc520c4102917018c0,0xe1b58b525073148100916c24c0,0xe6b1673292520c410211742c40]),
(0x28c330083263c5086051aa9,[0x69734e1020a2,0xe14a0a01998e,0x1c34082901dab,0x1230b50e01c45,0x10e0256239061],[0x424453ad4d191860b83c80162,0x469d09531651984103880c01a8,0xe6b0e60216a28469110ef80416,0x46384b1b528384ca0144840454,0x5625c7511a60a00b1884700612,0x599271342c415c32288100614,0xd7314b48cc83948100887c1212,0x64ac88028271b1a22b90c42089,0x9190ca005025b4e57308283009,0x5625c7501a33202b2084bc3028]),
(0x530243118267c300618331e,[0x414b0ce39408,0xe862c20189a4],[]),
(0x50c2131c0286733cf80001e,[0x1862904758403,0x22380a64b1ae,0xcc29d6408062,0x400b4e54b0c8,0xa6610471840b],[0xa189256196e410e1034dac0154,0x17358b52507314831011741430]),
(0x50320c1603070f3079780c0,[0x64330222812b,0x646192258025,0x416240e19904,0x221a4cc011cd,0x226388930d00],[0x43b8aa499ab1a0410308680944]),
(0x50c203141b07300c79f8000,[0x20b48540cc9],[]),
(0x60c003da04660c3ff818000,[0xc5188e061141,0x41038c44306a,0x64039823982b,0x41038a451868,0x40231c128d06,0x8301c46584ae,0x832b0e009962,0x202b14219904,0xa6028826b027],[0xd638663a1425a4240144340115,0xe6b12852c67304052091500883,0xd638873256100d422a03a40905,0x72398d32563504022a03a40911,0x72392b331a3508a10203a40914,0xe6b16352507314810091500c0c,0x35b1ae5250521cc10091501830,0xe6858b52507314831011782340]),
(0x500e0d1603190f306778200,[0x4c0916619409,0x416192358085,0x644b82c008c8,0x4160d6621409,0x6c09924289cb],[0xc6a125228c03896e08c86c0941]),
(0x403e182c0438636fb8040c0,[0x830b1a038946,0x41200c76b163,0xec218a010dc1,0x2638d6260104,0x22300e44306b,0x183398a410141],[0x5390c86254e58c410343b0012c,0x71954d320895898103879802a4,0x53b96962144304031343b00903,0x71a56833485504026387980a81,0x5321cd3a9844840312c4681510,0xe0b58b52507314831011802860])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_29 : OK 14 L15 (d14_0_29.map (fun x => x.1)) := bat_ok (by decide) d14_0_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_30 : List (ℕ × List ℕ × List ℕ) := [
(0x28c330083a63c4086251aa8,[0x6e488e868161,0x6909c4e2b500,0x121695c3308e0,0x6e12568680e1],[0x469d09531651984103881001a8,0x5390131d226ac6c2144b001e0,0xe194ea011266050b134e940416,0x46384b1b528384ca0144b00454,0x9ca610d686254d2388100614,0xe6b16a4a0e62906208117c08d0,0x6ace112185538c919087c08e0,0x34acae329874044d01087c0c50,0x2594c14312722803734e9411a0]),
(0x2983600078c78b6028652c0,[0x41721a400cc9,0x82735011a4c0,0x241206e33520,0x41735041a4c0,0x1c410d090816d],[]),
(0x318260d067101360287de00,[0x1c910d0428540,0x41720a920d80,0x411a56570184,0x224b06543960,0x1227150009183],[0xd731011a96701122314878002d,0x56a8cc239283896100c7b42150]),
(0x298320c862c18b10c0652c6,[0x8e48c480056d,0x22401245b8cc,0x10e58c4428520,0x224a0c021d8e,0x414b0883b966,0x10e22d21008a3,0x41220c9580ee,0x414258072ce4],[0x56a12a5b0c438c4103881801d0,0xd4ad471890c218a1038db4042c,0x56a9c661103389610247980624,0x5391ca60cc86a44102c8180628,0xe11905081aa4ace41b07c82051]),
(0x28c330483261c5086051ea8,[0x6e12561020ed,0x1013adc362440,0x6e0a4023ada8,0x1c34080909dab,0x2819c0b4898e,0x2872c0712583,0x10e5882321d20,0x2349dc828960],[]),
(0x570203198066c303618331e,[0xe862c20189a4,0x96a8eb2a086,0xe86346b11121,0xe85b1a022443],[0xd638e502166510221a4e880055,0xe634c71040b411251a88040115,0x71148a42d8668d210391340154,0x572847404044b0c36ace540415,0xe6b16a4a0e628c410111841150,0xe699674040311489628e2811c1,0x93b1066948e5040312ca0011d0,0xe6b16a48c48384062911881411,0x56356a7040940c4731033015c0,0xe6b16a49cc520c4102118c1700,0xc1b96a6840521cc940909c280c]),
(0x5072601098c66c63a60401e,[0x6462cc041da9,0x83624e0598a8,0x645a1a0494cc,0xc03b88c10d01,0xa06a86b11121,0x76988311581,0x835b0a0434e9,0xd29027588c3],[0xd638e52044302166524e8400a5,0x511dcd091801a166524e840115,0x7199ae51182284085a48040151,0xa4ace520c41021867343700185,0x51116a09c091b906634e700485,0x7199ab51049284087307f404a1,0x93b10b20cc51040e534b280851,0xa02c85384434b906634e700905,0xb134c722865484087307f40911,0xe6b16a4a0e6284041891900c01,0x55b9874988a4040313436c0c03,0xa4ace520c41031066b83700c05,0x95386729844584086343ac0c11,0x710dc93154b204086343ac0c21,0xe634c722865104085a480410a1,0xb32189190e22840e534b281421]),
(0x2c0d30c66618c0c06183fc0,[0x83100e8485ca,0x22200e848d6a,0x1496b06031045,0x8311c08485ca],[0xe698e102d044946c1288000055,0xd720c922ce550c41030f740150,0x6439a961d6510403228e8c0151,0xd720c961d6510c81028e8c0154,0xa5a0c961dc520c410343740170,0x64154961dcb2040313510c0950,0xa5b9810148730c4943509c0c03,0xa2a0c961dcb20c4103510c1150,0xb63943114873250103515418c0,0xa5a0cc49da520c410383741940,0xc72d41014873250313509c300c]),
(0x5072181883060f6cb81cc00,[0x8362c20309a7,0x8361c40304ab,0x22035c81b124,0x835958769820,0x1a01150920543,0xa01b4eb11141],[0x951d657190c20c410343b0012c,0x76ac692918830402538d440151,0xd72065325671118102911408a4,0xa5b58e3950920c410184080ca0,0x9590c86b14538403138ee80d00,0x951d656990c20c410383b00d40,0xc21da55a0c9504031383b00d80,0x96388629c685096103478c10a4,0xc58dae52507314810091801310,0x9538862b50262c6101c85c1484,0x873166515a438c41024f4c1610,0xb134c743944604032a47f42051]),
(0x530203101a07c00c6183fc0,[0x22411201b5c7,0x83100e87056a,0x107209800ad23,0x412290071da3,0x4142460691c7,0x831290009d6e],[0xc6b886185282ac4a01c4480055,0xe6b16a1a50731481009154060c,0xd72d83514873250100915409c0,0xe58daa62507304052091541203,0x35b94d614873040940915414c0,0xb7346c50407325052091542103,0xb1a9cc6840731489409154280c]),
(0x630003d805860c336183300,[0x1800886431d05],[]),
(0x28c330003261c40a23516a9,[0x30b56e49c45,0x1c058c823a1a1,0xb7202720d82,0x13a5c32adac,0x12019c254358e,0x1c040c823ada9,0x34b50e29c41,0x872d2710d84],[0x58daa720ac11c864843b40056,0x17194241da42ac690303980072,0x30058b6a48e120c75144940096,0x8729a9618e25940408c38c00b2,0x96b1c8509663940408c3a800e2,0x1718e4029a22ac694303980252,0x30052e5308b120c76944940416,0x8728c20b4e95940460c38c0612,0x96b0460b9683940450c3a80642,0x73549418e4095821ac4040909,0x635c428d2a308eb0a082809a0,0x5b52e514c119187120e8409c0,0x5b4a1124ce19187520e840c41,0x5b50648caa09dcc2084440c88,0x20b527510cb1a1cc2804000cc0,0x6346a0b924308eb2a08280e01,0x585aa720ac19c8648843c1016,0x8635c23052a290eb00d0a81128,0x86342a03922290eb30d0a81209,0x36b16a49d06115c10110bc2188,0x36b0e602d0a115c14910bc2409,0xe6858b52507314831011943006,0xb50506138ed290036247dc3009,0xe6b16a4a0e629062081198300a,0x230d2d63808395645043bc3048,0xb505cd620e6290031247dc3108]),
(0x2983600060c78b60a8452c6,[0x41219280398d,0x41419c4625a0,0x1c4480225a1a3,0x1c90206b09482,0x41330883b520],[0xb3b4861a9251310103885c02a8,0x4129a819ca64ad81038e7804a8,0x5391ca1b0c86a44102c8880628,0x2730a9519033b48102cd440688,0x288eb4982a70d046b04840911,0x2634a7519095b8610111140ca0,0x4124cb1950e6354101c8380e20,0xe1190c0a54520d6069d0b01051,0x36b16a3a0c22b8204910c02111,0x91150b00c2a718e46b04b83011]),
(0x2983600060c78b64a044306,[0x227100d494c8],[]),
(0x318260c067101760a85de00,[0x1227150101183,0x222b1c958d00,0x41720a920d80,0x224b06543960,0x41490a81b1c0,0x411a5652018e],[0x449ccb4354e10d81014b3c2310]),
(0x51822190c2316086c0c45a9,[0x163120ec51820,0x6c120eb71820,0x6b6082830147,0x10a7044019165],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_30 : OK 14 L15 (d14_0_30.map (fun x => x.1)) := bat_ok (by decide) d14_0_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_31 : List (ℕ × List ℕ × List ℕ) := [
(0x318260c067100764a05cf00,[0x22720a920183,0x4143989180a4,0x414950e6100b,0x220150e6112b,0x8070d48124c1,0x41481042b86c,0x414b1c82900b],[0x24ad8d1a886415c101c3a401c4,0xe6b161525073148310119c0407,0xa5a5ae315072098100c4500a50,0xb629ae39928290610084080b10,0x37190d3aca251181024e8c0b80,0xe6b16a4a0e6290610091a820c4,0xa3218d18889595c101c3a42144,0xb1290d38cae31181024e8c2310]),
(0x503220d302a11c83387fc00,[0x2262dc820143,0x225b148181c4,0x41615630208e,0xa02244c685c3,0x2260d0b28144,0x64014226ad89],[0xe6b16a4a0e6290620811a00055,0xe6b0c41892509d405a03c800c5,0xd3818a21825721621a4e940245,0x74a186589ca68c81014b280984,0xa4ace520ccd131010383d80c24,0x42b16d41d4648403138efc0ca0,0xe6b16a4a0e6284041891a42051,0xe6b16a4a0e628c410111ac2250,0x65316d71507204031251882980]),
(0x118e60d307101460a84521e,[0x1890206e11481,0x22019285b147,0xa060c4b704e9,0x140419c4125a1,0x41014c762969],[0x42a18d709465a4e100cec400c4,0xe6b16a4a0e6290610091940154,0x33390a489a72ac8103042801c4,0x432ced1b8a91218102885804a8,0x41310d19ca64a961038e6c08a8,0x92154811c6b734c10304580c0c,0x43392c1aca76a0410288700c28,0x42a18372cca11d21034ea40c88,0x42b86a12ccc69d21020dac1250,0x42a18d70d465a4e1008ec41490,0xb38520128857310d198e642051,0x3308e54b9885116103442820c4,0x33b5cc2290b0192128849c2241,0xb614e2335044a9c100d0482310,0x242969695c7198810308702340,0x8390cb128a36b1210383ac3090,0x92a18d70cca110e102ce4c3240]),
(0x28c730403261c40a61512a9,[0x1680382713064,0x2c0150732d2a,0x908cc5431a7,0x603b8a9585a8],[0x7289cd6216652424180ee40062,0x733865584041214d4b03a80063,0xb50506138ed290034b07dc00a3,0xe6b16a4a0e62906200519800aa,0x230dc85240d395640b03a800e2,0x85b5252004150d873390c00215,0x56ad84180e2729264051980223,0x91150b20061538c76344b80603,0xa21c6e300a80ada24b082c0605,0xa2b861009693b586410db80606,0xa120ae330674ac810344b808a8,0x728dcd6216650409110db80928,0x120ceb6a4a2538c803082c0988,0x1434a32194e1258702cf7c0c88,0x2415a96014708c8e32cf7c0e01,0x74a9860816d195022388bc0e08,0x8635c23052a290eb00d0b01128,0x5639a43812b408ca08d0b01206,0x7289cd62006524241acee41248,0x230dc85018d395640a43c01250,0xa5a5a361847414810390c02188,0x733865585841214d0243c03048]),
(0x2983600060d98c308680f1e,[0x412b58a72ce0,0x4161caa4ada0,0x415a54c714e0,0x4151d6c69520],[0x8308e572daa010614b07e80145,0xe6b0e55a14600d211107a40605,0xe6b0e55a14600c820a47a40815,0xb524e5438cd0888060d1981045,0xa5a4a73350e0888060d1982105,0xe680e542cca110614b07e83005]),
(0x503220d282a10c83387fc00,[0x415b148181c4,0x4162dc818144,0x220314e2150b,0x414298b28c0e,0x221b14e2150b],[0xa7350c49d611148030c3dc0055,0x84994321c2d7096061440400c5,0xd619c541d2a58c4101008000cc,0x1134cc49d6a7148800c3880445,0x611d6a48dc52218103441804c4,0x42b16d41d4670403124efc06a0,0xc499a111d6a7148800c3880845,0xa4ace610dc52218103441808c4,0xa48dc23ad0c698a10103ac0984,0xa4ace520ccd131010384000c24,0xe6b16a4a0e6094831011b00ca0,0x23b86a4ad0c698a10103ac1484,0xe6b16a4a0e628c410111c02250,0xd42d8429d4670403124efc28a0]),
(0x6c000cc78666c08c067b300,[0x415248c30c05,0x41500a6225c3,0x640310b139a1,0x220248a30d85],[0xc6992a2a0e31040472c39c0d01,0x17358b52507314831011bc1b00]),
(0x29836000e0d91c60a604c1e,[0x4102cea73585,0x1c54804122da3,0x412a4e05b58e,0x92ac8e10d01,0xd29c4123943,0xe06984a20583],[0x5498ed7290b60c410111600430,0x6a16e61c29514c220c8840845,0x5391881b8ca589a10248880854,0x4124ae1990b3a9810348380864,0x1308a41825724e35b483c0905,0xe1306642545590e1034d440914,0xb524e5721a6110610307900944,0x9299a742dca20c410311600c30,0xb525a641dc520c4103036c1430]),
(0x29c3640060d98c608600cde,[0x5619283ac8a,0x2202cea4b58e,0x83020e6734a9,0x95b8a80b082,0x76a866090a2,0xc2acea49848],[0x3718a102904609693b482c0055,0xe198254100a609693b482c0115,0x83016a71da5105241b07cc0145,0x37314401501324e25b482c0845,0xe1b08a40405324e25b482c0905,0xe6b16a4a0e628c410111b40950,0xe6b16a4a0e6284041891b80951,0xe695064acea610610091b80954,0xd4ac48028e1618ae190f7c1045,0x96ad023840a618ae190f7c2105]),
(0x660006d30706186088ddc20,[0x2249065031c8,0x411a98971500,0x452052c0206e,0x49284081914c],[]),
(0x130ec0c78660c08c0063fc0,[0x8362dc0129a1,0x4162d201a8e4,0x641200b0b1aa,0x645b1a00a1c2,0x412280c42d23,0xa4b84c30485,0x222014c58d28,0x1003b42b30865],[0x30ace2524a66a1c0230db80095,0x119d69289466a1c0230db80215,0xb534e9438c520c410303741c40,0xa59dae3250520c410303742d00]),
(0x603018d884d8036fbe04000,[0x87118a360540,0x41214c7031c3,0x83118a70054c],[]),
(0x2983600030cb8528a0441b1,[0x20610e5425a6],[0xe6b0e55a146080692087a400a5,0xe6b0e542cca004692087a40145,0xc43563289c4399215011a80819,0x734e13288940c4b2b04040861,0xe03427224ca40c4b2b04040981,0xa4a0e1019c41b44b2b04041029,0xa4a0e13008e68c4b2b04041051,0x952027710061b44b2b04042089,0x952027238c068c4b2b04042111,0x8304e55b94d600692087a43005])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_31 : OK 14 L15 (d14_0_31.map (fun x => x.1)) := bat_ok (by decide) d14_0_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_32 : List (ℕ × List ℕ × List ℕ) := [
(0x2983600038c78728a0450f8,[0x69708a042ce1,0x6e480225a1a5,0x411a0e04b4ce,0xa05906e525ac,0x1c04a0ab10c81],[0xe6b16a4a0e6290610091c40154,0xd4b0eb419c20a80520c3b40285,0x8728eb334496040520c3a00341,0xe6b16a4a0e6290620811c80601,0xa5a4a73390c68c410100780603,0x3511c202166494276343840641,0xa5a4a73350e191810088b00684,0x190495982d715875203c40701,0xe6b16a4a0e6290620051c80819,0xe6b0e55a146104032247d40941,0xb524e5721a620c410308a40950,0xb034667052512907230e840981,0xe6b16a4a0e6290610091cc0a50,0xe6b16a4a0e6290610091d00c88,0xe199474158b23521008efc0d80,0xe6b16a4a0e6290610091d41054,0x93916a721a62b0610091cc1218,0xb6b90760525328831011c01250,0x595c21a146490276343841601,0xe4a8665840513507230e842089,0xd4b0e3419c20a8042ac3b42301,0x8635477146b21921008efc2488,0xb094490186d711875203c42601,0xb504e5721a6130032247d43009,0x93916a721a62b0610091c43014,0xe68ce55a146224410308a43018,0x6104eb435c96280520c3a03201]),
(0x660082d307161424a07ce00,[0x22614834a1c0,0x221950c0112e,0x412246c020aa,0x22225ca40ca0],[]),
(0x660003d307160464a05cf00,[0x4123149020a3,0x415150971180,0x226250400d45],[0x93304d3a0a4501c11ac38402c1]),
(0x503208d483612c031ff8000,[0x640b0a60092b,0x832a44668580,0x6412ccc08125],[]),
(0x670003d185870c036183fc0,[0x8c1a44758500,0xe81802223149,0xe80b140189a4,0x1076040249143,0x41200e81b14e,0x107184024914c,0x83604024a1c7,0x8c40c0911d61],[0x512d491a1c668027230e7c0055,0x62b88758d2a609010351cc0154,0x429d2a104066b1035b84540815,0xa49ca413106684035b84540851]),
(0x607018dc04d8136fbe04000,[0x18311404099a7,0x2221807195cc,0x4161c06291c3,0x641300531da1,0x412b0e458cc0,0xe430c2c508a0,0x18438c05309a1,0x8760c0628941],[]),
(0x4c0c0f386066c0c07ff8000,[0x8a10c0909965,0xa2204061a989,0x8a1240328566,0xa448c060a9c2,0x14228409199a4,0x221940651189,0x643240a08965,0xc1214024a983],[]),
(0x28c330083265c4092741630,[0x205156c110ed,0x456a403304ea,0x6e38122585a8,0x6e009674a02d,0x4d00d454982e,0x67038a25a428,0x45034e352426],[0x538e11a1256acc41304cc0851,0x96ace11a005538c41304cc3009]),
(0x28c330083263c5086541231,[0x1c3388295a1a0,0x69395c1021a2,0x12370827020ad,0x2049cc51b58e],[]),
(0x28c330083a65c4086549270,[0x1221942d038c7,0x123734e00a0a2,0x496b8a0098e3,0x1725681106d],[0x538e11a1256acc46084cc01a1]),
(0x6c0007c61e3ec0a03964c00,[0x642a8224b80c,0x65229c260029,0x222a4833b940,0x832898970141,0x2271c8540d20,0x2221409728e3],[]),
(0x661082d307161060a05cf06,[0x10450c4930580,0x10960c440054d,0x22490a0531c8,0x12820c0c089aa,0x224808a2a1cc,0x10448c0a088cc,0x109230030a9a2,0x884a8030b0c2,0x41225c0628a8,0x222012c720aa],[0xd62ce5139033240122843802c1,0x30a12a231a5700cb11c8340341,0xd1b0ae42d24308e10288a40344,0x5139660214c184893b482004a1,0xe2a9a803121190cb11c8340c09,0x62392c12ca36a0e10288a40c0c,0x61950b4b8ec688012284380c81,0xd5b08901c6e505051187e810a1,0x36194e0a162280893b482010c1]),
(0x2983600078cf8b64a0443c0,[0x436b8c101d04,0x411a0e673404,0x622182d438e0,0x411b8ed41804,0x41190ed71808,0x4120d2e6a006],[0xe6b16a424c720c410151d00143]),
(0x50c203d60307330c79f8000,[0x1862896408c09,0x417246c410c0,0x22219cc00d25,0x22238cc01523,0x1822a461311c0],[]),
(0x40ce132c04e00f3ff818000,[0x64300222b167,0xa6200ec10d41,0x830b160289c6,0x22200a65b1a3,0xa62300710d41,0x22034865b0a8,0x18629c2350880,0x41300642b16d],[]),
(0x481b10098160a88e8069781,[0x205258b68dc5,0x4062903591a7],[0xe3046d28122230ea42c3c80701,0xe30c2d201222b0ea42c3c40a11,0xe6b00620c49284ea42c3c81091,0xe6b0062844920cea42c3c41109,0xc52405204eb188cd7203701205,0x230dc12156c501276a10a82091,0x2080a65398b20d276a10a82501]),
(0x483310098160a38f807b3c0,[0x222216c68dc0,0x412216c681c3,0x226206402dae,0x83131a00a14b],[0x2081256acc351c88730eec0505,0x3524475b505718810308040894,0x510dab731265208101cb2808c4,0x54a80770563418826b07e01105,0x530d286356a204023b91d01121,0xe6b16a4a0e628c410111e42890,0x7219ab7312850403114ba428c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_32 : OK 14 L15 (d14_0_32.map (fun x => x.1)) := bat_ok (by decide) d14_0_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_33 : List (ℕ × List ℕ × List ℕ) := [
(0x481b10098122a88e8071789,[],[0x6344158dc7418892a84940072,0xe3046d2ad22230ea0203b400e2,0x510d875b501710c90284940252,0xd1152c21c6b438ca080b28042a,0xe6b16620c49284ea0203a00462,0x3080e2494cc221cb6a8494050c,0x89ae4b0853a86642cf440522,0xc700ad3214119c8912cf440702,0x33392b5002d394446203a00704,0x763569505c232064280b280740,0x13a5804384369546590b2c0885,0xe63425388684914602d0b40892,0x89883b5251a88672d0b408c2,0xe6b16a4a0e1314831011d80a05,0x1acc22848d49d8a7203b40a12,0xd58d4e330e0224222a10fc0a41,0xa5a7530cb410a37091a00e40,0xc7340a1152b090e61a10fc1085,0x85382b188ad218e96011d81091,0xe6b02b52507314830091a010b0,0x1101a6538e3624855a03b41109,0xd3942c480823390b1a8494110c,0x22a1c13006d510e962cf441122,0xc480cd538eb088a41a03a01128,0x558582534c970d04380b281130,0xc3816d1b8812a0ca4891a01205,0x149c4b2150c199ca680b281206,0x58da9230a611c2a7203a01212,0x86b025488ee20d4602cf441302,0xe0046c32ca753448490b2c2091,0x25a1a14b0ca390a37011d820a8,0x55316030c8e385226a10fc20b0,0xd400ac3394120d2712d0b42105,0x22b9013008c524676ad0b42109,0x95b8e1180ad2190a6091a02428,0xb6b84350186391250a03b42504,0x91ac073054c289a8710b2c2841,0xe6b16a4a0e6290620811dc2881,0xb638e3425a0128a6090b2c2888,0x3015cb1342a49c866210fc2c08,0xc0894d1b88b29cc94011d82c40]),
(0x2983600078c78b60a8452c0,[0x412186d438e0,0x22721a448cc0,0x60705691148d],[]),
(0x480f1009a168ac8b8078ec0,[0x68235c6100a1,0x68690a6101c1,0x1a3010a60a502],[0xa5a7530cb410451b91a00429,0xe2888c581033b4265250c40505,0x5305c740d60634444a88780521,0x44ac2532142638033b50c00891,0x53ad287354418981018cfc1068,0xe6b16a4a0e6290620811e01105,0xe6b16a4a0e6290620811ec2105,0xe6b16a4a0e6290610091f0240c,0xe6b16a4a0e6290610091f42428,0x712c6c491c6415a1028fcc2504,0xe6b16a4a0e6290610091fc2850,0xe6b16a4a0e6290610092002860,0xe6b16a4a0e6290610092042888,0x95b4ca1b8a720901030f342890]),
(0x403f201302c11c83387f0c0,[0x2259140621a3,0x410298b3110d,0x16013148205c3,0x410314819964,0xc22d2508dc2,0x221b58452c06,0x64008ac0a56d,0x6402d250b582,0x2202cca23503],[0x5391464398958c410343b000cc,0x51912e69cc86040b128f5401a1,0x46344b4b8e829861028db401a4,0x25a1a961947214610391d80454,0xe6b16520d2611d410203d004c4,0xa48c827356661d010150480614,0x86b16411dc92a8610190a40644,0xe6b16a4a0e6284041891e80921,0xa498a713568604032390440981,0xc69dc552c83119210211d80984,0xe6b08a4a0e62840b10d1a41121,0xe634472910b199410250d01124,0xe3106a124a86ace1030eb41214,0x6411ae6156951c4100c7d81244,0x62918e6a0ea48c4102d1c01250,0x62916a4a0ee68c410311ac2250,0xd628cb71c65220410251942604,0xe6b16a4a0e628c4101121c2610,0xe6b16a4a0e628c410112242c10,0xe0b58b52507314831012282c80]),
(0x481f10098160a88b8859fc0,[0x221b58452d00,0x2260d04501ab,0x6b500224b087,0x221b1a45810a,0x6b604ea10124,0x163600ea10524,0x412358342d46,0x1601b127129c1],[0xc69d0121562501c91990a80065,0x230dc82156a600293b50b00251,0x55316030c8e385091350fc0429,0xe6b16a4a0e629061009208042c,0xe6b16620c49284075203d40461,0x410cc8535c54ace1030da8050c,0x76b161715044804a198d480521,0xa4856e1146668107230e880a11,0x76148240cce4ad41034fcc102c,0x961cc27150322d41035088110c,0x4389c92996a634610211cc1128,0xa4856e1146668107230ef41211,0xe6b16a4a0e6290610092381290,0xd5a4ac538c220c070a11982501]),
(0x481f10098160a8878059ee0,[0x226214302da4,0x221a16c0288d,0x2200c8c52d0d],[0xe6b16a4a0e6290620811f80061,0x438d45321cc4ac410343a40063,0x71912a734a83098102cf5400d4,0x9304682adc22280763438c00e1,0xa4ac283008d115c71b10b40425,0x460da1481c74144a32ced40509,0x729909535c4180225b0e300701,0xe6a0e518964524c1030c2408c4,0x22b9013008d525671b10b40a21,0xe6b16a4a0e62906100920c1094,0xe5110d2acc74b04100d1fc10a8,0xe6b02b52507314831011ac10b0,0xe28c4c485043b40a32ceb81109,0x530d286356a21c410391cc1128,0x82882d481c72306a32ced41301,0xc69d0e2156a118690050a82091,0x62916152507735831011ac20a8,0xe6b16a4a0e6290620051f82111,0x520d4b4a0e67358100920c2888,0x613149734a838c8102cf5428c0]),
(0x481f10098128a88b8059ee0,[0xa1b12709562,0x35144d48507,0x2260c8a02da8,0x410106d5a90c,0xd1a125128c1],[0xe6b16a4a0e62906100921000d4,0x26b16020dc92a90709838800e1,0x95b8e1180ad218485311a00429,0xe6b16620c49284075203dc0461,0x463522405c759466028f200521,0x463423581c741446524ea80701,0x6591ca38d056b1210091880740,0x740ca252566635c1010f900894,0xe6b16a4a0e62906100921408c4,0x6629c32a0e46892102d0e80a18,0xe6b16a4a0e6290610092180a44,0xe6b16a4a0e62904100d1f40e40,0x773424524cb61503100fdc1094,0xe6b06b52507314410111a410b0,0x828963219c74b1aa004e641121,0x758d8453509718a1008ba41130,0xe6b16a4a0e6290610092201428,0x5191a2428e673161024f541520,0xe6b103288e64914102d2101700,0xe6b16a4a0e62904100d2082094,0x6344158dc7418a45244942105,0xb6b86150186390454a043c2501,0xa1b0494156d399c10110442844,0x648da23a90573161010f542850,0xe6b16a4a0e62906100922c2884,0xe6b16a4a0e6290610092302888,0x7634444254e3146102d1e82890,0xe6b16a4a0e62906100923428c0]),
(0x49832008c0361b638ec5020,[0x2201cad3106c,0x3609470adae,0x41680a321dc6,0x22038ec21865,0x662847405ab],[0x43a9c54886b6a0c10304180a14,0xd608872a56830d41038dac1114,0xe30c8a12cec2a1a1024e6c1244,0x61a0ae6892c3ad41010eb42c04]),
(0x481f10098168a8878058ee0,[0x10068c8130985,0x1a0410a610d21,0x606a8c5120e1,0x220214c6ac64,0x2200d6c69148,0x22628805a1a3,0x4100c8c52d0d,0x220216c1a88d,0x416010452da3],[0xd408ac33943225670047dc0065,0x86b165511c63852310121c0254,0xa4ac283008d115c71b10b40425,0x44ac25339426a0071b10b40491,0x42b9096044a32c033b50c40509,0x22b90b60086524233b50c40701,0x76b164489c53290100d24408c4,0xe6b16a4a0e6290610092500a44,0x9509cb218e51b581020f3410a8,0x52006e6b1260a90b11c8241109,0x4309c84a8e51b58102c8a41128,0xe5050d2acc74b0831011e41130,0x7509cd231232acc1020f341214,0x92006a6a0a13398b11c8241301,0x7309cd4b0832a14102c8a41310,0xe6b16a4a0e6290610092581508,0x76b16448dc5329010092581700,0xa408a932da41b1c70047dc2091,0xe6b161525073148310121c20a8,0xe2152d32ce85304100d1e82844,0xe6b16a4a0e62904100d2442884,0x76b16448dc5329010092502888,0x72152c309ca4356100d1e828c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_33 : OK 14 L15 (d14_0_33.map (fun x => x.1)) := bat_ok (by decide) d14_0_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_34 : List (ℕ × List ℕ × List ℕ) := [
(0x481f1009a160a88b8858ee0,[0x6a034e912ca1,0x1605312710dc1,0x14302ca9134e1,0x410288c6a163,0x220114b40d8d,0x606a8c5124e1],[0xe6b16a4a0e62906208123c0065,0x57298b3b40921903104f4400d1,0x9304682adc2228076343a000e1,0xb6a0e9189ca21981014c2402d0,0xe6b16a4a0e6290620812400425,0xb638e3425a012885304b2c0429,0xe6b16a4a0e62904100d22c042c,0x42b9096044a32c033b50c80509,0xe6b16a4a0e629061009244050c,0x55a402510c169c68730f180891,0x359da04b941115043310fc08c1,0xe634253888848c0a32ceb00a11,0x541da62254b60c410391c40a50,0xe6b16a4a0e6290610092480a90,0xe6b16a4a0e62906100924c0ac0,0xe6b16a4a0e62904100d2040e40,0xe6b16a4a0e6290620812541025,0xe5110d2acc74b04100d1f0102c,0x55a40251cc16106e434f0c1091,0xe28c4c485043b40a32ceac1109,0x530dc821d6a634410251d41128,0xe6b16a4a0e62906100925c1290,0x520d4b4a0e67344103120c2128,0xe6b16a4a0e62904100d2302428,0x76b16448dc5328410212502508,0xe0952d32ce8530831012242c40]),
(0x49832008c03e1f67cec6000,[0x4309cad61006,0x411b8ec21805,0x620b0ae31007],[]),
(0x48c3200a609e4f33e603300,[0x41390cd1940e,0xe1135c430065,0x47090cd1940e,0x223b5c428c06,0x643b8090b502],[0x42ad07638cd48c410290a01150,0xe6b16a4a0e31040629126c2441]),
(0x530240c1e078cfcc6180cc0,[0x2243060391cb,0x224018b19d24,0x6403428308e5,0x223ac8848c0c,0x107011821ac2d],[0xd610e54ad0618402728dac0151,0x332c4a220a768409730e6c0451,0x45a0a65040768c49730efc0511,0x332c4a215076040e4b4e6c0851,0x33b54b29888709210307f80854,0x3731ab525052040730879414c0,0x96b10b70c4520407329018200f,0x85b0c93840e51483134ba42814]),
(0x48c33008601e4f736603300,[0x223b08e30c05],[0xe6b16a4a0e520c410192602843]),
(0x4833240b00c6531f1e67000,[0x41290e0639a3,0xac02c244086e,0x41014c7635c4,0xe3952809962,0x6460041515ab],[0x58cc13a50e129a523047800a5,0x95894d239854186101c7ec00d4,0xd38c88308a952d810388700154,0x3339625118749501034e980454,0x23a8cd4918870ca102c3d80514,0x3289066116a724e10348480544,0xd3ac8a3258540c41038d642813,0x65b52571d0a20c4103121c28a0]),
(0x49c3200a601e0f33661b300,[0xe06a4aa21963,0x83038e913501,0xc5030ea13561,0xe06a86931105],[0xd6388728408599421a4eb00095,0xc69dc622c454840352121400d1,0xe6b16a4a0e62906100926400d4,0xe6b16a49c61018a81112440285,0xe6342539006521621a4eb00415,0x76b16433841015235212140445,0xc6b90952ce4198a10092640454,0xc6b8e952c66284081112440511,0xc69dc622c45484035212180891,0xe6b16a4a0e3104062912680a81,0x44a0c551dc100c4d62ce44104d,0xe6b16a4a0e6290610092701054,0xe6b16a4a0e6290620812741055,0x8490ea299c31040d62ce441071,0xe6b16a4a0e6284041892781111,0x969d885b94311481019018114c,0xd6112851d6e114c100d2701154,0xc6b90952ce1018a41892781205,0x4634ea425653384100d2701254,0x76a5cb4314520c410190181270,0x67298b4152100c4d21d1b41301,0xe6b16a4a0c520c4101d2601340,0xd3ac8a325c3130a1020d641344,0xb3b526511cc28c41020d641350,0x76b16433841015235212182405,0xc6b90952ce100c462912682501,0xe0b58b52507314831012842c80]),
(0x4873200898c6636cb80401e,[0xc03b02e20903,0x7334221b8a4,0x1a028c27208ca,0x56a48a08d62],[0xd638872844302166524eac00a5,0x511c8e6a5800ad061a8df80285,0xe2152d31d62184085311e802a1,0xe5952d31c83104085311a40381,0x71142d71180199485a4eac0415,0x65110c3b9a2184092ad2140451,0x61106952d00095c76344240485,0x61116c3b9a3504054a11f40511,0xc69dc622c4a195210211f408a4,0x93296c721a428c4101d26c0aa0,0xc69dc622143124a102d21410a4,0xe6b16a4a0e62840418927c1221,0x64b54b6086471d010150441284,0xe6b16a4a0e628c4101128012a0,0xe6b16a4a0e628c410112881380,0xe6912b2a98730403120cc41940,0xa3a50e62da53106100927c2054,0xe63525390410186b428df82405,0xd598ee2a483121410311e82414,0xb1b0466a92e204074150442441,0x93a96c720ad20c410192802450,0xc6b90952cc52040311d26c2510,0xd218ee2a5621a1410311a42c04,0x93a96c720ad20c410192882c40]),
(0x407208d681612c131f78000,[0x222196c00dc5,0x415b88c50cc0],[0xa21da9308ac701011ac38c0445]),
(0x49830008b91e97e000bbe00,[0x432250d700a1,0x622b5c908088],[]),
(0x130c8cc1f878cccf6180000,[0x64100e8305a5,0x22200a638d48,0x83100a6405c7,0x22200e828d66],[0xc3b8c4424a1028626ad2340145,0xe6b16a4a0e628c4101128c0150,0x6415cd1258758403228eb40151,0xd715061258758c81028eb40154,0x6415cd531272040312cdfc0550,0xa5b1ae49cc5204031212840603,0x762086704092a8626ad2340815,0xd7254b618a838c4101128c0850,0x8309ae29d6960403228eb40851,0xe688c829d6960c81028eb40854,0xa490a7599c860c410344300950,0x8329ae29c8c4840312cdfc0a50,0xd715065312720c4102cdfc1150,0xd7254b614c820c4101d28c1450,0xe6b16a4a08530c4101d28c2250,0xe6a8c829c8c48c4102cdfc2850,0xe6b16a49cc520c41021284300c]),
(0x4b030008787e3ff01e78000,[0x83104054b4ce,0x64339a111520],[]),
(0x48630009398ea79801c01f8,[0x6241ccd70121],[]),
(0x48c31008791e8fb08183fc0,[0x622250d70027,0x4321da172120,0x640b4e943802,0x830a12e69c02],[]),
(0x6c0007c4e61ec0b0079b000,[0x22229c5480c3,0x225188500dcc,0x64101c54850a,0x83700a240547,0x83708e02a121,0x837242239548],[0x42a14b635c638c41024dfc02b0,0x27150d51d63498810308081214]),
(0xfc6cf1e307430c9980000,[0x413012821583,0x8332c20288ea,0xc51208008d49,0xc5228401850b,0xc52002250d2b,0xc51006448568],[0xe6b16a4a0a730c410111bc02b0,0x641d8b4b5c520c410291b00530])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_34 : OK 14 L15 (d14_0_34.map (fun x => x.1)) := bat_ok (by decide) d14_0_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_35 : List (ℕ × List ℕ × List ℕ) := [
(0x48c320027a994c83e003fc0,[0x64139a740121,0x64139a700528,0x41221a019d4e,0x222350303947,0x221910e6ac07,0x643840e1250d,0x414114072da3,0x22221a371d40,0xed0244428466],[0x76b1642a00a124617190b00415,0x911c64515066840b6391302051,0xc215c65216938c410351e42450]),
(0x48631009314aa69881c01a9,[0x10600cad71022,0x201b4e943946,0xcd4082321520,0x2724663a1ab,0x1a600ca811029],[0x76b16409500509233390b00891,0x12916c3b500509233390b01211,0x6ad0e4a8e4094c31304b41301,0x95390b034e4094c31304b42881]),
(0x483310091926a38c816431e,[0x41718a901da8,0x412a50d380ce,0x224b9a628107],[0xe6b16a4a0e6290620812900045,0x8524e4599cc115a100c8b00047,0x4194e60812b621c2534f480065,0x419ca662d200a1c2534f4800c5,0xe6b16a4a0e6290620812940245,0x9599aa0a0ae010471b11980425,0x942d4c298ed710620812940445,0x94296c734e6290620812940845,0x95b4ca038a8090471b11980885,0xc598a720d200a1c2534f481045,0xe6b16a4a0e6290610092981094,0xe6ad8a298e8490610092981124,0x728cd4aca8090471b11981205,0x53298b734e84906100929820a4,0x8524e4599cc114610348b02114]),
(0x2b0340c0e1991cc00783cc0,[0x64705a0494e2,0x2200d69231c7,0x1c9014443046b,0x2202c8e60d2a,0x12e02c6229026,0x83025a5121c1],[0x7531a95948830403138ee80450,0xa21ca9121c660d610348540894,0xb524e5434c470c41030f6808b0,0xd2306831d6928941038db00914,0xb52506734e3114810307c00984,0xa3216c224e5684031383b00c50,0x4419a9530e558c410383b01450,0x239188525c6284035b48541601,0x84a9cd594c438403130f681620,0x7531a9595c830403110ee82160,0xe4a84d598e3404052307c03201,0x6610a76a16918402538db03401]),
(0x48c330007a194c83601bfc0,[0x10e01c446046b,0x414114072da3,0x64700224a1a7,0xe07256c220c3,0x160629c829c26],[0x4a8622ac2669c88730ea00055,0xb4a805104666a1c7230e800095,0xe390462a16a60d210351c400d4,0xb4a825100666a1c7230ea00415,0x76250e299a32040a12d0880451,0x6625a571d032284102d0880454,0x42a1c3308093a9815b4ed80815,0xb4a805104666a1c7230ef01015,0xb4a80510466639043b4e802015,0x8391653384a604034b51c42411,0x6531a93a0a100c445b8d6824c1,0x8530a7499a101163138d6824c4,0x80adc96b14520c473010182cc0]),
(0x6180e020bf0060171ebbe00,[0x625b8812b540,0x620948e02d4d,0x411b9ab51480],[]),
(0x6180e0207f00600f387f0c0,[0x6412d4e680a1,0x83139ab080aa,0x22201ab70cca,0x411ad4e69006,0x835b8412b540,0x221b9ab4100a,0x221a9a472c08,0x221b5c45a806,0x222014e58d0d,0x83135cb080aa],[0xa4453910e628c36acecc0a05,0x22a401438e4628c36acecc1805,0x5325a4521c758403130bac2450,0xd224a671d4858403130bac2510]),
(0x6180e020be1060171ebbe00,[0x430b5c42a80b,0x430a96573404,0x430948a581cd,0x622b5c15a880,0x430948a6b80b,0x620ac8e2a80d,0x41710a352da9,0x620916d5140e],[]),
(0x486311091946a39481c10f8,[0x227212619da0,0x2272126181a7,0x37216c09ca2,0x41039a61a127,0x220186e49d0d,0x1c0389830ad09],[0xd718eb1a0a953082080f800071,0xe6b16a4a0e62906208129c0095,0xe6b16a4a0e6290620812a00215,0xe6b16a4a0e6290620812a40245,0xe6b16a4a0e3104062911e00341,0xe6b16a4a0e6290620812a80415,0x30d676350a095c22250bc0431,0xe6ad8a298e820c410252980438,0x251d246b1c61950102cf340528,0x42ad07605c66a5431010a00740,0x43acc50b1a87254310104c0894,0xe6b16a4a0e6290610092ac1094,0x728cd4aca818827230eb01205,0x50ceb63506095c22250c01211,0xb51067488a8335c10311301214,0x629067589a972981020d1c1244,0x728cd4aca818827230f281301,0xe6b16a4a0e6290610092b01340,0xe6b16a4a0e6290610092b420a8,0xe69069388a6429610311342128,0xd4914c3b8c3594410211c42508,0xe6b16a4a0e6290610092b82520,0xd6254e11506190e102d0382540,0x7218a958948635c100ce0c2884,0xe6b16a4a0e6290610092bc2888,0xe6b16a491033144101d27828a0,0x2324a45a1a77298100cda82c08,0xc6b90951d6620c4101527c2c20]),
(0x483314091946b39c816001e,[0xa071cc15a04c,0x41324ae020ed],[0x6ad0e4a8e4604a61884b40415,0xb124a6391481b1a1038e0c20b4,0x93296c7350438c410152682430]),
(0x606098243cc098f80039df8,[0x620b5494380b,0x227250b501a3],[]),
(0x486311091946a79481c00f8,[0x227250638da0,0xc8034622b824,0x4133809434e3,0x1c301d026182b,0x41018ee68d28,0x830c850b582,0x607216c11ca1],[0x538eb63504105233144b80415,0x44044e4b1a059d433144c80509,0x231c896b1ca195610208a40528,0x44082b6254071da33144b80889,0x4519c75b5822a50100d2001340,0x94296c734e62904100d2bc20a8,0x231c896b1ca19561020f302128,0x63948c7090952da100d2bc2424,0xa70ca96acc2391810208a42508,0xa70ca96acc239181020f302520]),
(0x6060e0213f0038474fc01f8,[0x433ac2e6a8c0,0x430994e69c0b,0x43098ee6a960,0x43704cb501a7,0x2271d63419aa,0x4309ccb535c0],[]),
(0x483304091946b39c81e001e,[0x106280221b9a4,0x22339a9400e5,0x223240d2a0ee,0x53386809182,0x4172506395a0],[0x629067589a943941030d1c0134,0x53ad287354c30403110cc40213,0xe6b16a4a0e6290620812c00415,0xb4a825208e0199a8730e940505,0xc69dc920d68114c10292580524,0x4538c56ad0311d210312380704,0xe6b16a4a0e61148100d2b01124,0x4519c75b582195210212001304,0x53ad247354c30403120cc422a0,0xe6b16a4a0e6284041892d02411,0xc3a96d49105704031190102430,0xe6b16a4a0e628c410112d42520]),
(0x6301c001f9e03f3f1e78000,[0x83309c169560,0x83708a6081ab,0x440b5632b806],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_35 : OK 14 L15 (d14_0_35.map (fun x => x.1)) := bat_ok (by decide) d14_0_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_36 : List (ℕ × List ℕ × List ℕ) := [
(0x485310091946a39481c10f8,[0x1a040c8511941,0x42a8cd5a12c,0x1003342223865],[0xc5148640d693b5c10090e00070,0xc5148640d693b5c20810e40071,0xd70c8c005422a1693992c00245,0x3414e6531c2235610250e80270,0xe6b16a4a0e3104062911ec0341,0xe6b16a4a0e6290620812c40415,0xe6b16a4a040384c520c3b40425,0x8524e4599cc28da10088b00434,0xe6b16a4a0e6290620812c80445,0x95390b634e4284061884940511,0xb12464618aa439a101d0880708,0xb0836b9422a1693992c00845,0xa618e51a1c2235610250e80870,0x95b4ca038a818827230eac0885,0x8228a61ad8d71d21008b1c0894,0x911c64628a8335c102d1300898,0xe6b16a4a043384c50103940a21,0xe6b16a4a0e6290610092cc1094,0xc5148640c493b5c102d0e010c8,0xe69069388a64298102d1341128,0x728cd4aca818827230eac1205,0x3598aa4118d71d21008b1c1214,0xc51067488a8335c102d1301218,0x728cd4aca818827230f241301,0x231c896b1ca1950102cf301308,0x712464734a64298102d13420a8,0x9398a85118e6ac23100b142128,0xc6ad0e4a8e4284061884942411,0x7731446a4c3594410211d42508,0x94296c734e3104062911ec2841,0x95b4ca038a818827230f242881,0xd62487119ca1950102cf302888,0xc31069588aa439a101d0882c08]),
(0x6300cc207e600f0f7ff8000,[0x4321561335c0,0x6412cce69401,0x6222cce69420,0x820b96333405],[]),
(0x487310091926a39c816401e,[0x82b483130c1,0x6435c120923,0x640358a32ca8,0x41035c929cc8,0xd3088848ca1,0x54348313141],[0xe6b16a4a0e2184062912500251,0x712c6c491cd50406414fcc0341,0xe6b16a4990720c4101526c0350,0xc6b8e952163118a10112500524,0xb11dc96106a69901014fcc0704,0xc6b909519643840311526c0720,0x94296c734e2184062912500851,0xa424ee635623040520d2b80891,0xd638ea4116648c41014af808d0,0xe6b16a4a0e61148100d2b81124,0xc6b8e9521623040520d2b81211,0x8228ee6b16648c41014af81250,0xe6b16a4a0e628c410112d81300,0x3728cd4aca810407230f301301,0xa70ca96acc241c81030f301304,0x93296c7350428c4101d2681310,0xa3250e635652040311d2681320,0xe6b16a4a0e620c410152d41340,0x8299a74914c7040312d0d814c0,0xa2216d730e930403114af81520,0xc6b8e952164304031152d41700,0x94296c734e61148100d2b820a4,0xa424ee63563118a10112502424,0xe63568510e930403114af824a0,0x92306b389cd50406414fcc2841,0x93296c7350720c4101526c2850,0x94296c734e628c410112d82880,0x95b4ca1b8a810407230f302881,0xd5a4a3538c241c81030f302884,0xe6b16a4990428c4101d2682890,0xc6b909519652040311d26828a0,0x94296c734e620c410152d428c0,0xc225c75886a69901014fcc2c04,0xa3250e635643840311526c2c20,0xa424ee63564304031152d42c80]),
(0x487310091966a39c81e001e,[0xcd4002219524,0xa86806409982,0xc828022235c3,0x1a5300640a142,0x413212e680e5,0x640214c32cad,0x410212e69cc5,0xa8300640b582,0xcd2802222123,0x41335c9400e5,0x642b58a30168,0x832a14c3016d],[0xe2890d4b14b3040321d0380891,0xd6254e1150658c8101d0381124,0x9635027154b3040321d0381211,0x22b9496b10658c8101d03820a4]),
(0x60c070287d8130001e7bfc0,[0x62239aa58029,0x22225a30296e],[]),
(0x65008c207ce1800f9e03fc0,[0x821b8e15b540,0x8110ce0729ab],[]),
(0x6400b0207f8030301e7bfc0,[0x441b5c102969,0x8110c0e6a969],[]),
(0x6140e0207e20600f3e7fc00,[0x4322d41015cd,0x62239a151560,0x82195c102d4d],[]),
(0x630083c87b9f30006183fc0,[0x831292141dc0,0x433a541221c0,0x8251dc340121],[]),
(0x660007d03f0e1860c0ffc00,[0x62095492200e,0x620a4a44380a,0x622390102545,0x434a881415c0,0x1281848550182,0xa448043405cc],[]),
(0x307f07d80600e0e03effc00,[0xa40b1435a402,0x641152a6040b,0xa222d210286c],[]),
(0x66011813043f801f3effc00,[0x85139a11b140,0x83508ad70181,0x65235ca0044c],[]),
(0x1f803fc7f83e1f1f0000000,[0x62204e8700c5,0xa3219c240027],[]),
(0x660082d3061810602864e06,[0x2242d2c390a0],[]),
(0x1f0133f980000f0f6183fc0,[0x82184e87016c,0x4460d0101d6e,0x64430413adc0,0x430a1c45b007],[]),
(0x6031300c8247cc00469f01e,[0x22694ca031c9],[0xe6858b52507314831012dc2190]),
(0x66011803c03ff8070e39c00,[0x6269141031c5,0x8503907124c3],[]),
(0x6061280e020fb8000f381f8,[0x430b98a33409,0x933888094e3,0x64b8a809162],[0xe6b16a4a0e620c410152e021a0]),
(0x638007c0f9feffff0000000,[0x6439422019c8,0x4329101018ee],[]),
(0x63010c282417c030163ade0,[0x2269069601ca,0x2250c8d73120,0x22235c96006a],[0x61ad2c691c7408aa004d4800a5,0xa208a3419c93b1a102d2380584,0x9c8e68d4c5a5022992940861,0xd71c8103163525022992940891,0xe6b16a4a0e6290620812e408a1,0x5320e96906a704025b0d2c0a21,0x81b962494e4329810350e80c03,0xe6b16a4a0e6290610092e81184,0x81b9a2494e43298102d0e81608,0xd4a0e62a9c4184025b0d2c1881,0x95316d718a8390610092e82224,0x8188a4524e6731a102d2382424,0xa4858d71d0531163100fc42504,0xe69582498ea58d01010f882508])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_36 : OK 14 L15 (d14_0_36.map (fun x => x.1)) := bat_ok (by decide) d14_0_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c14_0 : OK 14 L15 (d14_0_0.map (fun x => x.1) ++ (d14_0_1.map (fun x => x.1) ++ (d14_0_2.map (fun x => x.1) ++ (d14_0_3.map (fun x => x.1) ++ (d14_0_4.map (fun x => x.1) ++ (d14_0_5.map (fun x => x.1) ++ (d14_0_6.map (fun x => x.1) ++ (d14_0_7.map (fun x => x.1) ++ (d14_0_8.map (fun x => x.1) ++ (d14_0_9.map (fun x => x.1) ++ (d14_0_10.map (fun x => x.1) ++ (d14_0_11.map (fun x => x.1) ++ (d14_0_12.map (fun x => x.1) ++ (d14_0_13.map (fun x => x.1) ++ (d14_0_14.map (fun x => x.1) ++ (d14_0_15.map (fun x => x.1) ++ (d14_0_16.map (fun x => x.1) ++ (d14_0_17.map (fun x => x.1) ++ (d14_0_18.map (fun x => x.1) ++ (d14_0_19.map (fun x => x.1) ++ (d14_0_20.map (fun x => x.1) ++ (d14_0_21.map (fun x => x.1) ++ (d14_0_22.map (fun x => x.1) ++ (d14_0_23.map (fun x => x.1) ++ (d14_0_24.map (fun x => x.1) ++ (d14_0_25.map (fun x => x.1) ++ (d14_0_26.map (fun x => x.1) ++ (d14_0_27.map (fun x => x.1) ++ (d14_0_28.map (fun x => x.1) ++ (d14_0_29.map (fun x => x.1) ++ (d14_0_30.map (fun x => x.1) ++ (d14_0_31.map (fun x => x.1) ++ (d14_0_32.map (fun x => x.1) ++ (d14_0_33.map (fun x => x.1) ++ (d14_0_34.map (fun x => x.1) ++ (d14_0_35.map (fun x => x.1) ++ (d14_0_36.map (fun x => x.1)))))))))))))))))))))))))))))))))))))) :=
  (ok_append b14_0_0 (ok_append b14_0_1 (ok_append b14_0_2 (ok_append b14_0_3 (ok_append b14_0_4 (ok_append b14_0_5 (ok_append b14_0_6 (ok_append b14_0_7 (ok_append b14_0_8 (ok_append b14_0_9 (ok_append b14_0_10 (ok_append b14_0_11 (ok_append b14_0_12 (ok_append b14_0_13 (ok_append b14_0_14 (ok_append b14_0_15 (ok_append b14_0_16 (ok_append b14_0_17 (ok_append b14_0_18 (ok_append b14_0_19 (ok_append b14_0_20 (ok_append b14_0_21 (ok_append b14_0_22 (ok_append b14_0_23 (ok_append b14_0_24 (ok_append b14_0_25 (ok_append b14_0_26 (ok_append b14_0_27 (ok_append b14_0_28 (ok_append b14_0_29 (ok_append b14_0_30 (ok_append b14_0_31 (ok_append b14_0_32 (ok_append b14_0_33 (ok_append b14_0_34 (ok_append b14_0_35 b14_0_36))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H1 :=
  ⟨c0_0, c1_0, c2_0, c3_0, c4_0, c5_0, c6_0, c7_0, c8_0, c9_0, c10_0, c11_0, c12_0, c13_0, c14_0⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H1.leaf
