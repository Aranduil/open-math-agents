import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3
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
private def d16_2_0 : List (ℕ × List ℕ × List ℕ) := [
(0xc8a048664003b141d071ce0201cc1e,[0x64331cb814e0,0x833b98b414c0,0xe622d0e03c6c,0x164194c74b1c0,0xe41b98b400a6,0xc74380f1ad44],[0x358b428e3825c03148f1046fc2055,0x218a7244d82de00948730c9dc2415]),
(0xc818498640d0f160581300c7878cc0,[0x8b1b1e228026,0x226a1897ae0a,0x227a9644006d,0x6462c05138c1,0x416c1ea48d0c,0x2253483831e8,0x1e1008646a968],[0x1ccf4414d4b9852040312c9bc0d03]),
(0xc80648c649106d605811403373e020,[0x6b118ac7a420,0xab1106c0242e,0x415b1c518086,0x2258c8c300af,0x112d4e33c8c,0x222ac0e63c83],[]),
(0xc80648c649106d6048918032f1e020,[0x6b118ac7a420,0xc750d0d825e0,0x6428130130e1,0x6a03e0d098e2,0xe0820a46b92a,0xe0ad4f22045,0x85031c182c49,0x160091ee2a04c],[0x88628d4f8310972da101c6845124,0x1009185c83a9f06196d1141c88225,0xcce83d675312d104042a061c8825]),
(0xc80a4e0642131918461c0062341789,[0x494416c31c80,0x4322d4f63808,0x18b19c8802441,0x16819c8c0244e,0x10c59c8204069,0xf704c51b54b],[0x192e7c10a6948010d6c38471c04aa,0x30aa4ac2041a0d23c4770cbc00a0e,0x20ce4a9b07b0021aca409cacc440e,0x3c47415cb52420219ac80cf74442a]),
(0xc8384e0648133101c07500c2704c1e,[0x64720ab530e0,0x645b1c701506,0x6462ce533808,0x16440c0673d87,0x64431cb014e6],[0xc4722590784a0335c852cdd40855]),
(0xc98048364213191842306c16141631,[0x262be0a711a0,0xa871d41101e3,0x1075b9830044f,0x5818625392d,0xc1535c5825e4,0xa48182a4bda0,0x2b3a00c7906e,0x1801ae0939048,0x1a4041ea604c9],[0x298749963291a173c10120d741055,0x394f1412c320ed004a41acb8c8055,0x1d0a5b4666002f291c9808f008251,0xc0c6b8ea49490105667a1068a015,0x10684994c5b5c583c4101c5a8a211]),
(0xc80e4e0642130d1846144036940ee0,[0x224398b50ce0,0x161131c700d04,0x1025840e628e4,0x223ac0343d8e,0x16262061038e4],[]),
(0xc80a4e064213191846141066341b89,[0x10219c8c0416e,0x18b19c8802441,0x10259c8c0406e,0x6b431c720440,0x10c11c8b02470,0x10b19c8c72440,0x1e0728261b4a2,0x6b131c720500,0x10c110eb02470,0xa6035cf82829,0x874304380169,0xe46202b12470,0x1cc42c6720449,0x10c3ae0919002,0xf705465b4a3],[0x4006205221b4ab41d8e7a8f7402ac,0x35e54004171a091b08b51d12805a8,0xc4725481ade76c022614918180e,0x18a70823325ed2c10722c7dc1c0a,0x18a70823325ed2c0e822c7d41c0c,0x3cce4a820430642ac4d81ca60440e,0x2170608834a8206bca73390fc442a,0x1d0a5b0b003923104cd790ec0540a]),
(0xc8604e0e4083850641bc03018532c4,[0xe85b1c6004a9,0x188088e902e06,0x2b41c493018e,0x2080d0753924,0x6222930705af,0x62691905052f,0x453016c7b50a,0x3235ca495f0,0x2b431c613ce9,0xa032d4f635c8],[0x30d06bd2e51d05208201acb8002a3,0x4b07b004134c75a90970cfec0a23,0x30907954733820189696a0ecc8283,0x3165120c3039a7525f00905c88a03]),
(0xc980481e42130c1a46107c06960e18,[0x16510cee4bc20,0x1a68148353d20,0x6a33e04701a5,0x1b0490a662860,0xa4334107a543,0x1838240412da1,0x413acae40c0c,0x225b92341407,0x22031c782d09],[0x20ee5b0a25192483c610342a8a034]),
(0xc980486644133111c470cc047833c0,[0x41818805392d,0x41335cf48150,0x643b98810161,0x1420be0d380ce,0x223b9af19944,0x4182546239a3,0x1cc21c4143c6b,0x22818836b92a,0x200125a619424,0x18088351d2d,0x223293078dae],[]),
(0xc980481e42130d1a46903c46140e38,[0x1c37950700946,0x2238d802c10e,0x470b98b18105,0xe870d625302f,0x65518ee685f0,0xa008d3071847,0x653b9af11941,0x413b98b28103,0x5341c368549,0xee7a0a30094b],[]),
(0xc98048364211151846105c06341a31,[0xe31398b28500,0xa48180153d2d,0x2248cc563a0b,0x6b38820625c8],[]),
(0xc80648e664103d304a10c03d81cc00,[0x832b02282c09,0xc53c0835012d,0x642b1c182c49,0x645b0c90c002],[0x29642b8e610de84840d640d98005d]),
(0xc8604e0e4053c10641bc0301853685,[0x301b4e92300a,0xe82ac2c72406,0x4742e093018e,0xe8601650b8d0,0x418350c50124,0x1a41a93078820,0x30481a442867,0x1662b988008ef,0xa2718085316f,0x301a54d03087,0x1072b1cb024c1,0x625100d7260f],[0x41ee6b16a4a0e62906110118c0055,0x25636090032824815af71ce3c058a,0x418658ded42829288e4038e241d02,0x1ccd180a20b1445c12e43c844218a,0x112f5c14d708262a0e01b02844d02,0x92d5396f81068398a00b02845902,0x296022583119c56a20f09ce4080aa,0xd06bd2e51d031148162cacc82a2,0x30c22846d01d104916e53c8448a22,0x296041983125c56920f09ce3c9822,0x1cce4a9b07818520c4142cacca08a,0x1cce4a9b0795841882042ca40a282]),
(0xc888481e60118d0c431036036c5026,[0xc33bd887356a,0xe6701617b04a,0x414c16c29804,0xeb0398279823,0xa0239af08d42,0x37a0ad5a547,0xc33ad4f0b90c,0x142098a463a07,0x4814415392d,0xc424eb8086d,0x1206406d09502,0xa623a025002f,0x1261416c02024,0xb19d2c7890e,0xe05b90f11861],[0x34cb414477312f1aa010105c00ae0,0x2dd06bce650062290284b0a7c2261,0x2501134ea201c51be0c32cd708261,0xc4c7160d5a1e64a8e101108c82e0,0x25641a8467150f6b20101cd948aa0]),
(0xc8424e064093c106419c030185b2c6,[0x4e0bd0b2180a,0x2011350c50124,0x166431c7100a1,0xc85b1c7100a1,0xa23010c7c16a,0xcb2b988004ef,0x16861805138e1,0x30125444340c,0x10b33007124a1],[0x396a3150d81c6f60044484b5000ab,0x30d06bd2e51d03114800acac802a3,0xd0610089715af3858b540ba80a23,0x296183983124cd291003bce501823,0x94c6b8e41ad264160078506c4423]),
(0xc80c48c608105560d8118263d36009,[0x411bcab501c6,0xab1b98402441,0x21988c5356f,0x14879ccd0c00e,0xab20d2e1040c,0x1c653c011ad02,0x1480be063b40e,0x802a44c83567,0x1069d8951488,0x42b0f01b522],[0x10702bd2c335ca104e802c8282055,0x341063d2e5948112067328c002215,0xca70cad09d887a4825c09582251,0x396a309e41b4a038509640c242581,0x21d06bcc92a96c20c4101c9146501])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_0 : OK 16 L17.flatten (d16_2_0.map (fun x => x.1)) := bat_ok (by decide) d16_2_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_1 : List (ℕ × List ℕ × List ℕ) := [
(0xc980481e42021d1a46903c06160e18,[0x6d341e548144,0x8530db00254f,0xe3720aa101e1,0xa430da95320f,0x65800223392a,0x223aca0625c8,0x10071d625302f,0xb0a12c71047],[0x292f3396c69d102904100c42c2017,0x6a708242a4ed619687c0a182035,0x3e0741963129c46b1210146c42134,0xc04585a7439827c14929818c2215,0x3e0241d641a9c56b1210186704134,0x2d403b0c40a5c383d0d1141a08215]),
(0xc98048364253191846106c02341631,[0x858182d03d49,0x26694900254f,0x283ad4f611c3,0xac8044369d20,0x16912c52e0f,0x62031cb49d10,0x1003ad4f611c3,0xb00254d184c2,0x12c0c1632080d,0x6b01d2c4044e,0x1077006b7b04a],[0x25af6384140d70514e601067c0255,0x3587181484acc17c0851386585111,0x198f2c0ed0202b19049728c088055,0x2542230c5404ee00deb6c0bc48215,0x2d4941dc600c2f291ac808d488251]),
(0xc830483e48005d60589031837c1c20,[0x415b1c548c80,0x4160c8583809,0xa45b8cf0a802,0x221a5c082cec,0xf01a5480b402,0xa435cf810e6,0xd498e85be0c,0xc12e0929824,0x6534a4431f0,0x14b215a60b1ee,0xa72384178d6a,0x8502d4f099c2,0x14043c6e314ed,0x2060d62838a9,0x164615a60bc02,0x2006a54830cec,0x1070293070daf,0x802ad4f138cc,0x2010d653b989,0xe38dea11501,0x2096006231c2d,0x12c800226ac66,0xce7910d2b14b,0x3141c762829,0x18e114e323c2b,0x802bd867356a,0x80595a613d8e,0x20e50c8538828],[0x25103096a61dcf29061034f980a34,0xc4f728012159032d2869c8c81541,0x3dcd51209418a23802b1b0e501d01,0x292f3396c6c0a33a04101041c204b,0x25ed0b88342a02015863ac63c8215,0xcce83d675312d290410206388834,0x1d6c1bd0533a04125a1028b4c8a14,0x250e3ad507b0a620c410345c08a24,0x208734a208ce6591ea624c049809]),
(0xc8284b066011e101c074418c6010f8,[0xeb331c548c80,0xef1b96511001,0x180599044c0a7],[]),
(0xc806486608007d685a10c231f1f000,[0x641398b02425,0x6428130130e1,0x6412cae62420,0xa37110714121,0x4122cae03c6c,0x222b8047ac6a,0x83615623b830,0x644958038a0e],[]),
(0xc980481e01130d1846903c46140e38,[0x413b98b02505,0x8532930701af,0x2261e034140b],[]),
(0xc980481e03130d1842903c46141e18,[0xa83b86a081e2,0x223b1cb1a500,0x2259d2e4140c,0x582546139a1,0xa48340653d23,0x226212b1b807,0x8d041ea60cc9,0x1077002b5304f],[0x1db05b8813158f50c084886780255,0x41e959ca4019830a04e6a8dfc1055,0x1983225e5120ed72e01028c4c8017,0x14873246b531a883c0e088d8c8215]),
(0xc8a048666011b109c070c603e1cc00,[0x412b9247806a,0x1c0514c7111e1,0x834896583801,0x227140f1b544,0xa00b86451c4f],[]),
(0xc80c48c60850796058118262b36009,[0x812a46b3b990,0x812a46b80187,0x625b8cf22805,0x802a44e8216c,0xe3a0a45092f,0x10a03e0d71cc2,0x20798ed5c143,0x2881cca4bc0d,0x804950e608f0,0x804b98b408a7,0x1232902c74167,0xa02244b3b990,0xf0a9636b8c7,0x1e0520623b8cd,0x270d0f29944,0x6b114cc70404],[0x41e93118a394287346202cf540255,0x10a941c2603d4b70dac808d645501,0x29611258824060338ad79ce7c8215,0x48e83c4541d401b12b6986dc8815]),
(0xc818498600d0f160581300f7878cc0,[0x8b1b1e230025,0x645b1c6100a1,0x4f0a96468068,0x1420be08201a3,0x416a9804120f,0x14c13e0d19c24,0x1641b1c6100a1,0x830ad4f63845,0xc1aca612481,0x1f00a9a821c43,0x4153e08181a4,0x4153483831e8,0xc50248b83987,0x10434223b149,0x8372d4f30805],[0x35c63bd6a6412100c4522115c1c03,0x1d4c5bcc96ba0100c45220b7c620c,0x41ee634c8225431156101d0dc6244,0x41e64b9aa42ce3130810149808807]),
(0xc80648e64c103d604a10c033f1b000,[0x6412cac72420,0xab0b0061a444,0x851b0f010121,0x209380a34308d,0xf00254d19504,0xf00150d22543,0xc42b00912e01,0x642b98282c29],[]),
(0xc8424e064093c10641941301a532c4,[0x47624c180168,0xa831d405c1cc,0xcb431c7004a2,0x2559dee60cc0,0x1072ae0c72406,0xa23010c5416f,0x83035cf48550,0x10159c4c71920],[0x3c2e411a0330471954b824ddc1823,0x101124cb231c568e0f51ce484423]),
(0xc80a48c64810796058111063d36009,[0x4419540641cb,0x6b131c500486,0xe66a00f4a830,0xc74340183d2a,0x165231c300449,0x107035cf48550,0xab19020625c2],[0x3c6e411a03154b088ec824db81825,0x11033245001d6a6342e794f104425]),
(0xc80648660c103d6058110231f9b300,[0x1620b1e5180c4,0x16a104833398f,0x415b1c428066,0x14b089c478066,0x830244b3b990,0x14b0b8cf22043,0x180824c522da3,0x41598832a98f,0x22538cf1ac04,0x1450190d0be02,0x1d01a92712081],[0x2dea638e61b60941481008c644223]),
(0xc8424e064093c006c19c13018532c4,[0x166404ae03ce2,0xcb3942e63d00,0x74153058d8e,0x474302680169,0xcb4142e03cec,0xa6701677b10a,0x64035cf82829,0x1070152c72e06,0x64035cf48550,0x622340153d30],[0x3e07225c3030cd2ad01128e0000ab,0x41ea4b9a341ccc014815889b00583,0x25cc100b07ad4d184e62208084423]),
(0xc80c48c60850796058111262b36009,[0x435b8cf2a804,0x242a46b38190,0x1651b1c402441,0x18522e0910403,0xc053e0d10503,0x104850d618e5,0x100535c7325f0,0x692902c74167,0x14803e0d11cce,0x8f7296338048,0x187825480b485,0xa82244b3b1d0,0xf520626b8c7,0x1a03c1e849941,0xc00b1e38096d,0x1e0518ed10503,0x804b98b408a7],[0x296732590184851380d7a0d4c098a,0x4031116e440e6530ad7a47dc0a0e,0x10702bd2c335ca104e802c840205c,0x14884b44333d413820b730de0224c,0x150f53841236005a58331c714248a,0x41e91858a390406b8a65a0e982588,0x1071a4c12416a634ae788d78821a,0x1071a4c12416a634ae788d88821c,0x34ae83c81009875a069518604881a,0x346e83d8100945324eb4106b8881c,0xda20a8c74416e791202b0e94888a,0x161224c7540622b98d7a0e9c8a0a,0x1161124a7540603398d7a0e848a0c]),
(0xc80648c609106d6058114232f3e020,[0x4b0b1e3200c5,0x1621840f2b8cc,0x83614c148970,0x4158c8578186,0x4b0b1c4180a6,0x225b1e3200c5,0x221ac0f2b8cc,0x1e47296238028,0xac1ae0909002,0x225b1c530083,0x1006a92733a0f,0x415b1e622865,0x411ae0c310af],[0x39e82b56a38c2914180218e102489]),
(0xc80c48c60850796048318262b36009,[0x286c1ea49ccc,0x1016c1e648147,0x1c42ace91a002,0x1808048568d26,0x3114cc2056e,0x1641398542460,0xc078da11314b,0x16c1ea49ccc,0xa04902c70e07,0x10313c8e3016a,0xa798e1141a3,0x62701657b08a,0x2000b4a9530e6,0x4b180857b1c6],[0x150f53841236005a583398714228a,0x39e82b56a38c2914004330e1022c8,0x296732428040851b98d788d605580,0x68494e20c18b6b9467905b461c0,0x31af2b850018644a8e142c71c6580,0x20891858a5bc40695c681ce64828a])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_1 : OK 16 L17.flatten (d16_2_1.map (fun x => x.1)) := bat_ok (by decide) d16_2_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_2 : List (ℕ × List ℕ × List ℕ) := [
(0xc80c4e0642121518c6188066149b81,[0x1a1341ea480a4,0x16819c8c0244e,0xe4131680246d,0x8e7844b32060,0x87621b01012b,0x8b400430bd89],[]),
(0xc80648660c103d604a10c333f1b000,[0x4122cac0186e,0x1c5081ea21c43,0x225b1e619404,0x836092b0b805,0x832b0f00a402,0xe0825481b9a4,0x640b1cb82445,0x2012d4f619c4,0x640244b831c7,0x64015300b0e2,0x415b8cf22803],[0x10702bd2c335ca104083ac83c005d,0xc4f24165625ae518e1020bc80217,0x41e93118a39428035c21acf500255,0x396a309e41b4a081c284b0c241815]),
(0xc8424e0640938506c19c03018532c4,[0x4e0bd0b500c4,0x4322930781a1,0xa13b8cb1bd00,0xcb4142e03cec,0x2785a43254b,0x47424c160170],[]),
(0xc828481e48105d62581031837c1c20,[0x4b28403625c4,0x83714227816a,0x642b84151d6f,0x85701625302f,0x33b9217ac48,0xe08254808da2,0x20124ab3b070,0x6e381ea09502,0x1125c381d6c,0x8372d4f100a1,0x412ae0c1a48e,0x14f401c3314ed,0x802b1e60b562,0x1a0818ea4bd0c],[0x14cf02d47709b0425832048b01819,0x194e608eb790602c10d0a47a01c09,0x40f138c51c18d3ad484903842219,0x41ee6b16a0a507314831011906218,0x24836354b818a279dc102117c7408,0x1d03838cb208202b5e9628e5ca209]),
(0xc8064e0648130d0c429a00729260f8,[0x4b404063bd8e,0x221bd8672c0a,0x6750041831c5,0x41599cf40c0c,0xe04104e4a970,0x1ea1b9a511001,0xef7296228024,0x1e75382222c65,0x207086f4194b,0x56906f83949,0xe64302280169,0x18832e0909c02,0x2242d4e63ce6,0x201bd8672c4a],[0x20aa4acee61a0f20c41034bc80a43,0x903514d04b1ee590e10342140d50,0x1027289aa5b0c37a00e4c0f1c20d1,0x56d79c05141c8219436248202451,0x2d402b1c83b489341e3104f508a41]),
(0xc8304e0648136102c0da0180d099a9,[0x242ad4e33ce8,0x10b29ccc0248e,0xe64308580169,0x242bd0b019ca,0x242b8cb7810a,0x1419cb83ca9,0x8b4140673d87],[]),
(0xc8304e0648136002c0da1180d099a9,[0x10b29ccc72480,0x855b1c732900,0xab438c03bc24,0x1e0539a320445,0x14986d43e0b,0x18e21cab10d0a,0xef7296513483,0x1e77296510083,0x1653102f4380c],[0x403111063ae0e615ed4a871c0c4a,0x41e0135883b8293146b228ebc0d42,0x352e7c1873148342c4102871c88d0,0x2c89184c7415a0638507a8ebc8a50]),
(0x88624e064053c106419c0301a53285,[0x1cc320075c0a2,0x4532d4f601c8,0x1c12bceb180ca,0x43241ea4b5c0,0x16c32027024a2,0x1ea08cc56b804],[]),
(0xc8064e0648130d0a429a00731260f8,[0x415b8cf38c08,0x162404063bd8e,0x413a14e60c0b,0x353e0d098a2,0xef7296220025,0x1e350022299cd,0x415a00638d8e,0x411bd0652c0e,0xc7430414b570,0xc76202280d69,0x18832e0911c01,0xc74304148170,0x2242d4e63ce6],[0x903514d04b1ee22da101c21405d0,0x30d06bd2351d022adc1010a440a43,0x41e0135883b8291ad46290ebc0a49,0xc462018a5b4a743c2e4c0e3c2449,0x2d4d216073212e131e100d17c24d0,0x2d40135c83b0291c1e6290e688a41]),
(0xc80640e608007d605a10c331f1b000,[0x642b98202c27,0x415b1c431460,0x6462ca203829,0xab1040c710c3,0x832b1c182c40,0x837052b13005],[0x1482404ea5bcc04b58e1c0d642095]),
(0x88624e0640d3c106419c0301a5b284,[0x306a54360082,0x2f129662140d,0x14478c4d74020,0x1a408c4a4c1e0,0x8d50861025f0,0x436a9247c020,0xa6039877ad0a,0x8d50c41025f0,0x302340953062,0x10762e002b926,0x107031c64acb0],[0x4cd5b8830152c41e0f1285340a23,0x1d4513881025a362df04182f01a03]),
(0xc8064e0649130d0c431a00329260f8,[0x68618e912e01,0xcb10d0c7a420,0x225b1c8300e3,0x683302280169,0x162098e878183],[]),
(0xc8184e064c133101c07a00c2180cde,[0xcb2150c0246f,0x8b1b1c728106,0x645b1e6400a7,0x835a0ac380ce,0x6432c0f638a8],[]),
(0xc8604e064093c10641982300a5168d,[0x262ad4e63ce0,0x14e1bce521820,0x11c0a76b149,0xe53398b0050a,0x65a1ee110ac,0x1e72a96e004c3,0xae59de132868,0x168331c7024a2,0x1b00254360482,0x1662a1e0389cc],[0xd897940d2416e504e64089140a51,0x3170238e240da053c253242442541]),
(0xc806462603130d18469c00f6140ec0,[0x4141c8c00d6e,0x188110e30402b,0x10259c8100d8e,0x6f510ad080c2,0xe440a0c58061,0x223ac6c71100,0x18859c8148c40,0x223ac6c4100e],[0x403110aa6a2077b92c59872800ad]),
(0xc80648e60c103d604a10c233f1b000,[0x6412cac72420,0x83281270ba02,0x642b0f008122,0x165610c218029,0x65611a909e02,0x644b1cb80805,0x782548239a3,0x2222cac71860,0x6120a055a98e,0xe0ad4f1a044],[0x41ee4b58b1146850406390584005d,0x30d06bd2e51483120e102cc280217,0x41e93118a39428035c21acf700255]),
(0xc8604e064093c1064138231185b286,[0xc55b988784e0,0xeb2a060325cc,0x2732140641c5,0x1c531dea58c28,0x10b3992c70805,0x1613144c7010f,0x1c57a96331c01,0x1c53296778d01,0x1a4041ea10469,0x55b8e61a90f,0x206894f61890,0xe1a965798e4,0x272a140641c6,0x1a0241ea48c22,0x10061c492c166,0x806c1e118949,0xeb4152070d86],[0x2dd02bce0525021b4243307f80a31,0x1829810604304d7154b3bcf241831,0x1c163ca959c8a134c34410fc1a11,0x41e01358a385c530c8b424ebc208b,0x35cf4c16c51cc2094801a050020a3,0x3122514c768dc183c0b410a1420a9,0x10302bc6a608cb3a5ae0205344831,0x2d41419c3131a92920079cf745811,0x350e83ce40ac66130aa0245e88891,0x2c89184c0434ae609f03a8ec08a11,0x41e01358a385c530c8b424e68a089]),
(0xc8604e064093c10640b8231181b28c,[0x27729001c0c5,0xef72966180a4,0x161321ee100ac,0x6a0be0d2900e,0x742e0971185,0x27416003298e,0x475b08934008,0x2478c4d7400a],[]),
(0xc8604e064093c1064038231181b28e,[0x1e758cce228a0,0xe1321402c1cc,0xe01ae0972085,0x1613144c7010f,0x20608a66bd10,0x1612a1e6009cc,0x2702145619d0,0x6a010ae69df0],[0x3e02195cb499876902a020df80554,0x10272ac603244f43a0d530a7005c4,0x8ee63c261ac0554109234cfc05c8,0x30d06bd2e520e11100b194a140c54,0x8aa4c0241a00773d6c334cf80d44,0x1daf5384132d891c1040146f42454,0x8ad820241bc0b619c951cbf02468,0x82d1a0a082c8a619c979cc0424c8])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_2 : OK 16 L17.flatten (d16_2_2.map (fun x => x.1)) := bat_ok (by decide) d16_2_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_3 : List (ℕ × List ℕ × List ℕ) := [
(0xc8604e064093c004c198330185b2c6,[0x166721e138805,0x1cc3956653d03,0x181124cb8010d,0x16831c4c2a40e,0x1220c1682300d,0xf539a430465,0x1cc3940a58cc8,0xd810221bd2a,0x20b4b0223b503,0x2c121b03012b,0x404848d5be08,0x14b2990c788ee,0x67142b521e7,0x2c124c869d70,0xa63ad4043d8e,0x801b5cf80549,0xae31de058d48,0xc05a1e12b847,0xa65b9877a900],[0x19d06bc202a968124ec1902f00c54,0x35cf4c163518e1114082305000d44,0xd48714c101ded22c50624b581832,0x2dd013ce6521242b40160c7d01a22,0x14670da8095e412d3061cb401c12,0x19e5638623a2004a82d5909b41c22,0x2dd063c41510a919c0d320a2c1d10,0x3121580c86b8b0129e419ca181d40,0x28d06bc40620e91942b238a6888a2,0x39502bcc06086b3a4244344ec88e0,0x2dd02bce6521221b4046047ec8a22,0x1161124a7519cc68e0f020ed48a60]),
(0xc80a48c60810796058111263d36009,[0x85131cb82460,0x1651b98402441,0x20e3808550928,0x4158c0c794ce,0x401988c5416f,0x1c0111ea59c65,0x812ace9181cc,0x10d01ccf80549,0xa798ed14103],[0x10702bd2c335ca104e802c7f02055,0x29611258824060719a53bce7c2095]),
(0xc988481e42130d1846103c46140f1e,[0xeb439821802f,0x10772d4f08062,0x1e372968310e0,0xe872d430b1e2,0xe85b9821802f,0x14f1b9a639488,0x1071b9815096f,0x1c743c4151563,0x10b3b9821802f,0x14f198ee2150d,0xcd510b01a40f,0x1033ad4f611c0,0x4159d2071588,0x10e3ad4f08062,0x1ea180cd39488,0x6879c8d7314b,0x1c77a0a01894b,0x223aca0425cc,0x1a62293079403,0x20f1a8cd39488,0x1a62014f49470,0x10772c411b00f,0x149335cf80ca4],[0x2d442b1ae7a50619e010091580c8c,0x2049599a41b9857c0e1028fb81c44,0x1db05b8813158f50c084885ec2251,0x1983225e5120ed72d41040c4c2524,0x41ee6b16a4a0e629061009198448c,0x21a25c0cc4b86a790a101ca545444,0x3110539ab214cf124e100cca86250,0x34e9429f06106b288c1038e546424,0x19822a5e41a0ed72d41040c286520,0x41ee6b16a4a0e6290610091a082c0,0x11200b06f7296231d0d2c080882c1,0xc8f3c12572d4d62041018928a083,0x2809185a4439827c0e532ce48a281]),
(0xc8604e064093c104c138231185b286,[0xc541c2e6280b,0x106594403858e,0x662ad4e01dec,0x61510ae681f0,0x16831c4c72405,0x1ea0b9a430c05,0xc329dea581cc,0x361db02a92b,0x20d0118950c41,0x17a844341a5,0x6153e04701a5,0x40621b03052b,0x1cc594e67a903,0xa642c2e63c07,0x18801c492ae06],[0x8aa4c0241a00773d6c698cf8054c,0x35cf4c163518e1114086105000a54,0x41ac325e51a00a5b82221c9f41254,0x41ee6b16a4a0e6290620811941814,0x5275b408139901bd4629081c1854,0x2d4521dc3131a90a200798f741a14,0x2c433154c4040e491f069cddc1c14,0x8ad81c241bc0a619c95a0c04244c,0x18694402229c0d73d4b610f2c250c,0x206f4c0ee519611140d61051c4c14,0x8ab71c2d1a1ea61810224b1c5414,0x1c26c0a959c8a0b0c343d0fc5814,0x15d06bd281a96111c0c3109186504,0x1caa6ad011008f1ba0c498fd08254,0x4166491e86a82e030433951949814]),
(0xc8604e06409285064198221185b2c6,[0x16861927100a1,0xa1339885016f,0xc862c012b847,0x455b1e0434c9,0x10c5a4203c045,0x60235ca815e9,0xcb438412bc07,0x1e72b9a33014b,0xef2a96e180cd,0x166620012b847,0x16c320022a427,0x168331c50a4e0,0x10c32c022a427],[0x15d06bc412296349d0c0189540a70,0x38a408d4d8092f59d006189541870]),
(0xc88248364213191846105c06341a31,[0xe812d4e63c03,0x4138c055a5cc,0x6242e0c72407,0x856980a0be09,0xa43340a0be09,0x162da41bd27,0x4019e0872985,0x806c1ea620c9,0xab0b1c7489e3],[0x2c09405c21b4c47c0ac51ce881055,0x208e10d8a59930005a53bce582035,0x10702bd2c320ed72c410287dc2115]),
(0xc80e4e0602130d18461440b6940ee0,[0x41720670316a,0x10b131c722420,0x4158d07031cf,0x41431c720d60,0xeb1398342420],[]),
(0xc8604e064082c5064138231185b286,[0x1e72ad43335c0,0x1614144673d80,0xa60b98852c0f,0x140704642c1e6,0x14b19dee698a0,0x47431604b4d0,0x4c021a90ae06,0x20b4b50239183,0x1300350c188e4],[0x34e60952b8118e43d4010c5f40554,0x3dcd3920c1a1611140a4981a405c4,0x3dcd2220c181671242a314df81454,0x3dcd2220c181671242a314de01c50,0x298d1116e40e00098ef494d401c60,0x41891a1ee1014531c8b684e8c2544,0x3a0b1b1ea2912111c0833424425c0]),
(0xc808481e42130d1846107c06960e18,[0x1851406903427,0x16510cee03c29,0x2032a4416b006,0x2242e0c024ee],[]),
(0xc8604e0640938504c19823018532c6,[0xcb4142e03cec,0x61510f07240f,0xe258588040c9,0x1e77296129883,0xce594270290f,0x160304ae41de2,0x10b31c012a5cc,0x1890416819c4d],[0x41ea1b9a83148c0244159ca0c05c1,0x208b5012608d82740ed79470c80e1,0x116d180a7519cc08a0f4a0e688261,0x34c4581220b0a873c6a81c678a0c1]),
(0xc8604e0640930506c19823018536c4,[0xef72966180a1,0x203c1c341149,0xcb414403bd8e,0x1a1241ea48062,0x1a053e0428866,0xe8031c682ca9,0x14f1b9a0098a4,0xe242e0900586,0x474a00c59a01,0xe25b02934008,0x65944c7b50e],[0x1829810604304d7154b79cf240545,0x9b05b92008c8863d4729863020c5,0x20304b9ac308832bd4b01c3a822c1,0x9b02b9800a1263bc6b51061c2445,0x280b821cc6948730c417a506082c1,0x56f2c04a70ce943586010a7ca0c1]),
(0xc8604e0640928506c198230185b2c4,[0xef2a966681c3,0x640a9307b40e,0x2d20c4083d2a,0x1a1241ea48062,0x1c53986a43c0b,0x1e72b9a358146,0xef515c61ac0d],[]),
(0xc828481e08106d62581033837c1c20,[0x1cb10c8503c29,0x22231cb024b0,0x227152b23060,0x4b09523201cc,0x2e10c854a967,0x1d0380224112a,0x1c33a0415152f],[]),
(0xc8604e0640928504c198230185b2c6,[0x10b330222a407,0xe1400ce82969,0x1e72a966181cd,0x1407b9a309486,0x2004886d41181,0xa7031c869963,0xe7a966184a4,0x662a98d7c0ee,0xcb438413bc05,0x47624cb6a010,0xe5039881acca,0xe2624c86ac10,0x106a54460462],[0x141023d2e5a027134ca1b08280c54,0x5275b408139901bd4621481c0d44,0x9707a4281b940290cc3b4d901270,0x182042c6a6089029ded724f1c1870,0x2862695c96009033d613a0a901c50,0x3069290c8681627854e81c7e01d40,0x1daf5384132d891c1040146dc2454,0x41e91858a3b5c53088b020e7c2544,0x41ec121aa71cc5224201ac91825c0,0x545208e95b58e30df0020dfc82e0,0x34ce83d8408d225a8a801c71888e0,0x2886184e9438ad609f002cda4a2c0]),
(0xc8604e0640924506c198230185b684,[0x1a1241ea48062,0x47624cb68110,0x6a704e0240af,0x47621a04c0cb,0x1c50bd0b51803,0x267944b5200e,0xe8601654b8d0,0xe2424cc83560],[]),
(0xc8604e0640920506c198230185b6c4,[0x47624cb68110,0x1a11900f48950,0x1a01c0a74b144,0x1cd2a80f190c7,0xcb2a1e0609c7,0x20488645be08,0xa70398b1990a,0xae01dea59868],[0x38a408d4d8092f59d003309541154,0x25107b0e2334805a8251b8d841254,0x182042c6a6089029ded4b8f1c1854,0x396a2890d8182f490603b03181950,0x3928335500308558c413bcc049260,0xef834667118b525051048b89850,0x310e009aa306072916f1a47a49860])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_3 : OK 16 L17.flatten (d16_2_3.map (fun x => x.1)) := bat_ok (by decide) d16_2_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_4 : List (ℕ × List ℕ × List ℕ) := [
(0xc8604e0640938406c19833018532c4,[0x474058934160,0x1664142e03cec,0x2c42e0238126,0x474858821970,0xa13b96603d03,0xa65b9870290f],[0x1c163ca959c8a134c38210fc0545,0x41ea4b9a241ccc0148158c9e005c1,0x11b05b820194c263d493a060420c5,0x9af538a00ad89241071986b42445,0x208e83d2608d825a8ed01471080e1,0x34c4581220b0a873c6a81c67ca0c1]),
(0xc908481e42130c1a46107c06160e18,[0x16811c6e63c20,0x16510cee03c29,0x571cca141e1,0x67709eb2a501,0xe872d400b1e2,0x1003ad4f611c2,0x415b92341407],[0x2d504b88710daf2a1810183dc2017]),
(0xc8604e0640934406c1983301853684,[0xa74398602961,0x1653982e63d00,0x1654182e03cec,0xa65b9877a900,0xe55b9861a901,0xe5439865a801,0xe2430303012b,0x490416868584],[0x3e07181cb495816888a320dac0155,0x102f2c06a309274356e030c1005c1,0x29a14896e790a6820603b111c8055,0x284e7c0a60b12442ced00c67c80d1,0x1949680eb70c4f41481830a80a0c1]),
(0xc90248364212151846106c06149a71,[0xe98088c2ada3,0x163131c8004e9,0xe142d4f181cc,0xe2030b040dab,0x80785a64254b,0x18b40c813a402,0x1a082546610a2,0xa33e0d090ae,0x14b404ee20dec,0xe910db059580,0xc2250b8082d,0x16340820625c7,0xb408233a5cc,0x2b0212c70c8f,0xf7296829026],[0x50e53c49698ec0406b21467818c2,0x346a389f06100172cc9414e941ac0,0x4ce43c476ad8a041232147041c42,0x102f2b98d30d300284b41c6dc22c4,0x212e791aa58865098ec040d7450c2,0x2d25089cf81983010ed520df45442,0x9e959ca0819840a1cd50ce0082c4,0x44941d90035c352cc523cdb48ac0]),
(0xc8604e0640924406c198330185b684,[0xa65b9877a900,0xe2624cb8010d,0xe0531c5820cd,0x120141686b024,0x10b29c20625c6,0x480c4153d2d,0xe050d902a5ae,0x353e04705a5,0x160314487058f,0x122041686b024,0x1e77186a5b4a0,0x20488645be08,0x6629dea635cb,0x1e772966234a3,0x16a2986f635c7,0x60090af4a9d0,0xcb414403bd8e,0x1c0794835a826],[0x41e959ca40b9ac30c08508d8001d4,0x41e959ca40b9ac30c08508d9c0554,0x3e01119a84b0a770d4402cd780954,0x298d7916944060098a23b8d401d40,0x11b05b8e01a50663d412885f020d4,0xc09804a7519cd608887ace8421c4,0x19af538202ad89141033906c02454,0x41e91018a3b5c530c8b0a0e442544,0x298d794411c00b321277111342548,0x41e438ca87358a588203247f025c0,0x1d201c0ca0aca2221ed63913080d4,0x354f718890ad8200d1039511c8254,0x350e83ce40ac66130aa02467c88d0,0x5642a44750dcc69a0f020f6c8a50,0x39e01c16a698452212161d130a0c4,0x54911c065b58e291f01a0d24a2c0]),
(0xc8604e0640838506c1b823018532c4,[0xef7186158145,0xa17186a03ce8,0x166414403bd8e,0x1a1241ea48062,0x180d0753924,0xe62a14e5840c,0xd4886463e0b,0x36a93079c85,0x14e78cc521c01,0x1610192879c4e],[0x155013903218ec4bc0b68461c20c5,0x41ec4a1aa71cc520c4102c95421c1,0x208e83d2608d825a8ed01471880e1,0x1657882d3c1c61a989220a148261]),
(0xc8604e0640828506c1b8230185b2c4,[0x1a8624a780162,0xef5140d72c66,0xcb2a1e0609c7,0x640a9307340f,0xcd02d4561de2,0x1cd78d6521c0a,0x490416c0b504,0x153e0470866,0xcd2816c508ef,0xae3986a43c0b],[0x34101bce662029115ca22cc481454,0x3dcd2220c181671242a298de01544,0x2862695c96009033d6141ca901854,0x340f740e662029114835a88401a50,0x190e788e964025690605a87a49850]),
(0xc80c48c64810556058121063d36009,[0x1c32ad4203c81,0xa31398b50480,0x10451c456a5d0,0x6b131e628404],[]),
(0xc80c48c648105560d8120063d36009,[0xae2296300447,0x6e2ad420bc80,0x1a581140608e9,0x2053e08718e3,0x6e2882a23c0b],[]),
(0xc8184e0648133101c61c01c0780cde,[0x64721453980b,0x647b8c50214b,0x881b1cb280e6,0x1862a1b01a404,0x642a1ee62d46,0x834156e63ce6,0x643154f63808,0xa3219ca641e8,0x6442ca63bd8e,0x85199ca401ec,0x68610eb33805,0x832bd0c72cca,0x25519c3821ed,0x1013b1c381569,0xa61b50c7c08a,0x125618836a910,0x83b08381969,0x18e220c55a467,0xce215ea63468],[0x82c180ab53890399af4a0fe42095,0x35e861d45740c458403125014209c,0x41ee6b16a4a0e6290620811a48095,0x41ee6b16a4a0e628c410111aca090,0x1d4c714c9441eb2040d10d08ca091]),
(0xc8064e0648130d0c449c00729260f8,[0x2242cc03bd8e,0x1ea1b9a511001,0xeb4392411401,0x2270168530e3,0x20b3a0a40a5cc,0x6a33e0d11401,0x221bd8052cce,0x10762e0911001,0x1c013ceb1902a,0x81715075416f,0xa17106a5c1e7,0x167720a408122,0x683143489a8,0x225a1e0619c7,0x2278d60531c6,0x1709e341947,0x75a0a41392c,0x8353e0d714c1,0x1053ae0973081,0x16a3b82223d05,0x10335091918a,0x1c608d0c7b44a],[0x316e495a78094f1910101841c02a3,0x31ae83d6a4a0e520c4101841c0847,0x35cf4c16c518e2290610205442047,0x30620acc76900a8390f4947c82055,0x30d06bd2e520e22906102ca4c2243,0x30c26a8600a0eb7408f4947cc2249,0x30620acc76900a8390f4947cc2251,0x356f509c748d90214c10205442283,0x30c26a8600a0eb7408f4947c82289,0xd0e53489780b0089863ac60082a1,0xc8e7c1055312d104063ac6008845]),
(0xc8224e064813610340da0180b099a9,[0x188218eb024b0,0x16829ccc0248e,0x18b298e80a480,0x893a0106184b,0x188598e4040a9,0x1e0704432b54b],[0x20aa4acee61a0f10483034bc00a58,0x1584785cb5020969d06188f2c8a48]),
(0xc8184e0604133101c41c01c2704c1e,[0x167231c82a460,0x64718e87b00a,0x166239887a460,0x222a8e07ba0d],[]),
(0xc8604e0640d3c1064198230021b28e,[0x14838cc523810,0x47424cb83004,0xe1600c582969,0x1820a4cb6a010,0x1e8700cb188a4,0x143010ae69df0,0xc0794417316a,0xf538251acc4],[0x32061bd2e52da400448394b5001d4,0x40d1214e7aca3618893c082805c4,0x106f300292b1474356e808a9005c8,0xc02238ac4b42783cc852c7a420e8,0x20ad4bd6e32983240070888b824c8,0x346e83c4902cc13b10a29063088d0,0x342e7c12b01ccc4148350861c88e0]),
(0xc830481e48105c62581241837c0c20,[0x412b9841ad40,0x41531c482ca0,0x832ac41781c6,0xa3b9af09102],[]),
(0xc80648c649106d6048920032f1e020,[0x412a96e1bc80,0x16a138047a0a1],[]),
(0xc8604e0640d3c106407c030181b31e,[0xc5431c708162,0x41621a928206,0x41621b02a926,0xc5431cb13ce1,0xc542c413bd8e,0x41640c56a909,0x22301887c0aa,0xa61010c7ac2a,0xa0be0d29046,0x1e02a96e090c2,0x412b50c7c0ca,0x1cc320413a4ab,0x182404102b526],[0x41ee6b16a4a0e62906208119c0095,0x41ee6b16a4a0e53100110d19c0815,0x35c87858a4820730c4522d0883880,0x3a09595ac511e100c473210883c80,0x358b495d07914730c41021088b880]),
(0xc80648660c103d604a120133f1b000,[0x83288ea0b80c,0x1650888378186,0x2222d4e03c6c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_4 : OK 16 L17.flatten (d16_2_4.map (fun x => x.1)) := bat_ok (by decide) d16_2_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_5 : List (ℕ × List ℕ × List ℕ) := [
(0xc8060e2648130d0a449c00331060f8,[0x413b98b1bd00,0x180321e282c29,0x1003892c19961],[]),
(0xc8c0481e20118d0a50903e030c50f8,[0x223b98b1a4c0,0x41331cb424e0,0x835140e825ed,0xe612d000bd8e,0x1a0241ea620a9],[0x10702bd2c308e86adc102883c2107,0x1db05b8813018578d4848867c2245]),
(0xc806486620103d285210c93c07fc00,[0x831158874020,0x4122cae03c6c,0x1cc1ae0911881,0x1c8288ef1ad41,0xa07a0ed0c142],[0x148932dee520ec80c41034970205c]),
(0xc8c0486620117109d010ce0261cc1e,[0x833b98b024c5,0x1cb2a5e220023,0x1115aa4be0e,0x168391ee1a4cc,0x83331cb024e8],[]),
(0xc8c0486620017109d210ce0061cc1e,[0x833b98b2a4c0,0xad141ea4a020,0x8359d2e3140c,0x833b0a05a506],[]),
(0xc81849862001f121d8130cc0600cde,[0xc52398b3a460,0x6432cee03cac],[]),
(0xc8180e8648137109c41c00c0704c1e,[0xeb2b92218028,0x147014411ba04,0x1c51816750904],[0x10a9538ef5b50c80c4101823805d0]),
(0xc8180e8648037109c61c00c0700c1e,[0x834398b2bce0,0x8330a919e04,0x16073d0413061],[]),
(0xc818468604133101c41c01c0704c1e,[0x645b1c8298e0,0x64718e87b00a,0x9641673090d],[]),
(0xc8224e0648136103441c0180d099a9,[0x4178c0b525cd,0x160239877a0a2,0x2742c0e60ca9,0xcb604854bd00],[]),
(0xc80c4e0602131918451c00e2341789,[0x2e5946f4a807,0xeb4398348440,0xeb431c348440,0xeb1b1c802441,0x265148e825ed,0x1c413ceb3146a,0x4342c8073d87,0x20b0b9832a0e9],[0x250d2ae0e0894c190c03bc1e82245,0x145063c8d3a86e0a5005981cc2445,0x15d06bd27029664306209095c6405,0x39e849cc208203531642b4ef46411]),
(0xc80c4e0602121518451c00e6149b41,[0x1681b9870a440,0x4142c8073d83,0x1c012d4f38ca8],[]),
(0xc8604e0e4093c10641b82301853685,[0x303a5434100c,0x1070b1c581809,0x10c3ae0928826,0xe570568530c3,0x2013a54363488,0x8d80c400bd2a,0x2351c8d72605,0xcb4144073d87,0x138d8953605,0x1883a4cb808a1,0x301b4e023149,0x70a145819cc,0x1300b08d40867,0x1a41c1e048941,0x203c1ca41069,0x1072ac20625c6,0xe02a061625cb,0x1662a1e0389cc,0xae3a9661bd01,0x1430b9a42be07],[]),
(0xc80648e64c103d6052120031f9b000,[0x8312d4e01c2c,0x830a96e01c45,0x64588ee0a80c],[0x19706b92743c8c28c41028c70821c]),
(0xc80648e64c103d604a120033f1b000,[0x412296e03c65,0x835892c71401,0x83288ea63801],[]),
(0xc826486648103d6058130031f9b300,[0x225b1e6200a3,0x1622840e611e6,0x222398b51460,0x4b0b1c430065,0x4b0b8cf180a4,0x2262da51bcc4,0x1801ae0911881,0x415b8cf1a8a4,0x1020ad4e2bc66,0x412ac0c710cf,0x1620b1e6200a3,0x4172ca61b1e4,0x1c20ad442806f,0x1e5019c242c2d,0x1622840c790ce,0x64600224a970,0x98310d214c3,0x161131e61c0a4],[0x19706b92743c8c50c41014c706450,0x1dae5bd453220460403124e6c6490,0x1d8e7c125234cb50c41020c708823]),
(0xc8284e0648136101c4184180720cf8,[0x1703a48810181,0x674ac0263828,0xcb60c8503d09],[]),
(0xc828481e48106d62581201837c1c20,[0x412296e00cb0,0x2258c85029c9,0x641296573c20,0x8312d4e0bcac],[]),
(0xc8180b862001f121d81308c0600cde,[0xa619d8874080,0x642b907028cb],[]),
(0xc80c4e0602121518c51c00e6149b81,[0x1681b98702441,0x2d3292578204,0x1462be0d0900e,0x221bd0b501c4,0x8e0a90378806,0x40190ec5350f,0x104b50c310e5,0x1c312d4f38408,0x1c10146f4a966,0x1e85044332c8e,0x18041c824b470],[0xc0812cea4b8cd83ca40b106821a1,0x2dd06bce65250520c41030c082285]),
(0xc80c4e0602031518c53c00e6141b81,[0x1071b98b02441,0x1462be0d71001,0x4020daf62d48,0xf7296233465,0xe385632bd09,0x6811c807058b,0xa45182e6a5f0,0x6242c803bd8e,0xc3a04349170,0x10c3806249170],[0x41e4184a9731a23216a01c7c82055,0x298778966402050a5a470cd7020a5,0x104349c012c16a7b8cd430fec21a1,0x25d05bc83418e2081a5628ba42245,0x25d05bc8341cc2081a5628ba02285]),
(0xc8064e0602031d1a459c00f6140ec0,[0x223ac6e63d00,0x1c4188ca401e1,0x4142c6e03cec,0x6b11dee41420,0x611388f41947,0xca7948d74003,0x4809c8058d8e,0x6a73c2231005,0x2e10d675150f,0x8e50c41321f0],[0x18472a5c81b1ab83c81028d9420e4]),
(0xc80c4e0602531918451c00e6049781,[0xc16a92523a0f,0x270ccf39148,0x1c102d4f48ca8,0xe04244e61970,0xe3acc513d23,0xca03e0d110ae,0x208314448da8,0x1e0518626b885,0x2220c0c52d0f,0x85535c60a5f0,0x10312c8c3840e,0x54996e83ced,0xc16a930780a4,0x18350c52485,0x74b98b28906,0x107031c282c69,0x20f684ca490ac,0x75a0a91c1c2,0x12342e0171587],[0x30d06bc640a0e572c49028aac4415,0x10a04052b509d030d8d79cd344511,0x25c01b5907ad42398a40a09e8480d,0x30cf6c04501d0b204697287bc4c05,0x18272a5c8009ab83c6c510d745c01])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_5 : OK 16 L17.flatten (d16_2_5.map (fun x => x.1)) := bat_ok (by decide) d16_2_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_6 : List (ℕ × List ℕ × List ℕ) := [
(0xc80c4e0602531918451c00e2341781,[0x2e5946f4a807,0x16e380622bd09,0x6242c803bd8e,0x6511c2821ed,0x1003a44e61970,0x21b88f39948,0x85535c6825e1,0x18314438da9,0xf518626b885,0xe3a0a919962,0x1233ae0c72025,0x1671b1c80a440,0x75a0a9141cc,0x1834e9230aa,0x36082b23ce8,0x107031c282c69,0x1f0684c52254c,0x10011c8c7406b],[0x41e91858a3b5c2220c502ce640255,0x298778966402050a48d1b8d701c05,0x30d06bc640a0e572c49028ab44415,0x10a14092b538703018d79cd484511,0x182f3c06d0104b621257289b8480d,0x30cf6c045020eb204697287b84c05,0x298b480e329a0f089a4720e745405,0x10071a4ab538d04058d788df45c01,0x296112588238d0180ad79ce4c8245,0x48e83c45430675012b6986c88845]),
(0xc80c4e0602531918451c00e2249781,[0x1c75a0a919802,0x4342c803bd8e,0xc370808510ef,0xc16948f48150,0xa43292d7860e,0x1e01a96e21441,0x10c3804349170,0x167701022b069,0x1695897ae0a,0xe81398b32460,0x106912c52026,0xcb701072892f,0x16a98428e0f,0x6012c8c70507],[0x41ee6b16a4a0e6290620811a802aa,0x3dc01ae09410c2530ed094e7410aa,0x154f638c12086d800eb4a067c2262,0x154f638c120c4d800eb4a067822a2,0xc8b634d07a8e54a0410385a86130,0x396f1410d194e0619240a8b7880aa,0x190311189715a083d4b09c7d480e2,0x2029311aa5b04f281c381cf548262,0x41e42b84801dab3046c524d74a2a0]),
(0xc8224e0648136102c0da0180d099a9,[0x10b29ccc72480,0x10c218eb824a0,0x896416610107,0x188598e44c0a0,0xa402d4e61de6,0x168298ec0a480,0x10429ccc7416a,0x1ee0296519022],[0x4ce83c476a4605b1482146cc0c4a,0x396f6c12101c834144653081c244a]),
(0x906792026c103e06680330f8663300,[0xcc29de24802d,0xc513cec5a420,0xc51316f3a020,0xc54b007789a8,0x225bdc430065,0x227ad86180a4,0x12d3b20a32005,0xc563da910101,0xaf3316240c29,0x4b0048333dc5],[0x3d8e4c16a69d01018a31111904984]),
(0x88384e064c133101c41500c2700c1e,[0xb29c830b982,0x645950c798e0,0x83438ca3bc0b,0x81b9872416a],[0x2d41134c821d804b8a37c0d700455]),
(0xc8424e064093c1064198230125b2c6,[0xe82b0705a406,0x18b320223a405,0x1c531dea40c0b,0xe82ac60625c6,0x1ee0296619424,0x10a71483341e7,0xcb2a1e0609c7,0x14b73ce508cc4,0x125621b038c4b,0xef7296619424,0x1704b068114ed,0x182024cb6a030,0xc9608e80ae0d,0x807a84d74023,0xd4886463e01,0x189008e80ae0d,0x66729057c0e4,0x801a92d7060f,0x2033d825356e,0xe2624cb8050d,0xa050cce821e7,0x53a143641c6,0x14f039a430c25,0xa419dee82d48,0xe543a033280b,0x14070c243b5e5,0x14f039a430465,0x1a881c4c19925,0x10d4c16c39443,0xe01952852e0e,0x519dee82d48,0x1004c16c19447,0x85729077c0c3,0x160131e649428,0x490308d4060b,0x1220308d5c028,0x10081c4c29923,0x10c3ae0930805],[0x29d02bc205a1223b4643307f00a61,0x39502bcc1608675a4046a05480a70,0x31ae83d6a4a0e6288830044240c61,0x306a588086a4c4784a7838e941a30,0x1d201c0ca0aca2221ed7311301a60,0x3909611676980f1060550c7e01d40,0x39e74996a686042a06c00911c218c,0x29ab310017886781509638e4821c4,0x40a40a5ed3880b331c850c7e02268,0x106f138c9514eb4418d0044242461,0xc8f6c04b01d214154e3307f02541,0x3db040041510a658ce97311302548,0x14e20a88d43cc04ad83838e942588,0x8f4c0ec0ac66115ca6a054825c0,0x21c63a9b07ac0520c4c0a4a304432,0x98a198af8100d59d0e0a4a3044a2,0x21242acef0c0601194d638e488a50,0xd8641c8d5160b0a5cf00911c9a10]),
(0xc80e48c608106d60541142337d9020,[0x227106b530a0,0xa1131cb01066,0x1c35bd270a002,0xa20acc41818e,0x22311ea63805],[0x1d0f8380b08c8d4b146288fdc2095]),
(0xc8384b062011b101d01508c261cc1e,[0x167218ac72460,0x163214c70398f,0x64331cb014e8],[]),
(0xc8284e0648136003c07a4180720cf8,[0x855b1c732900,0x10429ccc0416e,0x10c218eb024b0,0x168298ec02483,0x1e0539a228c24,0xc742e0c19125,0x1e772964100a1,0x22035cf4a870,0x43a14c5960e,0x1e77296513481,0x10c598e4040a9,0x1e070d412b44b],[0x2d402b1c83b4891882683cf5005c1,0x2c89184c7415a07314283cebc0a51,0x2d40135c83b0293148383ce680d41,0xcc42b850030e90b5e85a8db820c9,0x2c8e10cc7415af4b150004e5820d1,0x4c42b99000ce9135e85a8ddc2449,0x2c8e10cc7415af4b150004e5c24c1,0x1d4932c90121ae1b1e10144f425c0,0x1584785cb5020969c4830cf2c80c9]),
(0xc80c4e0602531918451410e2341781,[0xeb1b1c80a440,0xa84ba065a807,0xa0484cd5be07,0xf510ad184c2,0x10f10cca5b880,0x10200cca3b88c,0x6b11de0605c8,0x66121ea6388b,0x1a08148a4bcc1,0x1703a46c70505,0x5485cb6bcf0,0x1e81388a59860,0xa798626b885,0x1704b4e1330a8],[0x41e941d8a0b9a029043598d6409a2,0x3dc751603401622242d330d201d80,0x154f638c120c4d800eb42467820e2,0x41e93118a3b9a1280435a0f5c21e0,0x150f538412256d8018331c70424a2,0x41e91858a3b9a4100a65a0e7025a0,0x14e20a88d419ec5b8091c0e9480e2,0x14447840c31e0b425cd50cf7081e0,0x29642a5a8009c683c6c09cf2c828c,0x288c184e9415cf101a682cd9c82c2,0x545208e95b1af181c6820df082c4,0x28ee7c1010118259523698618888a,0xd6e7c0c1024e22a988690600888c,0x282e83d050116661d2368860488c2,0x202e83d23030c4514eb6886b888c4,0x2886184e9415cf101ac82cd88a2c0]),
(0xc8064e0603130d18451040b2861ec0,[0x1071398b52420,0xef7296230025,0x225b1e041067,0x8750208130c1],[0x107325c41b1ab83d41114da082c1]),
(0xc80c4e0602531918413c00e2341781,[0xc16c1ea4948c,0x266948f48150,0x4e1ad4f39808,0x10b3892e61803,0xcc021b01248b,0xc8050768d24,0x929da17320b,0x60110ec7850a,0x268148a4bc0d,0xa45182d7a60e,0x1ea010ad19822,0x2000b4e9530a4,0x1c602d4f49448,0x4342c8073d87,0x1cb3a0a919802,0x6041c8c5844e,0xc3a03019122,0x104850c690e5,0xeb039834a045],[0x41895a1ed1894401ca60b8d7815a0,0x150f538412256d8018339870422a2,0x396f1410d194e0619240a8b7480aa,0x2022195cb51cd02018d7a4df4a2a0]),
(0xc8184e0600d33118447c00f611b3c0,[0x1041b1cb100e1,0x4a0be0d200c3,0x4153e0d1b0c4,0x83431c710161,0x4153e06181a4,0x68231c714161,0x8342c4073d87,0x6442c413bd8e,0x227a9a61c004,0x416a9803120f,0x41521b0230c3,0x645a1e0609c7,0x1c250483821e6,0x2253483331f0,0x646216713801,0x644296e13ce1,0x4153480831e6,0x14f3002270da5,0x10c3806480969,0x22518836a1f0,0x8341c417298b,0x4153e0d200c3,0x16e380642bd09,0x1b0300224b145,0x1cc220eb0a462,0x1001b1670a482,0x83431cb100e1,0x640c1ea61448],[0x39ec311ab8212538403129158620c,0x308e6bcc83aca980c410291588883]),
(0xc80c4e0e02031518453c00e6141b81,[0x1071b98b0a440,0x1075b1c348440,0x103131c700564,0x1e05346232c85,0x188080e91ae04,0x87621211ba02,0xe85b98348440],[0x10302bc6c3244d728e802c7d82055,0x298b480e329a0f0888d438e7420a5,0x18b00bd0b4a8ec6b8831004b820c5,0x1060828222ad86725e869cb1421a1,0x30d06bd2e520e2080a41acb742245,0x30d06bd2e51d02080a41acb782285]),
(0x889845865010f101d07308c8180cde,[0x1cc2920658103,0x227a92d040ee,0x4d0a927401f0,0xc55b1c44a060,0x645b986020af,0xa662d0383889,0x226a9103b80f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_6 : OK 16 L17.flatten (d16_2_6.map (fun x => x.1)) := bat_ok (by decide) d16_2_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_7 : List (ℕ × List ℕ × List ℕ) := [
(0x7180279883d0ce81c19c0301863300,[0xc72a0227016c,0xa612d5040027,0x224c10b19804,0x1073384b024ac],[]),
(0x4f00f0c207c61c3000e0778f039c00,[0x18208c8548208,0x16a695c7600c4,0xed598850414e,0xa43aa0d030cb],[0x41ee62d4941cc520c41034ce49818]),
(0xc8064e2603130d18459c00b6140fc0,[0xe81b1c24ac30,0x1020b1cb200e3,0x10209c837018b,0x18740d6248030,0xe812c6c72420,0x41431cb200e3,0x2241c835a98e,0x2241c8c72c60,0x6535c5825e4,0x383144409a9,0xe84b1cb18810,0x6c41c8183449],[0x39e849cc208203531ab214ef400ad,0x352e83d6311cc461541020cb8888c]),
(0x889845863010f101a073cc01980cde,[0x12b199e4601c5,0x18e292061812b,0xc55b1c402468,0x226c1e953808,0xc5239895c060,0x6462d26038a7,0xf4b9a222823,0xa6612095b803],[0xd492a0023ac8d638c17c006c2115]),
(0xc80a4e0602131918451c00e6149b41,[0x4142c8373d80,0x4e58caf3a808,0x68131cb204e0,0x18e40d2b38022,0x493ae0c70105],[]),
(0xc80a4e0602131918451c00e6049781,[0x4142c8373d80,0x6b121ee3840c,0x1681b1c702441],[]),
(0x26c194011e101f839001898c039df8,[0x430a60f5016e,0x620aa08581c9,0x4372a0102d09,0x625a601539e0,0x853b16f3400d,0x625396104128],[]),
(0x26c1940318101d839301898c039df8,[0x430aa08481cb,0x6272a0102d09,0x620c12f70168,0x4170c9053d09,0x430a50a781cb,0x4358410521e9,0x625396144120],[]),
(0xc80a4e0602131918451810e6149b81,[0x6b13988004ef,0xe8131cb02470,0x411ac887818e,0x18e40d2b38022,0x1c053ce232c65,0x66948a4be01,0x1a60148f80549,0xa790ad140c3],[0x296112588238d0181a53bce4c20a5,0x282c1c0cf7004849d6469512821a1]),
(0x9301811107093106f02304a7988085,[0x838056503cca,0x161291a678203,0xc71016470e0c,0xa032d2c23da3],[0x1c032b1ea71101119698348c89031,0x14ef50c2020966735884c0e84a025,0x31423c02f0110d718ab48ce9ca029,0x1c653208953d90035cb088f70b021]),
(0x383181c301cb015038107380f381f8,[0x620b20f6812b,0x620a56d8018f,0x430b5ec02566,0x430b5ec58126,0x62604095c1af,0x221b5e93418b,0x221bdac82560,0x414bdac42c70,0x107039f02a924,0x236898933c0b,0xe802930239e5],[0x320e7b52b520e520c410183008027,0x160679c8b431ae081431244d08223,0x150b21de6831ae081431244d0a023]),
(0x38c1870301c8614023107e03039df8,[0x2313dac82d20,0x625b5ec42420,0x411a56c83da0,0x437a56c83420,0x620bdac80169,0x436040b6a1e9,0x10c5b46238026,0x620a56c781b0,0x414bdac82c64,0xe6539682b404,0xa4539f03a406,0x857293033c07,0xe6729a822c05],[0x25cf41d4b61862080a46c08d83901,0x258b51d0f71862080a46c08d84e01]),
(0x3981850301c8611c23107a00f381f8,[0x1691bdac01c22,0x620b20f6812b,0x430b0cd78169,0x221ad2c335e0,0xc98006173445,0x2007a5451b881],[]),
(0x3981844301c8c11426107880e79fc0,[0x436ad2c03c24,0x620b20f6812b,0x627a5600b590,0x898002373446,0x8f8002352c46],[]),
(0xc80e4e0602130d18451040b6960ec0,[0x415b1e339008,0x223b98b00d0a,0x1c41286f41820,0x103600224b88b],[]),
(0xc80e4e0602130d1a451c00b6940ee0,[0x4b09de3601c8,0xee58d0228029,0x1c20ad4f38068,0x2242c803bd8e,0x16209dee62060,0x1ea19841291cd,0xa37b9a65a540,0x1674092e08c0c],[0x352e83d6311cc461501028cb86414]),
(0x880a4e0602531918451c00e6149b41,[0x1cc1216702470,0x1c21ad4f39408,0x1681b1c702441,0x1f05148d700c2,0x401b88a441e7,0x170139882a467],[0x7033c243ac49731486942d4a0c2,0x1902bc233244d729075907f0a282]),
(0x880a4e0602531918451c00e6049781,[0x2034080e228ec,0xe12d4f39468,0x4941c107198b,0x1681b1c702441],[0x65119a471d8983d6a4047a8a0c2,0x1d01124cb231d0180ad7a8e7ca282]),
(0x880a4e0602531918451c00e2341781,[0x494398702e06,0x625a1e0391cc,0x1671b1c80a440,0x481b1c704164],[0x190111189715a383d4b01c7c0a0c2,0x1d01124cb23990180ad7a8e4ca242]),
(0x3861898320c831202198340e060cde,[0x832a54e640c0,0xa6539671b404,0x415a0ef6c00c,0x22635eb49d00,0x8349a0e62805,0x64040ce7a548,0x1026040f6c169,0x10c7802b1b444],[0x6222e0f731a13a92541871c0915]),
(0x3b019c0313008c11c20234ca11c31e,[0x8c1b5eb500e8,0x833a96d82180,0x1ac51d0302c85,0x8361c0a5c1af,0x8342d4c31da0,0x1c01260542826],[0x200f291d04ad4c69cc31047180c85,0x200f215d04ad4c69cc31047141485]),
(0x3861918343010c41c808373980331e,[0xc5139683b420,0x64624ef6c16a,0x22320ee5c0a0,0x64629e74c00d,0x16a6348928066,0x12460c0a7c1ab],[]),
(0x3861918343030041c8083f0181b31e,[0x4142dc6034af,0xa66b96252020,0xa64396203427,0x41721a582cc0,0x223200e5c0ad,0x14b6348333925,0x225b506038a9],[0x35ea731604c10730c452047081415]),
(0x76001fc031c3e21c78007070001df8,[0xa622a08700e9,0x430c1af40167,0xa6221ca38130,0x620b16d401e7,0xa4518e84c00e],[]),
(0x3861898210c93106680830cf800cde,[0xa6238ea0246b,0xee328644c0a0,0x2263d275c008,0x83519e02acee,0x169620c0139a1,0x1806ac282bc46],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_7 : OK 16 L17.flatten (d16_2_7.map (fun x => x.1)) := bat_ok (by decide) d16_2_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_8 : List (ℕ × List ℕ × List ℕ) := [
(0x38c1870386040c81909e01406c50f8,[0xc33b98d10101,0x832b20f68148,0x1636014f688a7,0x1682352629c0c,0x168610e02a4cd,0xb610e6525af,0x221c0ee5240f,0x1401bc412ae0c,0x16353dac09ca2],[]),
(0x38c1870386041883103e0110cc45a9,[0x20b788a418149,0x81629057c1a0,0x49199eb71007,0x2b6014f68ca7,0x206a1453c18e,0x168610e02a4cd,0x60140ee7852a,0x7718284b1a3,0xe64b96203468,0x831254f32e00,0x771828131a3],[0xdcf592063a909280226b0c48062a,0x4e55a4487348678c10530a900c2a,0x35cb7a8098208538443330f1c0d28,0xd50311eb3b822281096b0840142a,0x3a057a5011816a11dac3108404d08]),
(0x38c1870383040c81b21d00c06670de,[0x8c1b5ea28168,0x8353dac01570,0x83628a85c1af,0x1a8614c71b804,0x646154f4416d,0x646b20553d0b,0x6c235eb41d45,0xee325a809402,0x837b2055a00a,0x646b16a43c05,0x1901bd0552481,0xe3a441440c5,0x3611ea2c168,0x223012e5c0ea,0x1a941c6c32cae,0x1815b5e339546,0x180434643a8a6,0x1a82b1c721803,0x1ea580640c182,0x1841b5eb40145,0x669d4b70988,0x8c68d6a2bcc8,0x64628a07c1ab,0x1805b5e439546,0x1a131d4c70d68,0x646b0055bd0a,0x1c938022440c5,0x41480c782dcf,0x1802354b41865,0x1805b48332147,0x7718226ad28,0x609d4b4b44e,0x7718a8125a1],[0x2c854b8623002a3b1a883d00c0855,0x3a0d7a9693b0a400c4830493008a5,0x258a82ccd7950321c41038fe809a4,0x20c2015a70adc353c8c824ba80c45,0x1a0d79d022814c08d245b8ac81445,0x35d07a0e520d2c119610283fc1c44,0x35d07a0eb3158920c410284181e20,0x320778c44581280b4aa338b483205,0x214b6244f834e3718a10110383224,0x2064531e0818223b5692b89d03405,0x25066b04f815c32296101ca4c3424,0x2cce4b450795832290101c5443444,0x90c4c064694ea7040b33c9784851,0x41ee6b16a4a0e628c410111b04950,0x9e581d096b9841840b518af04c41,0x39e56a4e4531103040312c4b44d40]),
(0x38c1970301c4604c50118870039df8,[0x620b5ec4016a,0xe6721255008d,0x1886ad4330447,0x620a96c801a8,0x620b60a5810c],[]),
(0x3819846398040c09b018c50267fc00,[0x412152e5c060,0x224b9f021403,0x22724a383c80,0x64139654b420,0x12508883781d0,0x1ea59c4564026,0xa06adc350887,0x1ea580a264026,0x16c680e61bd44,0xd5b0c722143],[]),
(0x38c1970301c460c050118073039df8,[0x620b5ec4016a,0x620b10a581af,0x430b6086014b,0x625041063d0d,0x1907802322845,0xe325482c0e4],[]),
(0x38c1870386040c03909e01406c50f8,[0x126580e263824,0x1495bca414181,0x1600a54f3b046,0x1405bda510d81,0x411c0ee7a40a,0xe64b9880b402,0x20050c850a1e2,0xa4629007c1ab,0xc7581226b82c],[0x35cb7a8098208538582198f1c0529,0x34af1400408d073396a624a904509,0x216700c446852e2c1e6628f1c4d01,0x3dcd618a340a0922d4101d17c4d40]),
(0x5f00f30019c61c0c00e0778f0001f8,[0x1ab3a8a4638c0,0x14b299cd03087,0xad22e07700ca,0x8d594c70414e,0x23408c77c189],[0x31ae5a928188e6080a47c033c0e61,0x418d73c204a062290e652cbb01861,0x40cf7358b5250720c410140541e60]),
(0x3861858383050081b81f00c061b31e,[0x1ed5a8640c182,0xa61352e5a020,0x837b2075a00a,0x1c0324223c0a8,0x41480a67add0,0x60611ea44167,0x14f580640c182,0x64629005c1af,0x1c64940143447,0xc54b9880b4e2,0x1c930022440a7,0xa6035224382c],[0x39e9818e32a08d509610304ec1415,0x34ec33dc85a92520c410409a818b0,0x35d07a0e520c4c499610284101c14,0x5ea7256c821a520c473006e41c30,0x3209798ed5a14520c41038b38308c,0x36057250678861030eb2286383205,0x1dd06a1855a883124c103c5643284,0x40ce4bd0c515a102c4321c8743405,0x40ce4bd0c515a322c4101c8783414]),
(0xc98049664002b009c471cc0271c01e,[0x645b988018e5,0x18e1a0065a887,0x16438c0c72505,0x20e3002219544,0x645b1c8498e0,0x833ac0c72505,0x10499a21a824],[0x25103096a614836840773cf98201d,0x4b07b00411d6e1b4ca424fec2055,0x292e830e302ccf410ad0890682415]),
(0x2781a600c8e03109e180010469f01e,[0x834298903ce5,0xc51040a5b5f0,0x8361de972808],[]),
(0x3807841b9104508c301836030ddc20,[0x16a63da6190e0,0x805b4a253826,0x6d5b00712141],[]),
(0x880e4e0603130d18451440b6940ec0,[0x223a06c71160,0x1c3580a9118ef,0x1cc41c2248170,0x1c359de149845,0x686092708164,0x223ac0373d88],[]),
(0x880e4e0603130d18451040b6960ec0,[0x1070b98b52440,0x4162c8343c07,0xe862e090b802,0x18e41c2248170,0x18a2002881c4d,0x223ad4e43c0c],[0x1902bc413246d728883ac7ec2251,0x2886184e9438af1016d640d782261,0x2886184e9415cf1016d640d8822a1]),
(0x3819846304c540b03019c03c01cc1e,[0xaa12e0f61c20,0x22628af6c160,0x10b634a410061,0xe6725501bc04,0x57c1823a029,0x168604832a5a2,0xa649c0f1ae04,0x83034e642dcc],[0x3a027a504681811ad453988300455,0x15e47190b80983504074b43d04451,0x25e6720eb81185504031343c44c50]),
(0x3819846314044c81b019c60067fc00,[0x22215c95c060,0x412256573c60,0xae4890480061,0x454840f1ae04,0xd62146238e3,0x20053dc13a446,0x6402049695cc,0x83095c95a04c,0x18b035e619d44],[0x19043486184a77a5625389540455]),
(0xc98049c64042e10344d11c00d305a9,[0xa85b1c4018e1,0x8162e09415a7,0xab3902c0250e,0x1053b1c409960,0x16c384850250d,0x401a930719af,0x853018942e0e,0x12c815a122c06,0x83b9845196f,0xc484c55a20d,0xe042d4f2b5c1,0x4302930799ae,0x2b381857a50d,0x181595a93c008,0x127815ac22c22],[0x8a1310ea602036b9e95a0f40051a,0x8253814e4b586590707a0a980aa8,0x25c480186415af52c6209c8040ac8,0x8ab71c241a9897a0d0034b200d0a,0x3140684e41acce13d2582057c0d18,0xd505b90112580215ed31c5f4205a,0x1d4f63963308202160d424600241a,0x35cf5c0810286941cc22b04d42518,0xd8d72c81020aa4c0e27985688858,0x10a5b1af398a4724620c0ec08a48]),
(0x3819846294044c81b218c60067fc00,[0x41238a90406b,0xa20a54f18204,0x1c54890480061,0x10b6b1c430067,0x417956081149],[]),
(0x3807841a9104508c309836030ddc20,[0x1845b5e608142,0x1c22040d4a165,0x85581c15244f,0x417150958c04,0xb290227b5ca,0x16069041315ca,0x1c2204095a0ad,0x607c1872a149,0x1873290078dab,0x41020a96386d],[0x2064531e0819ab495c111c9d00619,0x20b7850728c49229cd618c081609,0x40ce4bd0c51562190e10348741618,0x11e97158d80cc85a8e1008c704618])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_8 : OK 16 L17.flatten (d16_2_8.map (fun x => x.1)) := bat_ok (by decide) d16_2_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_9 : List (ℕ × List ℕ × List ℕ) := [
(0x2661a18090e131c1e180040f800cde,[0xc5229c93b460,0x64324ea03cae],[]),
(0x3861858290050c81b81b00c066331e,[0x22338e95c0a0,0x470a54f30205,0x223a54f32e05,0xa67090909c0b,0x1c73240244025,0x2279d6049550],[]),
(0x38c1870285041c81b09e01806c50f8,[0x10b698a43818e,0x4180dc979c0a,0x16a03da50b082,0x12008cc77a050,0x1686b1c629c80,0x97050780cc2,0x16833527615c4,0x1588ee7a4ca,0x607c18512149,0x168690e62b980,0x148a0f3a86e,0x20f500232a444,0x14078c8513201,0x1842b5eb41940,0x73204960dcd,0xce01c8d4ad02,0xe602d216384d],[0x25066b04f815c352ce1010a4c0623,0xd066b16a13804094e97c07cc0629,0x2cce4b4507946c520e10105440643,0x1d006956a138c40b0697c07cc0e21,0x244a2b8107b42c310683aca900e41,0x3a0c7a5051356a21cc3004bbc1601,0x40ce4bd0c51464588e10348781603,0x1d002b56a138c40b0697c08001621,0x1a0d79d0928d4c104045b8c481641,0x1cc34a050795cc535610105442603,0xc41290107b54c339283aca902609,0x38f023c461958942da10281d83450,0x20a7850928dac11cc45b8c483601,0x5e5809076988b1a40c538c044429,0x2d2e334f078c8c515010085b84603,0x1e482507698ab1882c538c044c21]),
(0x38e189833008310621983407818cde,[0xa63a9a01b964,0x1ac5a0c50a4e2,0x188135eb01c29,0xa63a5436b88c,0x833292e3c0a0,0x1696b02228106,0x10c135eb49c01,0x12f800221b104,0x1696344128106,0x226200f6c169],[0x389002962095e940ced6188040915,0x150b23ced72921030c31404d00934,0x35d07ad4941cc520c41030c901930]),
(0x3861858213050c81b81f00c060331e,[0x41338e9040ab,0x121388c58380f,0xee124c582020,0x17053dc218404,0xc5b4642a146,0xb7a98313481],[]),
(0x3819846204c540b03219c03c01cc1e,[0xe67255023c03,0x1c430c0d3a169,0x60220ce2b52c,0xe602d245386f,0x643b8a95a006,0x20b53dc7124c1,0x5432021bc24,0x64338096a0eb,0x16601da37b88a,0x10b6b1c408062,0x7818a9511ee,0x2013205521ed,0x3220e96b8ac,0x22629005c1af,0x64700e9414cd],[0x31aa790e92ba0858c410184b40c4c,0x1a0d79d022848b031434b8c001425,0x98870ca66bd30384045a917c2641,0x20a7850928c8b73582398c483405,0x19eb71d09815ac50c41010c644660,0x31c8798821ae076a4a10287f44c44]),
(0x3819846214044c81b219c60067fc00,[0x41238a95c060,0xae4890408070,0x49284647b810,0x1cc5b40622143,0x125080648204f,0x1708648256a,0x8302049638ad,0xf54187114c1,0x640b8a96a04b,0x14b03dac09cc2],[0x1e3805092b8472358b5188402425,0x114f61ca65a50d804031388c42603]),
(0x38c1870207044c81b21d00c066701e,[0x4e3040a4c167,0xea598226380d,0x732049695cc,0x90c0ee7a045,0x2232d2053cee,0x2282540799c5,0x169099ea3b04e,0x120094c78204f,0x57c1840a069,0x1c230409540eb],[0x2d40104e8699d02bd2c1908200625,0x29e5709ac3c106584032249740e21,0x40d590433a0cc5160973cf1c2605,0x19e971d4b815a860403110c804603]),
(0x3b01d00047008c264998023269f01e,[0x1c51296c83420,0x4132d4c015cf,0x1af2240542c67,0x1ea814e408062,0x10a01d8e234c3,0x227320a594c0,0xa720c0953db0],[]),
(0x3981c80032c8c003a170bc06122de0,[0xe343da25802a,0xa33416a701e9,0x1ec5150701166,0x6410410425ed,0x22235e800ce9,0x1c62a93058c0c,0x6c0390b4b546,0x16a6150773c06,0x6083dc60ad42,0xe8235e102c4c],[0x1096282219890595cd3bc91840a5,0x205791aa71cc9408235b05484285,0x18830a0f0031424adcd2bcc0cc205]),
(0x38c1828383040c89b01e00c266701e,[0x1ed22d0c0186a,0x41498a702dcf,0x22714c782d20,0x1e55416410061,0xb53dac11881,0xe0598a16384d],[]),
(0x3981c80021c8c005a170bc06122de0,[0x14b619032bc0e,0x831040f4c10d,0x1af3a04100c8b,0x1cf51410590c7,0x16c71cca6a0a0],[]),
(0x3981c80024c83011a4713c018e701e,[0x14523d8b82060,0x1af120053ac26,0x18b729a71a004,0x413360941407,0xae2256c83460,0x4133da8814e0,0xae2256c83403,0x64732095940a],[0x2b1118a31d09715a383c7ec4415]),
(0x5e0067c031ff000380e38380001df8,[0x625040f43527,0x4351de144120,0xc56100e43567],[]),
(0x2c61c2004f020f182184c43f800cde,[0x83324ed7b0a0,0xa6235e93a860,0x22720f05bd8a,0x2272e0053ce8,0xe91b60c2b886,0x487041053d8b,0x1c24040b61d50,0xa64bda302c8a],[]),
(0x2c61c2004f020f182184cc07818cde,[0x64324ed030af,0xa6235e93a860,0x1020b9eb60150,0x834998d29c0f,0x41439ea62570,0x18f4c0411a004,0x833b60c2a406,0x1697a866134a1,0xe9190cd600b0,0x832a4ed830cf,0x1c80820c59c4a],[0x1d07848259548324e36b03d84115]),
(0x2c61c201c3020f181064373980331e,[0x107708c58002c,0xe87083033d85,0x41339e83c0a0,0x1af5a88930065,0x834ae0069dea,0x1c20a0f030185,0x1ed52c8330125,0x412a0ee7b0c0],[]),
(0x2c61c201c3020f1810643b3806331e,[0xe8708a660030,0x22320ee7b0a0,0x1af52d2428066,0x223ba0c32005,0x1020b9e5800cc,0x1c2404c581c0c,0x644aa0f5a00d,0x412b9e8040c7],[0x1d0785064b58411d651a83d84095,0x9d078ce54358102cc45244104285,0x21cb3a9a9641e1014831182f4c083,0x29e97088530d0101d905b4474c085]),
(0x3861c8001cc93041b078370980331e,[0x14723d8b81860,0x833ae0a039ec,0x16a231e771860,0x8a1ae0f600ee,0xa63816c13541,0x4103da6820a7,0xef52e0328486,0x64638ea04169],[]),
(0x3861c8001cc93041a878330980331e,[0xa613da83ac20,0x83629277400b,0xa5bdc42c066,0x1070bd3028c46,0x22320ef6c0a0,0x837320959c0a,0x1408a681da9,0xc50bda83ac4a,0xa602c4853dac],[0xd8752cc1035c8209e92c05004055,0x1d8952ccf835c310405220560c043]),
(0x73000cf91e007d03c0f9860c039c00,[0x620a60570088,0x434040e22925,0x804158b11d23,0xeb6180f241a5],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_9 : OK 16 L17.flatten (d16_2_9.map (fun x => x.1)) := bat_ok (by decide) d16_2_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_10 : List (ℕ × List ℕ × List ℕ) := [
(0x23e1c80133080c78467c00c061b31e,[0x1c20a926600b0,0x223292e030af,0x1af3a08b30065,0x22339ea040a9,0x1ed3a06428166,0x1c25040c2a606,0x1a04248b330e5,0xa67254169c40,0x1075b5e301489,0x12f300e80aca2],[0x3509530f032de520403138c904270,0x21eb828c9734e100c45230b384443,0x29ab719307b1010148311c550c043,0x2d0e4a9ed6040311487340948c403]),
(0x3981c82032c8c005a170bc06122de0,[0xca5946e0418f,0x1c66146a4c160,0x16c538e01b4a6,0x18b5390333405,0x6572930580cc,0xe8035e46044b,0x65519cc7a570,0x20111074bdb0,0xce50cac82560,0xe803da45044b,0x674354b0b982,0x22201074bdb0,0xce5146c82560,0x18b729a829c66,0x82004e84b5f0],[0x62204e832989835e55b87d402a5,0x622050732989835e55b87dc04a5,0x10962822190cb81ded2b891808a5,0x22224e832983835e55b87f80a85,0xd8752cc102082796096b85003405]),
(0xc98849c64002e101c4714c007190f8,[0x832ad0e600e9,0x642b1c849ccb,0x105231cb30ce0,0x10b3b98500c8f,0x18e5a12521867,0x6a7b9a138048,0x185224eb30c10,0x643940b4258e,0x18e5940839864],[0x41ee6b16a48c413a0062911882015,0x3090795473006d0b9025a4ecc2055,0x1982385cf80d28029ab214f002095,0x198d7a867439300044b214f002415]),
(0xc90849c64002e101c4714c007380f8,[0x642a1267018b,0x1a61406953020,0xa43b1c801970,0xcb195c861009,0xe342c0f635c5],[0x1d0a5b0b0019a44b9e3104ec02035,0x315033d6d7250720c4101450420b4]),
(0x29c1c40181c4633023098870039df8,[0x1ed5a86230027,0x620ad8d7810a,0x1485bda138c46,0x435840a441ed,0x85339e9440e0,0xa43250e030ef,0x626840c5410b],[]),
(0xc830491e48106d60541031829d9026,[0x4c0996580089,0x2261964820a9,0x2222ccc724a0,0x105238c25002f,0x414b1060120b,0x369d8952e0f,0x10c309b020121,0x412accc0248e,0x412196c424a0,0xab700241b04f],[0x10f8342a3888e2986c4ace5002a9,0x29642b8e613d096b20100cd9820c3,0x41ee4b58b10caa31c810205842183,0x396229de4199b042581028ad0a083]),
(0xc806496648103d605411c031f7c0c0,[0x83131cb01426,0x8312ccc0242e,0x1841acc228029,0x644b00658a05,0x1302b48c41807,0x1303310d19404,0x1302b10d198e4,0x130618a30208d,0x6462e0513921],[0x41ee6b16a498a3120e10111700554,0x19cd824af3910b60403128edc1d10,0x3e0d311475952e4040313050c4d10]),
(0x91869862f0d0cc1e7983030618001e,[0x1093a84118184,0x1074b08d10141,0x12a2350703070,0xe8629e268029,0x12a4306d0c0e2,0x14d4a20460067,0x12a3b44c20103,0xe85342c1bd24,0x1494342c1ace4,0x10c3a9e268029,0x1074b06d0b942],[]),
(0xc80c49c64810796054111062bf0409,[0x242ae0919d8e,0xac1acc402441,0xa412ccc72460,0xa3131cb30480,0x1843140282c69,0x24581851c12e,0x18520d30584c2,0x209034ac39828,0xe0435cf48550,0x6b139850048f,0x1852246b80446,0x103138c47954b,0x1e0539a718502,0x801196c4246a,0x1cc2146b80449],[0x10f8342a3888e624a658ce5000ba,0xd505b901135e02152c31c680209a,0x41e93118a384a06b8435a0f702198,0x150f53841236005a58331c6fc248a,0x358a12de30120e3992828435c2518,0x674982a63d02592056b911ca098,0x2886184e943c40715ac82cdaca218]),
(0xc806496648103d485610c131ff8000,[0x6428a0673001,0x4122cae63c60,0x8312ccc0242e,0x2090310d218e3,0x1ea039a8094e2],[]),
(0xc8184c1e00d631304a18360a0670de,[0x10962e0218024,0x12b431c410061,0x416416869920,0x835b98979500,0x1095b1c410061,0x10c4ae0220023,0x1cc4246409570,0x22430c04b570,0x1ea714c723403,0x834aca073d88,0xed818aa0bc02,0x1285b1c314081,0x1ea2b9a719804,0xed341ea11401,0x22819286ac07,0x1286048313970,0x1091ae0c70824,0xe0335cf81542,0x140794cd240ee,0x83715095300f,0xe1ad4f49888,0x64015095398f,0x28124c75ba0c,0xa794c7241a3,0x14f014c7239a3,0x1885a42224003,0x7698af13941,0x22019283c16d,0x69220aa5c1cc],[0x34c763a0f29128584031288fc0543,0x1d8d341c9215eb40c410288fc0a8c,0x292c339703a1a41040f19519824a1,0x3130508c870c8b3840d2bca542541,0x41ee6b16a41cc52040910d1706421,0x30ca4adcd41e0223c610151988914,0x414c498441b9075b4a103ca548a84,0x39b07ad863a1442a44100d1709814,0x192f510e8730ad5840314052ca1c0,0x3d4649c856390b68c4104052ca380]),
(0xc8184d866010f101d01700c8660cde,[0xc54b0083920b,0xc55b1c448067,0x12c31d105b4a0,0x127830412ada6,0xc55b009240e3,0x413b5cf82969,0x186494083920b,0x223be0d5a92e],[0x94429c6f4ae08604066b91700551,0x41ee4b58b328e520c410205402470]),
(0x3839c8800bcb0011a47230c5efc000,[0x83135e02acc1,0x18b2a9a44006e,0xaf2016a12061,0x642ac4153dac,0x16a431e0290ee,0x1cc42d202b4ea,0x14b620833bcae,0x14d2156c13861,0x1c8629205c0a7,0x41198ad7a480,0xab629a44006e,0x10e51cac02570,0x16c5388543467],[]),
(0x38e1ca002cc83041b074330980331e,[0x1cc22d2753460,0xc543da102c4a,0xea62c83301c5,0xa63b5e26202b,0x41320ed7a4a0,0xa6135e03ad01,0x16c3b8c5229a3,0xc53b4415a00c,0x16c395c36a886,0xc56896103ce8,0xa5bdc42c066,0x836380a4c167,0x64638095c0ea],[0x220d7b00e5a54311cc52049b00455,0x18830a0f0015ec5092d5b8c0c0855]),
(0xc8064f0660118d0c509600730c50f8,[0x22618675b900,0xe612d0c72420,0x4140cc753980,0xe20b1cb400c3,0xcc3a16248030,0x6611d8874020,0x10061db00a462,0x225b98778cc0,0xe64300912e01,0xa883143485a7,0xcc41c090ae02],[0x94429c6f4ad0c335c10411700287]),
(0xc8184f066011b101d21601c061c0de,[0x64414c70398a,0xa641d448386c,0x871b1cb400c5,0xe8618a483869,0x1863a16480069,0x18740d262ae04,0x883145491a7,0xc76216380489,0x833a1c0628c5],[0x8261a4ab501c43b5887c0fb00c25]),
(0xc980485e42130d1845103c029412e6,[0x224b0c45a200,0x186225026ac30,0xc32b5cf80149,0x1cf2a96702066,0x2242c8c3a40e,0x167039881844f,0xaa1be0d3980e,0x189800221ac8d,0x186209b008128,0x167039811a045,0x4142cc03a5cc,0xee2ad4f12061,0xc32a9307b40e],[0x35c778d6a4b105218208090cc02a9,0x4aa340644818f589a74387fc2131,0x288e4c0a64096f19d810344c4a023,0x24aa340241818f589a7438814a031,0x244d1bd8a280d00ace443855ca221]),
(0xc8064c6660103d285210c13c07fc00,[0x4122cae03c6c,0x641158874020,0x835892c72001,0x1041b0a180049,0x9830e61ada4,0xac2213013461,0x227140a1a1e4,0x14f039a7114c1],[0x18a93a9ee5910d80c41030a64205c,0x39643a5e62c1ac4040312897ca01c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_10 : OK 16 L17.flatten (d16_2_10.map (fun x => x.1)) := bat_ok (by decide) d16_2_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_11 : List (ℕ × List ℕ × List ℕ) := [
(0xc98048764213191845105c06341b89,[0x163131c748500,0x10238d40591cc,0x141298ee681f0,0x1412be0d3980e,0xeb4398378440,0x102254d114cc,0x1300b46c31005,0x10219c805a98e,0x75a0ae129e3,0x2000a4cd610a3,0x2a2be06381ae,0xcd041e548544,0x141298ef8380d,0x10490a61a9a2,0x1c053c4832ce5],[0x41ee6b16a4a0e6290620811b40515,0x5254340713c8382d8a718aa40525,0x2d4438dac740a67a44102106c0c51,0x296e7c1816a50731483100cb80d05,0x1cc41bd6e434101054c494a9c1851,0xea5b42f320642b1c980913c1c41,0x41ee6b16a4a0e6290620811b82025,0x41ee6b16a4a0e6290620811bc2035,0x30c02a12e50c4d205e75c0ab82125,0x25043360f72c62530e0094e3c2425,0x31502bce81acc96b8410105242505,0x2d4141930038a41898d79cf785841,0x244b729072900d605e3340fd08055,0x196e83cec6a54520c410207308845,0x1cc41bd6e434101054c494a988851,0x30c00a12e5148268de75c0b70a015,0x30c02a12e50c4d205e75c0aa0a025]),
(0xc980485e42130d1845104c06940ee6,[0x10712d4e03c2c,0x14b3b82278105,0x22031cb4a0f0,0x1306106d09802,0x1023840a611cb,0x225a12c71007,0xaf1b9a63a80b,0xa6035cf48d50,0xeb720600b1e2],[0x3563481d07b0870a0455190c802a9,0x18b07b50950d8b21c41038d0052c0,0x1e521c26831285086d72cf688251,0x1d49309f062d051b8810348a4a203]),
(0xc98048764213191845105c02341789,[0x221ae0971587,0x221ae093818e,0x1671a02013d8e,0x163131c748500,0x4838d40611cb,0x1cf3950a0980b,0x2004b46c28486,0x167439830044f,0x1624eb69470,0x4119904352a,0xe2bceb52026,0x5335cf48550,0xe42967115e6,0x1ee280eb3202a,0x2006a546090ac],[0x35c778d6a4b105218101050cc00ae,0x3563481d07b0870a0aa3090c8028e,0x10ed5c04900c2f3150c728d040a8a,0x256360a0f720850182a3b4e3c0ac2,0x25043356a640627b8e0094e5020a6,0x48a2bd0e381b0188cb4b08c82126,0x18642b60f7216a3a4400b01c424a2,0x35cf3404302c24629283945142506,0x18270d6883c256a8873251102522,0x346732d00205ee1154c4c0b208246,0x346732d00205ee1154c4c0b1c8a42,0x144f70d06601240b54b3c080ca026,0x2184785cb51da6114101a4f40a206]),
(0xc8c04c6660017109d210c60061cc1e,[0x6432d0c024ee,0x833a16c024c5,0xad129307a020,0xab700221a5e4,0x168330836a4e0],[]),
(0xc8c04c1e60011d0a509036030c50f8,[0x2232d0c724e0,0x226200938e06,0x223a16c024c3,0xd00208d13141,0x1020b06930207,0x6b700417a4e5],[0x1067334222ade08390a624a7c0c29,0x116f828e21b8ad619210208741c60]),
(0xc8184d866001c121d81300c0660cde,[0xa61ad0c0248e,0x1062b0f018124,0x1682300d2a466,0xed129307a020,0x7129307a02e],[0x116f828e21b901015ac3248741c05,0x312831deb6c1c100c452288581d00,0x28c5240e85a58100c4d7b8c701d01]),
(0xc8184d866001f121d81304c0600cde,[0xc521d880406e,0x64321c7628a0,0xc428c0b3b988,0x8331d6e43ca0],[]),
(0xc8064c6660007d285210c13c07fc00,[0x412156e03c68,0x641158874020,0x4122cae63c60,0x10460c1011521,0xa27040a221e3,0x8328a0873001],[0x28c5240e85a5af70403130c701c03,0x2170694ea3388f48c41030c70244c,0x41ee4b58b3a8c520c4102058c250c,0x2ced33990791255040312058c4c03]),
(0xc8064f0661118d0c509600330c50f8,[0x413a1c0628c3,0x1863a16280029,0xc712d0c0242e,0xec40cc24ac30,0x223ac6073d86,0x663a20908182,0x10c80cc768920,0x1874986858a00,0xe6621624b830,0x10361db00a922,0xe6430090ae02,0x105640234a8ed,0x18848cc768a00],[]),
(0xc8184f066411b101d21600c061c0de,[0xac41da918204,0x10c494c700e0d,0x8341d40338ac,0x833b1cb280c8,0x833a1c02a8cc,0xc7430291ae04,0x10561da920203,0x10583140391a9,0xcc3a16348490,0xc53a06480189,0xc7621634b890,0xcc3a16348090],[0x2d507b9216350730c452009bc0d60]),
(0xc980485e42130c1a45107c06940ee0,[0x1671206e63c20,0x221ae093b00e,0xee1ac027a025,0x225a12c3900e,0x416016723910,0x1432be0d700c7,0x2b388a3425cc,0x1cb19c012a04f,0x130181a6090a2,0x906254d11801,0x1c75a0af12801],[0x296e7c1816a50731483100cd00507,0x196e83cec6a54520c410207588047,0xd4f2c0eb7250d61841010a50a007]),
(0xc980487642131818c5105c06341b89,[0x6b38820625c8,0x435a12c71007,0x6a122043818e,0x14b3a0af601c2,0x1671a02e63c02,0x6b11d204058e,0xc50b5cf82809,0x2044b0cd12803,0x12a8344c28086,0xc225026ac70,0x149810a663402,0x1c00bc6b320e5,0x6512e0970587,0x20b38ca1125cc],[0x10ed5c04900c2f3150c538d0402aa,0x41ee6b16152507314831011c00505,0x15027b58a0900e3993058d1bc1a40,0x2d4521d30038281898d798f781a50,0xc51102a3a1ee4c163634e501ac0,0x1ccd7092a5920f2a18008d1bc2222,0x8251814e4b5903996443ca9c222a,0x1ccd7092a5920f2a18008d1b82232,0x94f6c0e00a50c32c642b85e0228a,0x26047156a620620182f3b4e5022a2,0x197063c602a48d128e80b85e04ac0,0x18b07b50950d8b21c41038d0452c0,0x1cc08156e434831054c4bca9c5a40,0x41ee6b16a4a0e6290620811c48252,0x41e521d2b03028189cd518f688a50,0x15027b58a0900e3993058d1b89a40,0xc47415cb531a483d21018f68a212,0xc47415907b9a45a921018f78a222]),
(0xcb00419e00c5c126498330f9e03300,[0x1862ae0248028,0x20209d86200a3,0xcb2b1c808122,0xeb2812e13cc1,0xc55b1c911d01,0x646c1ea09c02,0x2281da430065,0x412c16c1b4c7,0x413416c3b4a0],[0x356e83d483a4c31148103078c8170]),
(0xc860461e00c70186618c3301863fc0,[0x2020a588180e4,0x10b3b1c6080a2,0x1a862e0228026,0x644c1ea0b402,0xe862c06138a1,0x100a48342847,0x10762e0228026,0x12d190417820a,0x226c16c1a004,0x2282588200e3,0x16801ca6131c1,0xe82ae0c3082e,0xc572d4f3b408],[0x29283416f38c4c68405238c649a10]),
(0xc8060ce644023d705a10c03007fc00,[0x412914863803,0x8312cac72420,0x41611eb2b803,0x103215c149c50,0x834b1050060b],[]),
(0xc8a00c664003b141d071c60201cc1e,[0x64331c781560,0xeb214cc03c6e,0x167311ec71403],[0x2d42285c8010674b5867c0d8c2055,0x2d4941c65201c1135867c0d8c2415]),
(0x27619c020f100ec1ce00c0c8060cde,[0xc5635e43806a,0x1090296133845,0x14d31d09038ac,0x1c9120ea5b420,0xa62310d7a860],[]),
(0xc980485e42121d1245103c06160fc0,[0x412306942e00,0x414b0640220b,0x10b11c6e63c20,0x221ae094300e,0x411a2047300b,0x209610a0119a1,0xa0698ef83949,0x140698e5839e4,0x604916282026],[0x1cc41bd6e43410104aa624a9c028d,0x3567289241a9d0419e1030768a007])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_11 : OK 16 L17.flatten (d16_2_11.map (fun x => x.1)) := bat_ok (by decide) d16_2_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_12 : List (ℕ × List ℕ × List ℕ) := [
(0xc980485e42101d1a45103c06960ec0,[0x412306902e08,0x6d329242820f,0x4162e0940c07,0x75a0af635c2,0x372cc5125e1,0x4162e0938068,0xe35b8af0a802,0xa6950f338f0,0x2030254609482,0x6d8180a4bc85,0x209010a610dac,0x12a190b00b4c2,0xd514863a60f,0x900254610dac,0xe80398b5044f,0x2012c8c3a50e],[0xea5b505604647984e4c113c0515,0x31502bd6d71cc940c4101053c200f,0x30d06bd2e50c45204083aca88220d,0x41ee6b16a4a0e6290620811c82215,0x250628dcf834e45b041028188412c,0x192223c683b98a6ae01014544a007,0x41e833541015624b8ec190828a015,0x102a7090500ced619697c07c8a205]),
(0x2467901a0f1602a1c604c3c998001e,[0x416a8ee2a406,0xc5035e40b062,0x1a85058610cae,0x480a969281c6,0x1a850986700a1,0x4e4840753568,0x224b8aa5b507,0xc56b04a1a004,0x647b0e033605,0x224b80753568,0x20b79d0923803],[0x38454ad8a334e8784032408a44491]),
(0xc980485e42121c1245107c06160fc0,[0x2248d845a200,0x2220d8942e00,0x16811c6e03c2c,0x10b389e008dcc,0x742d4f095c2,0xa0335cf49d50,0x4858403611c7,0x209010ad130c3,0x2040254d130c3,0x1aa014907b0c7,0x32250282c26,0x183111c849830,0x1cc381682844a,0x414b0640220b],[0x2d4521d3003828188cc6bcf780a89,0x2d4521dc312428800cc6bcf780d11,0x186838a0f72c85531a10241b81cc0]),
(0xc980485e42001d1a45903c06960ec0,[0xc110e84b430,0x220307059127,0x410307042487,0x203490a612801,0x2242c8c3a40e,0xee5a0af12801,0x1ae3bc0551968,0x6d3293079480,0xaa03e0673467,0x702254609402,0x6d314897820a,0x101a546090a2,0x1a0514867a607,0x83b44c5116f,0x98344c32c85,0x10702d4f135c1],[0x186838a0f72c85531210341b81a50,0x10e9441aa58dcf3144103103c1a88,0x10e9440662b5cf52c4103103c1d10,0x41e628dab628e4424410381885128,0x1c8228d8b6a60f428c103818854a0,0x1cc51360b5212463c6103917c9850,0x10a9389cf830c352d010341b89a10,0x1cc51350c7c1245a86103917c9a40]),
(0xc8184f866001c101d81300c0660cde,[0xa861a0720123,0xa61ad0c0248e,0x168230c50246d,0x64034cc7ad0a],[]),
(0xc8440e0e4013c506c19c0301853285,[0xe82b02b024d0,0x16730588024ae,0xcb2b1c8788e0,0x166621e23b805,0x10b3b1c6008a9],[]),
(0xc98048764253191845106c06141781,[0x6b3882c72500,0x906240269861,0x6b4082c024ee,0x1033882c71160,0x130230c0189a1,0x14503e0d704c7,0x20624eb69470,0x1b0490a60a80c,0x1b0225460940c,0x312c8c3a50e,0x10772d4f10403,0x167700622b10f],[0x41ee6b16a4a0e6290430051b8028d,0x41ee6b10522ce6524430051b80515,0x2885689c961a0f3ac600a0bbc1c81,0x52c2397079d0d128c500d1948055,0x52c238e252d0d83cc500d1948245,0xd6e83cec6a925418410107488845]),
(0xc8464e064013c106419c030185b2c6,[0x225a1ee600c9,0x2232d4f401cc,0x18e5984128107,0x41599287818e,0x415a1ee610c9,0x16833987124a1],[]),
(0xcb00407e04d631304c00f63a664300,[0x22230d00346b,0x6462e0248028,0x500b0c468065,0xc569c417820a,0x1b0114c762820,0x835a0414998e,0x416c00628cec,0x163611090b802,0x41830e5181a4],[]),
(0xc98048764253191845106c06141741,[0x6c58448490e0,0x683882c71160,0x2262c8938068,0x6c488240220b,0x81831401a1a9],[]),
(0x520d930024141b3012188500a2d631,[0x1cf0ad8900883,0x1cb0292338446,0x16c4bdc320820,0x1ee60c8902c22],[]),
(0x520d930024141b3012188510a35631,[0x20e204cd028eb,0x16d3a881041c6,0x20e3982402daa,0xc13914b7020d,0x1ab0ba04518e0,0x1ab241c1328e0,0x8a72da60c0e3,0x2672da74c144],[0x2d2e61cc0829a4794620a0bf82449]),
(0x5207930024140f3012188540e1de38,[0x1ee12d8919020,0x16d53a0731060,0x1c51a9823802d,0x352cb00bce2,0x20e32da700c8a,0x8a72da70c0c3],[0x2d2e61cc3829a579041020c30244c,0x204d3b96a315e919181040b682644]),
(0x520d930024141b3012189500c2da71,[0x1cf0b16300924,0xcb711470c009,0x16c0a46f70804,0x27811a60390b],[]),
(0xc8180f866001f121d81300c0600cde,[0x833398b3bca0,0x64321c7028ac,0x10b195a73248c,0x64619eb43805],[]),
(0xc8060ce660007d285210c03c07fc00,[0x831158874020,0x22221c562860,0x851a1c248030,0x16063c813384d,0x1854a1648046d,0x8540c2283809,0x1032913013001],[0x41e63b1c34b5685148100859c0d0c]),
(0xc8c00ce660017109d210c60061cc1e,[0x881b0b038126,0x8332d0c724e0,0x833a16c024c5,0x834b0a801e0b,0xc061daf42964,0xc13ad4f1b5cc,0x643ad0c724c0,0xac40da922e07,0x102a54143444],[0x1d6a289836bd093040e810b4c050d,0x4cb52407138a41b5887c0f0c0d05,0x31466a6033bd68704052085380d0c,0x206981dc61118d7840552cd94240d,0x1cae8356a224cc784031204b4250c,0x18ac6aa0f71c434040b2248884c41]),
(0xc80648e648103d605411c031f7c0c0,[0x8312ccc0242e,0x12c214d05b460,0x64131cb31420,0xc54c08368188,0x8b1b1c248025,0x1841ae09100a1,0x8362e09100a1,0x209614c30208d,0x225b9837a880],[0x3ced3114c5952e4040314058c822c]),
(0xc818419e10d0f1c0700433c998001e,[0x4182186680a9,0xa662e0220023,0x22820e9301a5,0x2020b127301a5,0x506040d320e5,0x8341ca0a4a2,0xc5580640a9c2,0x2283127301a5],[]),
(0xc98048760253191845106c16141741,[0xeb1a00113d8e,0x683882c71160,0x221a2043a98b,0x1070ad4f1b80c,0x6c58828010e9,0xa2be0d704c7,0xc0535c5825e4,0x6c0a2043880b,0x358828490ec,0x75a0ae1a9e1,0x180185244360b,0x6b431c2024e1,0x1b0010a662541,0xeb1a0ae63c41],[0x4aa340644818f588e87347fc00ae,0x1ccd180a20ac907214c7a48440c52,0x825181a732990725647a0a9c0d12,0x41ee3350a388241818b4944d8208e,0x1d4f6385002c2d1988542463c20a6,0x352e7c16303102398a40a86f08846,0x2570608a071c8d3214178d0fc8852]),
(0xc818419e1010f1c0680333cf81801e,[0x1862ace410061,0x1d01010932825,0xc5131cb80c20,0x1cc3140b20823,0xa662ce408062,0x418310032da5,0x4174166430a9,0xe12d2833c25,0xa61b1cb38880,0x1403be0d1a124,0xc29c501b4c4],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_12 : OK 16 L17.flatten (d16_2_12.map (fun x => x.1)) := bat_ok (by decide) d16_2_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_13 : List (ℕ × List ℕ × List ℕ) := [
(0xc8184d865010f101c81b00c9818cde,[0xc561d1020123,0xc522cec72460,0xcc2ace440069,0xa64b0074120b,0x18629d1018124,0x64380a67b98a,0x1288304132da5,0xcc494074120b,0x189320f05b4a0],[0x418a5a5ed41cc101483138fa81d80,0x31504bd6d71cc100c452205c424b0]),
(0x27619c021c100ec1ce00c0c8060cde,[0x1a65140c490e8,0xa62310d7a860,0xa6235ec41c60,0xcd2b12a180e4,0xa6635e352087,0x1862b5e450067,0x12a405a511cce,0x18023da581cc3,0xea02585134c1,0xc56a0e920143,0x1c802d4920443],[0x212672df069d8101483128b3805b0]),
(0x5207930024141f3212188500e1ce38,[0x1ee12d8919020,0xc753a0b69060,0x625840f7152a,0x1d05196769060,0x1471c1c603565],[0x11f048cc23950a735610305542524]),
(0x520d93002454173012189500c35a31,[0x168219e180127,0x2d3a0042b0d0,0x2482d06024ef,0xc481c0d5b901,0xc75c1ca0b404,0xf03342851480],[0x254e032061bc8559c22434b700529,0x31e038cc2505ae5a5042c0f68c409]),
(0x5207930025141f321218850061ce38,[0x6432d1003ce9,0x2076a14530c04,0xc76914e42c10,0xab50c1013ce1,0x1c352c06124e1,0xe68114b6b868,0xc782da453903,0x1a0390a873206],[0x394b63e021a5a730408214f680625,0x2d2a410af80dc70082d3311c40645,0x3a0f62d42435263948100d0348524,0x1c6663c02505ae5a608214f688605,0x190762c828152e7b54100d034c424]),
(0xc8384f066011b101d01500c261cc1e,[0x643398b514e0,0xec22d0602465,0x833b1cb018a8,0x83331cb414e0,0xeb218ac72460,0x163714c70b08f,0x164194c70398f],[]),
(0x521993002414333012182511a57485,[0x1cf22d8148062,0x1cb50cc00a4e4,0x14129c838380d,0x1c50a9843806d,0x152ca483c67],[0x31f072961419a749062014d3c240b]),
(0x52199300241433301218211125f086,[0x1cf22d8908c40,0x1ab33a013a840,0x1cf22d821a420],[0x31f0729671a5a032024114d30240b,0x3d905396339828481a2214d302423]),
(0x521993002414333012182111a5f484,[0x1cf22d8148062,0x1cb1a920098e4,0x1ee1b16448820,0x18b2242e0086f,0xa095c369c90,0x295b9e333082],[0xce01182f440a95356e610b34240b]),
(0x258790187c143287d8130001863fc0,[0xa64312f6c0e0,0x641392b54020,0x163490418380f,0xcf494085b0f0,0x8b1a5c28002f,0x74a0a60b5e2,0xa64bda8830eb,0x8370a0b52401,0x107035ec514c2,0xe86940613d81,0x41500646adc8,0x221a964401c7],[0x30cb1bda872829288f0010e240155,0x29d07b1ab41cc100c45224cb401c3]),
(0x52199300241433301218350185f0c6,[0x41639e402d2d,0x490ad8433dc0,0x1ab341c13804a],[]),
(0x521993002454373012182501857485,[0x2f1a4ac0208b,0x837b16903825,0x891b16f0082e,0x1247ad8303822,0x1247b16313820,0x16c4bdc218081,0x18b4910f70443],[0x11016be0e4acc501c6a130a5c0545,0x254e181a6620507948159c844060d,0xd4660a0b0a00d7948e3a50fc8609,0xac1106a8196d79d0e484830c409,0xac1106a8196d79d0e4847d0c501]),
(0x521993002454373092182501857085,[0x16508e072014f,0x1c15a92430067,0x10b819e23a401,0x881bd2b2882c,0x2e5a92438866,0x207518ad0a00b,0x1241bdcc0880b],[0x394b63e062a5a7120640050000521,0x394b63e062a5a712064004ffc0523,0x1c801998f2c1014b56e508b140525,0x24e83086a5b1e50c08d038fcc0545,0x248341c2e581ac1160f3290f40561,0x394b394267a5ac0206414100005a1,0x240b6086f838a131107534f68060d,0x40261314849c80595ee1b4f680645,0x1c202998f141034b56e510b744521,0x41ee6b16a4a0e6290620811cc8521,0x2ca1118044b60743d4c1b8fcc8609,0x14e27b0037110a5b4c9805000c401,0x3d8029c437110a5b4c90c1000c403,0x2d823a0d04bca41b5c00a90f4c409,0x8693154b3b9a1021f0610b74c421,0x14e27b0037110a5b4c9804ffcc481,0x24c5634238088f71d485811ccc501,0x142930d4b3b9a4021f0608b14c601]),
(0x521993002454363092183501857084,[0x12b08864339e0,0x10b0c12f30047,0x897886b63820,0xb1b8293988a,0x1817a4a020d02,0x12478c4b63820],[0x254e101b02bc664302459c8140523,0x186a2852b3b9a4021f0130b14c403]),
(0x520b9300241417301218250185708d,[0x1cb50cc1224e0,0x1ee48c4402d81,0x168019e980827,0x18b23dc918440,0x18b4b9e400c41],[]),
(0x5419a60048083e61e00b01c19e0cc0,[0x1c15888342807,0x16f180a614081],[]),
(0x5219930024142b3012182511a67485,[0x16d51c6e80026,0x1c51840a61c8d,0x16c7906113809,0x1ee5906113009,0x8c78c490b805],[0x31f072967325a11208500cd44240b,0x41cf5b14849c62098a4034e602443]),
(0x5219930020d4333002780533867c00,[0x221940a79c8c,0x416951003cec],[]),
(0x5207930025140f22031805c161fc00,[0xf01a90d218a0,0x14f2860312c80,0x67541a50208b],[]),
(0x5207930025101f30031805c161fc00,[0xa408c0a61c4f,0x221a984038ab],[]),
(0x5207930025141f320318058161ec20,[0xf01a90603565,0x1c352c2232407],[]),
(0x5207930025141f220318058161fc00,[0x2220d8f524a0,0x14f08c0b2c044],[]),
(0x930181091508692cf0224547510025,[0x4181944024ae,0x3001065718ea,0xc05c18d2b862],[0x41ee6b16a48d0731480088ed08039,0x3dc4588c181d282a9801b4f9ca029]),
(0x520b930024141b3003381581c37801,[0x1c520dac1002a,0x832882c539e0,0x6c2082f724a0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_13 : OK 16 L17.flatten (d16_2_13.map (fun x => x.1)) := bat_ok (by decide) d16_2_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_14 : List (ℕ × List ℕ × List ℕ) := [
(0x520f932024140f300318058161ed20,[0x4172d8953c60,0x1c5510226b007,0xc752da3821c0],[]),
(0x5219930024542f3012183501867086,[0x2282d067a4e0,0xc209d205b910,0x1680c12f30047],[0x30ea4412f01062584ae698f2c044b,0x216e180b06bce1490cc508a9c0523,0x9cf204c849d608154c68cf78c403]),
(0x5219930024542f2092182501867484,[0x2e22c0219d2a,0x10b804c27a4e0,0x8978c4b63820],[0x29cb31c48685e5030891c0f54044b,0x186a6852b3b885021f0130aacc403]),
(0x5219930004542f3092182501a67084,[0x16609d228380a,0x2e5a54410066,0x895886f0302e],[]),
(0x520b930024142b301238350186708c,[0x1c80998968047,0x622240e6056f,0xa90b04f71103,0x2013a0026bcc5,0x1c5034830a987],[0x41cf5b14849c62098a4034ec02063,0x380562029311a7129f058cf5c2123,0x5ae5a547230d079403408bb82903]),
(0x521b930824142b3012182501a67085,[0x22724e62016c,0xae504643b00d,0x1ab3a80130dd0],[0x14225be001b48651d0e4b0a942521]),
(0x521b930824142b3012382501867085,[0x22724e62200c,0xae534833b020,0x891b16f70801,0xae0b48343147,0x2b5380332487,0x12b4833a988,0x161710c71a849,0xf0018ad1290b],[0xccc4100f2c0e14b56e508b1c2125,0x8c0594244b607429ee1b0fc02249,0x14cc4040f140e34b56e510b782921,0x3987184b07a40a309682351103121,0x9cf204c849d608154c1b4f783205,0xc2b315e054049731a821caa03805,0x186a6852b3b885021f0608aac3821]),
(0x521b830824142b3012383501867084,[0x2b724e620043,0x10e099893804d,0x12460c4e7ac20],[0x8e643483701ea5b0292c0e4c204b,0x80d4a9d02bc264306459c7fc2123]),
(0xc9000b864010f121c87b00c9800cde,[0xc521d900246e,0x83341c7628a0,0x1d03a8c410061],[]),
(0xc980087e42111d1a45103c06940ec0,[0x222306942e00,0xeb1398803c23,0x4b3840c1a50e,0xeb0b9881bc45,0x68138805a827,0x183089303808b,0x221a4eb231d0,0x140335cf820a4,0x107039817ac4a,0x183589a8090e9,0x30ae0971447,0x209010a610dac],[0x5681b80913c8a81dac31455c0525,0x28ed239107ad862892100c4bc200f,0x1025408c301dcf52d2d640e102425,0xd6e83d4831d25634410107688047,0x30b07a40b104e830c8e6a8f2c8245]),
(0x5219930020d4333010780533867c00,[0x222140a79c6c],[]),
(0xc8604e1e00c70106618c3301863fc0,[0x4c441614b4e0,0x10762d2228026,0x1a862e0228026,0x1683b1c6080a2,0x2020a4e820183,0xe8031c64acb0,0x22831076ad20,0x1a98054460062,0xeb020c50b1c2,0xc572d4f3b408],[0x21e96b20b71cc100c452286481c03]),
(0x882649664c103d605410c031f78300,[0x4122ccc71460,0x1661308302425,0xb0434063b149,0x8362e0013921,0x83606005b8c2,0x10069dea838a9,0x183310a182c49,0x6412ccc72420,0xe8500ad825ee,0xa7b9a70c102],[]),
(0xc980087e42111c1a45107c06940ec0,[0x1cc42d4f114e1,0xeb1398803c23,0x412306902e08,0x6c089303808b,0x209190a613401,0x413a060611cb,0x5518ee80ded,0x4b3840c72503,0x18e42d4f080e2,0x312e0971427,0x225a060611c7],[0x196e83d2419d45634410207688843,0x8b07a4ea6040830c8d72cf2c8a41]),
(0x5219930020d4723810790431863cc0,[0x14f209600c06c,0x2263da824003,0x418214d7b0e0,0xa0b0ed23843,0x647b0a90b802,0x10a134f061820,0xab7006933c87,0x645b9e9030aa,0x110380222bda6,0x148684d063ce2],[0x29cd3899023d091aca10184c40247,0x15f0680e31118e0a50b51880c0645,0x25ae580ef140a30998822855c2245,0x2c6e4b0e56904a4040f3402183a01,0x1d4c1012f240251b50b3388c88605]),
(0xc8600e1e00c7c186618c3001863fc0,[0x1883ae0230025,0x1683b1c6080a2,0x12c3a05028026,0xc54398b4bce0,0x107604c582562,0x50005071a584,0xec5a0222c006,0x1693b1c643ca1,0xe832d20285cc],[0x31504bd6d304031148e3a058821c1,0x352e7c1873148b40c4102878c81d0]),
(0xc8464e064013c1064198330187b3c0,[0x2273d0620163,0x18b4192238025,0x225b92030d0f,0xcb1398879c20,0x16c32007124a1,0x225992c7810e],[]),
(0x5219930004d4733810780433863c00,[0x640958f52440,0x10a69e023002e,0x2204085429e7,0x225020d1a0e4],[]),
(0xca20407e00d631304c00f63a664300,[0x22230d05b460,0x838090c0ac06,0x1662010e13c61,0x835b0c24c028,0x18458c0814121,0x831416c32020,0x41640ad19c04,0x186140640202d],[0x194f2c0eb425a26040e190af0202d,0x310e7b4c7541691948100915080ac]),
(0xc90248764213191845105c06149b41,[0x1246402d19802,0x623a20c5900e,0x1683b98378440,0x411ac8c72500,0x219d305958e,0x1831212458607,0xe21a2045a98e,0x411a1247018b,0x10b19c2073d82,0xc02b5cf80549,0x240d47641c4,0x6535cf804a4,0x1831250b804e4,0x6c2250182c02,0x23946b525d0,0x41191684b1c6,0x18e5a12339022,0x221a50b23986,0x18312c8938608],[0x1e521c2683128509ae58cf68028e,0x1e521d8a10528341ae58cf680516,0x41ee6b16a4a0e6290620051c40a8a,0xd06bc416246572907590acc0ac2,0xd06bd2e508650b107590acc0c52,0x41ee6b10522ce6524620051c40d12,0x3204714624a161399e0534fe02025,0x31502bd6d71cc940c41010520208e,0x30d06bd2e50c452050702ca74228a,0x31502bce81acc96b8410105202506,0x30d06bc640a4457290702ca742512,0x4c41bd6e401b029d4c488a988056,0x4c41bc053adb07214c488a988246,0xd6e83cec6a925418410107308846,0x44b729072808d825e3330fd08852,0x44b728104a08d395e3330fd08a42]),
(0x520f932026140f241298058061ec20,[0xae1a98268027,0xed2c06a41804,0xed8214500c86,0x1482b4f01988c,0x14069cce22c70],[0x14cc3840f141034914d5b8b740255,0x14cc4040f140e34914d5b8b781215,0x10a63b5cf6414240d2102c4b81254])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_14 : OK 16 L17.flatten (d16_2_14.map (fun x => x.1)) := bat_ok (by decide) d16_2_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_15 : List (ℕ × List ℕ × List ℕ) := [
(0x5219930024942b301218250182f04d,[0x10b3082983c07,0x17352c52066,0x16d53a0619c20,0x227a170618a9,0x811b9ec5812a,0x14b03a06204e3,0x100289b0618ef,0x57b2081b444,0x1490b84b610c3,0xe0698a850a0e,0x18903dc340482],[0x19f038082195ca60569434df44521,0x1e0f508a13206e6ad804910904605,0x3cd00b90b5240361c45234df48521,0x40ef58d2c700466a8282910908605,0x2d8a22465402073382d789100c405,0x394b63e063a1a049483105124c421,0x29cb2b44400de74b0c8805124c501,0x316a741e13b528310a0189100c601]),
(0x5219930024942b3012182511a67405,[0x20515701bce4,0xa00b5ec52070,0xae6a98339001,0x1ab3a80e08cd0,0x830bdcb2a40c,0x1c508cea62da4],[]),
(0x5219930024942b301238250182f00d,[0xae1b48009d8a,0xb3988e12550,0x20625ae79868,0xe1698b072900,0x227a010498ac,0x160710c718949,0x12b5ec50d10,0x10b8082f324a7,0x18903dc310488],[0x30ea4412f01062584ad338f2c1215,0x34601212151d8e5bc85818df04215,0x1ca22212d781cc828c158cf64c015,0x8e54052060d4f839a4598e4cc211]),
(0x5219930024942b3012382511867405,[0x222bcf062004,0x1c50b4833a980,0xa00b5e81b20a,0xc7041ca43562,0x1602254e79862,0xa16a98e81067,0x147835602b8c1],[0x254e032061bc855844869cb70021d,0x350470049185872bd4b340e700259,0x216e180b06bce1490ca130a9c1215,0x3101700a9311a713d4b1c0f5c8219,0x4a97b608300e36116e508b20c015,0xc497b608300e56056e510b8cc019,0x14295be001b48661d0e508a94c091,0x8093a98f240255b50e30c8c8c211]),
(0x520f932026102f301298058061ec20,[0x14c285a313804,0xa960de168048,0x417b16023925,0x1a750e0572006,0x416292e22c65],[0x316a741e24352638c810150340217,0x358b83dca4a0e6280241891cc0255,0x3987184b07a40a334825a11101215]),
(0x520f922026102f301298058061fc00,[0x4128dec0248a,0x14c115c323420,0x227b16923805,0x1483b483300b0],[]),
(0x520f932026142f341298050061cc20,[0xab510013bc50,0x1c550c416b007,0xf0511a55a006,0x8e52c4132407,0x163538813a446],[]),
(0x930181410589192771030456d80609,[0x411c1e550167,0x243c10e1b540,0x200218e36ac4e,0xe31296f20410,0x205bdac3a0a3,0x100724ea63c8d,0xc6a56573cc8,0x1058da6390a2,0x4724ea3090d,0xc06a56570984,0xa0599e26a46c,0xa391e272468],[0x2dc42a4071c0cf0a9ac408b348215,0x41ee6b16a0a50710cc5200d108445,0x3dd04358b39925004831291cc9441,0x3dc8819203b581594831291cca441,0x12681dcf595446a0620b0f50b041,0x1303154d59dc8790620b0f50b401]),
(0xca60461e00d3c10641903c01863fc0,[0x10762e0230025,0xc54398b524e0,0x11308d4260b,0x16671409431e7,0x64035cf82542,0x418308d42407,0xe85b1c6080a2,0xab339874850f,0x1cc42c41324e5,0x1875a02234005],[0x31504bd6d304031148e3a05502501,0x3ced3114c804031152b43858c2505]),
(0xc898419e00d0f1c0700433c998001e,[0xa65b1c410061,0x2020a186680a9,0x8e58c0f2a8e6,0xa662e0220023,0x228312d29c06,0x8b70c072b1e6,0x835b9857a8c7,0x2282186680a9,0x645b80f2a8e6,0x12d4002279e0a],[]),
(0xca80419e00d6c026418730f9e03300,[0xc5130eb82420,0xc512e0c02027,0x1862ae0248028,0x20708864281a6,0x169320ee63ca0,0xa65b1c810121,0x226c0e30148c,0xcb2b0e148048,0x1656184149c08],[]),
(0xca00461e00d3c086419c3301863fc0,[0x1683b12230025,0x13008864401a7,0x10732e0c704a0,0x18881cc50ac02,0x107831c60aca2,0x1703b106100a1,0xe812e0c49820,0xa6431c082967,0x604b5c4129e1,0xec5a0222c006],[]),
(0x5213930024942b3012383501867006,[0x224a08f31580,0x1ec0952400c48,0x1e24152181180,0xa96110f00823,0x1ec224a202023,0x30414c7009af],[0x40ef58d2c700466a828215090005b]),
(0x520b930024942b301238350186700c,[0x1010098f31527,0x817b1634b8a2,0x30414c7009af,0x1a23a1c1330b0,0xa8009a77860c],[0x1dc8796040b04b4814d30cecc00d3]),
(0x8988485e41130d1845103c06140ee6,[0x1cc0a20258087,0x415b1c8490e0,0x6e5150f32ce0,0x41722045b007,0x1e32a9676a006,0x10702d4f63862,0x22622043b80b,0x6e7950732d40,0xcd2a93079003,0xc053465225f0,0x62b5ca811e9,0x12e8002232c85,0x578da63a54b,0x1a6014907a923,0x16038c4c2a50f,0xcd500a3225f0,0xeb0a0af60dc2],[0x56f2c04a7250d60083398a682251,0x30d06bd2e50c45204083acabc2289,0x5ae5150c200663896983c9b42431,0x1ccd7092a5920f2a06c0051c86021,0x14f3c04b7148c684c34a09586029,0x1de58202062c4d1994e22461460a1,0xa077a18558c8d0054e3246246421,0x18642b60f7216a3a44103019c64a0,0x1d8f4c10d72966288610102c4a043,0x194f6c0eb72125201831047f8a051,0x298f740020ac89195a641cee4a211,0x18f4c0ce50c45205075b4534a241]),
(0x5207930006142f341298054161dc20,[0x10a19db0018ae,0xf02b48a41803,0xae68c0a404ec],[]),
(0x521b930824942b3012382501867005,[0xae0b4833b140,0x1241b16f0880e,0x17352c3206a,0xae534833b001,0xe65002d5a1d0,0x12b48343147,0x410208c31527,0x2b7292338086,0xc7041ca13568,0x14072da61c0e4,0x1602254e79862],[0x31e038cc2505ae5a085824f68021d,0x8856010619dcd0a9f04acfcc0259,0x9cf204c849d608154d1b0f781215]),
(0x521b930824942b3010382501867045,[0x2e6a98339006,0x18b23dc328122,0xa63c00b4094d,0xa1034833b148,0xc03a1c1825a2,0x16814120299e7,0x4503cf062164,0x2b5388332407,0x16b9061a4ec,0x180185e97208d],[0x24836142d389c83416a03d1180658,0x3ca760d04024223416a6b8da88614,0x14483b589028640adf0338898c414]),
(0x521b830824942b3012383501867004,[0x1a240607018ac,0xae1854d61c04,0x2f124ac20d00,0x1241b16f0880e,0x16c48c44095ee,0x626100f0aca9,0x64725400bd6c],[0x316a741e13b528310a010d100005b,0x250a7b60438c410196e614b28081b]),
(0xca80419e00d5c126418330f9e03300,[0xa6130eb82420,0xcb2b0e248028,0xcc2ae0248028,0xc562e0240029,0xc54ac07609c8,0x12870166530af,0x12b320ee63ca0,0xe84b98b518af,0x226416500ccd],[0x2d493320f69d01038831151902074])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_15 : OK 16 L17.flatten (d16_2_15.map (fun x => x.1)) := bat_ok (by decide) d16_2_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_16 : List (ℕ × List ℕ × List ℕ) := [
(0xca00461e00d70186418c3301863fc0,[0x1683b12228026,0x170620c5080e2,0x1075b1c6100a1,0xe812e0c49420,0xe82ae0c708c0,0x101350c19424,0x2080883425a7,0x14f700642b526,0x3491ea135c1,0x20b61ca613901],[0x1d8d33d2e80405229631210ec82c4]),
(0x520d930026143a3412388500c2d809,[0x10a284f0619a0,0x1400ba0662da3,0x1ea180255c182,0x27518b07216d,0x2260c0953dc5,0x6913dcc58404],[0x342f2212601c4c838aa58cddc0a15,0x2d2a115d03bc0d620640988981a11,0x21a411cc3701ea5942c824e4c8215]),
(0x5207930026142e341298854061dc20,[0x65029e283027,0x1821840e2a54f,0x1a71a910718a0,0x183115ca0342f],[0x254e101b02bc6642cec0908140255,0x2c6e4b0e56904a7c0c10202181a14,0x254e101b02bc2642cec1907fc8215]),
(0x520f932026142f241298050061ec20,[0x1c51a98268027,0xa668e0a400ec,0x414b88b1a80c,0x60625a6121c1,0x1a750e0572006],[0x3164320e28152e78d410350340217,0x18aa10d2b3b9a1011887c0b740255,0x186a6852b3b885009887c0aac1215]),
(0xca80419e00d5c026418730f9e03300,[0xcb29d824802e,0xa6130eb82420,0xa64ac07409cc,0xa662e0248028,0x169320ee63ca0,0xc559d0e10121,0xa64ae0c3890e,0xc55b1c80c122,0xcc2ae0248028,0x606904179e0a,0xa662d480b922,0xa662c0813921,0x488306132da5,0xe84b9867956a,0x28046429da6,0x41380a61c164,0x16329d0e0bcc2,0x226416568cc0,0x16649407409cc],[0x29283416f635c31040521cc641d80,0x250d3bd4b611c3140a1018e6c2074,0x352e7c1875a0c520c4102879488b0]),
(0x8898419e10d0f1c0700333c998001e,[0xcc2ae0220023,0xc55b1c30c082,0x2020a186480ad,0xc55b1011c044,0x41440a66b009,0x835b8ef2a806,0x128835ca0bc02,0x2282185499a0,0x4133110034ab,0x1662b1c408062,0xc558c412218e,0xa662e0220023,0xc55b1c310081,0x41034d04b107,0xd49e027b02a,0x222c16c680c8,0x25331025b603,0x6472d4f29c06],[0x192f510e86960e6040312c52c0513,0x354c5bd09740e311481018b88a0b0]),
(0x9309814104c91d25f1030436781120,[0xe20a963201f0,0x2251cb01ac8f,0x412ac9001ccf,0x202204c53ac0a,0x643bdc80a542,0xea2002273e08,0xab3002263e0d,0x830290e09d22,0x20209165500c7,0xe91a841411ee,0x2251cd01ac8f,0x8b3402271cad],[]),
(0x88444e064093c106413c031185b286,[0x2062b988004ea,0x2b4144603d8e,0x23541ee690a0,0xc55b988784e0,0x1065b1c5004e2],[0x194f6c0eb70c484948103082ca091]),
(0x88444e064093c10640bc031181b28c,[0x25538103206f,0x1c533ce050d61],[0x390111167315aa60e0f024814a091]),
(0x884648c648106d6048918072f1e020,[0x221b8cf2ad40,0x225b1c530c80,0x41199cf02d4c,0x225b98578c80,0x1c00ad4f2a044,0x107041ea4b9a4,0xa45b1c104049],[0x18042a4707a161608ee6a8f402055,0x194f6c0eb71483104084b080ca015]),
(0x520f932026102f341298058061cc20,[0xae00c226b147,0xa960de268028,0x14022cc713a01,0xe68014b6b888,0x34b0cd13901,0x1a750e0572006],[0x31a1498a38088f701675211cc0255,0x2d83424e5710d078941034d101254]),
(0x500f932026102f34129805c061cc00,[0x70229062b4e0,0xae500223b06d,0xa191c232c27,0xc551e041a00d],[0x1e0f2a54c1a1ab71881008b30025c]),
(0x89304b0660115101c074418c019cf8,[0x1431390f81420,0x832ac08731e7,0xc362e072b920,0x35952c720ef,0x80415aa619eb],[]),
(0x884c48c64810556058111063d36009,[0x12e8048542ce0,0xe2906282967,0x1a14810763e06],[]),
(0x9311810106c81d21f08184367a2020,[0x41794eb04083,0x412ac662020f,0x52304b499ed],[]),
(0x88444e0640d3c106419c030181968c,[0xa9804e81ad80,0xd03948e62808,0x17041c2c724a0,0x1703a065605c9,0xa0740c81b0ea,0x1250b07059da8,0xe85b1c54c0c0,0x8150c4d725f0],[0x1d001a4cb231c568a0f0a8e448291,0xae83c266892b6114740c6c08891,0x11071a4a2019ae6416a784d9c8a11]),
(0x8870481e48105d62581031837c1c20,[0x1c71c1ea08102,0x627040b824a7,0x64714227816a,0x41825c362ce0,0x412b9801c08b,0x1651106e63c20,0x411c1693b00e,0x2e10c853a970,0x415b1c44c0a0,0x415b1c504089],[]),
(0x88444e0640d3c106419c0300a5168c,[0x1250c16c1a0e0,0xa75b1c80c0c0,0xd0700a8230ea,0xa03b8235be08,0x10b3992c70805],[0x18492400158cae531e7434da88055,0x2e83ce2430cb4914568c6b88851,0x296722583038cd2c101788df08a11]),
(0x88444e0640d3c10640bc030181b28c,[0x2e514107a066,0x105331c70c160,0xb41c493118e],[0x1d01124cb231c568e0f028e848291,0x50f5c089634a219c0a718b408815,0x6e7c0e46b0c9409655045f08891,0x208c184cb538ad3bc40824d808a11]),
(0x520f932026142e341298850061cc20,[0x416292e02c65,0x14868e06600e5,0x1405ba060b4e2,0x416254e7ac60],[0x186a2852b3b9a4009887c0b140255,0x2ce828dd06bc8249981028d001a14]),
(0x520f132026043e341298850061cc00,[0x411a92e02d85,0x1e3209092b001,0x1603349053cee,0x148694c700e0c,0x168819e0225a7],[]),
(0x8846486648107c685811c031f1f000,[0x1c32902238170,0x1622040c2986e,0xac1904148170,0x65711100a4eb,0xae7802b41047,0x2222c0c71865,0x161209c503c6c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_16 : OK 16 L17.flatten (d16_2_16.map (fun x => x.1)) := bat_ok (by decide) d16_2_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_17 : List (ℕ × List ℕ × List ℕ) := [
(0x884c48c64850796058118062b36009,[0x221ad4f619c5,0x435b8cf22805,0x286a930300ef,0x7441ea239a9,0x8071510124eb,0x14043e07135c6,0xe0820a46a5ca,0x85039833ac50,0x20798ed1a54b,0x812a46b38190,0x1c03a0a450a0f,0x1e0519c36ac48,0x18522e0910403,0xa45b1c304049,0xf520623b8cd,0x163114cc2040e],[0x38f04008148daf309656291300255,0x4181129ed41d6618125238dd80551,0x2d2c185cf8088a69cc5020d804055,0x114d5b8f07a503330410145744415,0x412e3118a5946f69c41020da04451,0x1482304ea5bd006b1c3824d604541,0x29611258824060338ad79ce848215,0x6e83ce4689453258b4046b88815,0x11071a4a20416a634ce784d888a05]),
(0x884648c649106d6048918032f1e020,[0x415b8cf22805,0x832b0f010121,0x562e0413921,0xe0441ea4b9a4,0xe12d4f2a024,0x1c350041815e7,0x6061a0d12921,0x855b1c14c040,0x85701613b050,0x6851ccd025f0,0x4715105a4e1,0xf329614384d,0x42ae091218e,0x22594cc20c0e],[0x1d6f1b8ca8250d111810147f40217,0x41820a9ed1ace5011c64a0e940255,0x154d5b8d07a1223b0610105784017,0x2d2c185cf8088a69c05320d9c4055,0x2961225a8040622b9ec31ce9c8215,0xae83d26689875a1432046048815,0x11071a5c20416a635e5304d788a05]),
(0x884c48c64850796048318062b36009,[0x6812d4f238cc,0xa4039833ac50,0x2869ccf48150,0x10c0244b69890,0x60118ac7856a,0x180594c348444,0x83a88e78a0d,0xa06103059d23,0x1ea019c26a061,0x2070254d22025,0x20b391a92b10e,0x1534663b1f0,0x103138cf22d40,0x3594cc70444,0xc4848568e06,0xc078da15b142,0xa45b1c24c060],[0x150f53841236005a583398718228a,0x4906bc45019cb38d09628a7c24c8,0xc941c4523d4b70dac804d6445c0,0x39681b0a90060f31c8d128954a08a]),
(0x89304b062051e10340d6098c0315a9,[0x4168dea4b910,0x18e32e09280e4,0x416a9304006f,0x6d0a9304080f,0x1c8790622814b,0x221b50f80149,0x8572d4f32007,0x1427806d2410e,0x242a0ec7ac0a],[]),
(0x89304b062051e10340b6098c0315a9,[0x18e32e09200e5,0x6a7882d0410e,0x1cc398a480169,0x10f129641940d,0x100795a12314b,0x205220d2b06f,0x4522d4f321c0,0xc59527204c8,0x8e2ad4f38806,0x1a30a9304080f,0xe662e092b804,0x6d5044f82500,0xc75b1c4040a9],[0x48f4c16c020e3308ae6a84ec222a,0x29b033d6e43064004e22a4de82506,0x1d0e59881029a960c507942f06106,0x4e3b58b099254106f8284ec6406,0x706bc243b1625212e3142f0a02a,0x2022195cb500c7634907a4de8a222]),
(0x8906486624103d304a10c93187fc00,[0x4122cac0206e,0x1c5081ea19c44,0x18e20c4181569,0x222a08c52c0f,0x830b1cb2a450,0x14f41c416b8a6],[]),
(0x891849863010f101c8130cc6018cde,[0x6432cec020ae,0x1c7200a67c06a,0x643a0cc7ac0a,0x170724650b0c2,0xc5231cb3a460,0x643b1e832c05,0xe01b1e833485,0x416a9307b808],[0x29b033d6e4312320027114de82415]),
(0x89064a2621118d0c4316083c0c50f8,[0x665b1c714121,0x415986c780ee,0x166139870242f,0x16c10cc742420,0x225b1c7400c3],[]),
(0x884640e648103d605210c131f9b000,[0x647156283020,0x2e008645156f,0x8362ca103849,0x2262ca403866,0xab090c21818e,0xa051a0d13101],[0x1482304ea5bd004b58e1c0d602095]),
(0x884c488e4810556058118063d36009,[0x1632398578440,0x2d82548018ec,0x165231c300449,0x1c90c16539008,0x207020a1525cd,0x86031e34ac4d],[]),
(0x930181111509612970024567308033,[0xc1611ae5c120,0x14b2c1e411c20,0x1719448152d],[]),
(0x884648e64c103d605210c031f9b000,[0x8312cac0242e,0xab08ccc72444,0x642b04182c09,0x2222cac71860,0x6022e07625c2,0x645b0e914001,0xe0741e81b544,0x112d4f638c4,0x3490ac38a0b,0x18f215611984d,0x6120a057298b],[0x30d06bd2e514821a0e102cc440217,0x3e08314610092e2296c69c8401815]),
(0x884648e64c103d604a10c033f1b000,[0x6412cac0242e,0x411acac7988e,0x851b0f008122,0xab60cc248024,0x64825c02acec,0xa3230e90b602,0x4122cac71860,0x64815c0608e9,0xe0ad4f22043,0x642c0414b987],[0x396229de41b4ca804084b0ad0005d,0x30d06bd2e510a21a0e102cc4c0217,0x674982a621ee12c902b511c0255]),
(0x884648e64c103d604210c033f9b000,[0x6460a005b8a1,0xab610c218029,0x183291a912e01,0x1854806468a06,0x83825c72ac0c,0x41590cc1940e,0x41019cf2ad4c,0xa7b9a8140e1,0x41280643398a,0x103a54d21503,0x1020ad4f619c3,0x561a0d0a922,0x8312cac0242e],[0x18a2438643a9f06b12102cf980d84,0x41ee6b16a4a0e628c410111d00da0,0x112e6190559df0684031290d41d20]),
(0x8868481e48106c62581071837c0c20,[0x222b9841c160,0xa462d460bc02,0x225b1c44c0a0,0x642adc23002f,0x7839aa0bd02,0xa022d4f638c2,0x2003a54d0b102,0x412ac0c72483],[0x11071a4a20416a7182c6bcd882095,0x11071a5c20416a2982c6bcd782485]),
(0x890648e624103d304a10c83187fc00,[0x1656092440061,0x1cc1902248170,0xae1813009c82,0x1c87a96238026,0x8c28c414ac10,0x8312cac0242e],[]),
(0x89184b863010f101c81308c6018cde,[0x6432cec020ae,0xc5231cb02467,0x1cc2ae09184c4,0x16a43c41239a3,0xc522cec72460,0x167230c542460,0x6461406438eb,0x64020cc52cef,0x642acec720cf,0x416a9304380f],[0x4e3b58b099492a0837c04ec2415,0x41ee4b58b3994520c410205cc2530]),
(0x881e498640d0f160581300c7878cc0,[0x8b1b1c6100a1,0x4f0a96468068,0x645b1c6080a2,0x6462d422bc26,0x2262da01bd24,0x4153c836ac08,0x227a96468068,0x835b1e233425,0x640ad4f63845,0x160230c50a462,0x1487b5c70c002,0x41681ea61109,0x8372d4f30805,0xe2785a81a54b,0x1041ad42285ee,0xc55b1c304089],[0x24cf4388581d61031a31289801807,0x354c5bd090ba0311487300b88620c,0x1d0f819496b1631388101510c6244,0x24ce3bc855a201031a31289906284,0x2d4f740e83258520403134ae8640c,0x24ce3bc855a201031a31289946484,0x1ccd438b07ad8a20c410250c46490]),
(0x89384b066411b101c07500cc01cc1e,[0xab220ec0246f,0x1641b1c6400e5,0x835b1c7280c8,0x833ac0e63cc5,0x83594cc780e8,0x4d4040a4c1e5,0x167218ac72460],[]),
(0x89064b0660118d0c4298007c0c50f8,[0x223398700d6a,0x4119dee62d40,0x2232d4e03cec,0x832be0a401cd,0x112c67431cf],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_17 : OK 16 L17.flatten (d16_2_17.map (fun x => x.1)) := bat_ok (by decide) d16_2_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_18 : List (ℕ × List ℕ × List ℕ) := [
(0x930181111509612d50424567308023,[0xc14adcd04184,0x1a43412113960],[]),
(0x89384b062411b101c07508cc01cc1e,[0x8359d0c700a6,0x1c87a96410061,0x83595c041dec,0x1c82bc8312961,0x8332d403bdcc,0x16c214c702468],[]),
(0x899849863010f101c07408c6180cde,[0x83599ee62805,0x8b60d0733c05,0x14b2390f30465,0xc52398b52460,0xc562e0923803,0x835b1e8280e6,0x8b1b1e728106,0x1477a1a220023],[]),
(0x89304b0660115101c078418c019cf8,[0xae3ad4403cc3,0x8532d4e03cec,0x1a3122090302f,0xc03b1444b4b0,0xc7600a44a970,0x104b4e60a982],[0x2886184e942cae634027c0dc82055,0x2c07325c42a9ac1882883cdd02445,0x348b1a9ee830e64a0a10083e02454]),
(0x89304b0660115103c078018c019cf8,[0x1c53a96403cc3,0xae2296778cc0,0xae3ad441bcc0,0x1a31040f82149,0x1803248b6a0f0,0xa432d4e63ce0],[0x392a41e0f5b483314410304bc2254]),
(0x89064b0661118d0c4298003c0c50f8,[0x223a96e03cc3,0x4132d4e03cec,0xc03ae0971182,0x836940a441e9,0x1c3500222bcf0,0xc762e0013921],[0x392a41e0f5b4c520c410304f40247,0x40071a58113dcd42d46290db40255,0x2c07325c42a98d441e3104dd01245]),
(0x8906486624103d304a18013187fc00,[0x830b98b0244a,0x222910c52c03,0x14b0b98430c4f],[]),
(0x890648e664103d304a18003187fc00,[0x6412cac72420,0x412296e2bc60,0x8362e0013921,0x65611b012921,0x2222d4e63c60],[0x2886184e942de2038ad640dac0255,0x1dee4a88c820a668c4102c58c821c]),
(0x538190600c170306061300c79180de,[0xe25b9e853120,0x41639e802d2d,0x415bdc883120],[]),
(0x538190300c17030306130056d48271,[0xe472d8853d20,0x16d541c110083,0x645060d5980e,0x18b23dc831c29],[]),
(0x526196000314c3600190c41631328d,[0x16c339e1480a2,0x16e515000a4e6,0x16d541c838041,0x15960778d46,0x20715a730d4c],[]),
(0x807896047c103366261300c0618cde,[0x228316e6bd49,0xe8500648196d,0x228392c5bdaa,0x549907791ac,0x60591077194f,0x20d480223a988,0x41741ec5240b,0x2006a9813b848,0x107280644a8cd,0x20131507b5c9,0x18096e63d4d,0x223c0ad5b12a,0x1896802233e05,0xa5c022435c7,0x16e500221be04,0x83400a65bcea,0xa63812d23103,0x20a5850773462,0x417020a6356f,0xaa42db0184e4,0x208098973dab,0x20741ec5a44a,0x4181dcb48d4d,0xb04b42242987,0x1495850713470,0x1ab0a5502a047,0xc5480e8791ac,0x2035a822435c7,0x83580e87994e,0xa04192d1b0e4,0x1202b5ec408c7,0x834014b2b8e6,0x416020d7a92e],[0x20ec240a65040312de96b91541205,0x20f0331442840b78c496b91541211,0x148b1a04750409731a683cd101215,0x41e51a047239a1025865a8e301245,0x41e839483139a9604065a8e301251,0x3e0961d0670c45229a102c5601834,0x3e07325cc40c4a6948102c560221c,0x41e732d2428c41029cc4350b84505,0x41eb21ca648c4a7040c4350b84511,0x18ab441e44a9c31040c3b50ac8541,0x41ee6b16a49cc520c4102120485c0,0x410d4b98b51cc31148103d20086c0,0x352e641e85948730c4102920091c0,0x31cf8248b2b4c3104074290d89241,0x38307b56c51487325031011d892c0,0x120d5a54f38c48614c10391aca814]),
(0x8c180d806f38c0c630740008018cde,[0xa6220e954060,0x6431d4b03ca9,0xc520c0752d28],[]),
(0x8f0003619b2633300061063a0040de,[0x10a0192312c81,0x20a31c22181a4,0x14659d0368480,0x64014c74ae0c,0x418358e3bc06],[0x3d48325d05b0ed28403110b3802a3,0x396d4308553e093044301c9b402a5]),
(0x526196000314c3600150c41631328d,[0x1ab3850e18150,0x2b5160033cee,0x1c00a986388ad,0xe5a926388a8,0x283adb05006e],[]),
(0x526196000314c3408150cc0611b2c6,[0x10d1289001c2e,0x20e404ea1016d,0x1480c1cd59c40],[]),
(0x526196000314c3600190c83611b2c6,[0x4182da80394f,0x22735680414c,0x20e52da811c20],[]),
(0x52619600031487600150cc0611b2c6,[0x1ee604a912cc0,0x4b0990a781c9,0xa14980b629ee,0xa2619ae7a809],[]),
(0x52619600031487600190c82611b2c6,[0x1cf0ad8611520,0xa132d8903dca,0xe26c1c022d48,0x8b0811049c4f],[]),
(0x8318301983fe000f8c05063a667000,[0x4122da554060,0x641154b6a420,0xc53b58e141e1,0x4183540290c7,0xa20b56438070,0x1039841629ae,0x145592011b449,0x1a1289c719a04,0x2268206228e3,0x1641a8a248028,0x87a4cc229c3,0x16d1160723823,0x830954b6a44f],[0x18ab4a14e634f078c41010e90501c,0x10a64312f3a9cd80c4102c9708550]),
(0x836030198cfe0039818400f8663300,[0x1aa0886428206,0x2231d4b040ad,0x4132da7040aa,0xc511d4b6a420,0x1ab31d414c045,0x606c1ee13081,0xa13090a38d6d],[0x8a64916e38dac429e10404bc0217,0x2cac43530539e7304031106088603]),
(0x82a09064471183363018003261cc1e,[0x64598a782540,0x14b21e062b860,0xae13d4b01c2c,0x148240e60386d],[]),
(0x52619600031487608150cc061132c6,[0x1d00a8e813560,0x25598ea481cf,0x1ab41c037160a,0x4b09a0073d49,0x47534280120e],[]),
(0x8c0603601bf07031bc1500f3e04000,[0x83118a70402a,0x222154b03c67,0xaa591e21802c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_18 : OK 16 L17.flatten (d16_2_18.map (fun x => x.1)) := bat_ok (by decide) d16_2_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_19 : List (ℕ × List ℕ × List ℕ) := [
(0x87806063c3330c18060333379e001e,[0x2273e06380a8,0x75a0224bd8a,0x1c20be06400a7,0x16c3812a09102,0xa68344e23c03,0xc5741e21802d,0x417150782de6,0x76202253969,0x122385ee5950c,0x107780224b1ca,0x41381ee5990c,0x227b8c53c008,0x96286443567,0x1603b14911101,0x18b480e818544,0xe01216c7a82e,0x4180dc561ccb,0x207104c560dcb,0x13896c7c10e,0x27120af5a5cc,0x20930c2b230ad,0x62804ae59ccc,0x18b40022540e9,0xc5741e100c4d,0x2281cce5bcac,0x12a580e81bd84,0xeb431c24c02a,0x1f00b8e82b446],[0x1d0950403139ab83c8533045c4055,0x41eb30c4a7040c3a1252350a04115,0x41ee6948c5a92838c410191dc4150,0x20eb28c49731a68288103ce784154,0x21ac59cc9829c100c4523c6084170,0x1d8d494887acce50c410411685150,0x2a0d61cc942dc31148103cb845340,0x18e88040c4bd6a714831351506150,0x3e0d6040e5148941cc312d09c61c0,0x212a6040d82dc520c4733cb887140,0x41ee6b1673148a48c410211f88413,0x41ee6ad4941cc520c410311fc8c03,0x41ee69cc520c410316a4a12008c05,0x212f58c4104185238e653439ca045,0x2d4f839894040520c47334c9ca403,0x24cc6ade31040522907740588a405]),
(0x8c180d805f38c0c630743008000cde,[0xc51a0e954080,0xe60146482d2c],[]),
(0x8f000361172633300061363a60401e,[0x5068405730e6,0xc581c41201a3,0xc53c04d20023,0xd0381a223823,0xaa02c8379d2d,0x41741ec69406,0x222c1ec3b80d,0x41695d07b0e0,0x16a181283bc86],[]),
(0x538190300c16230706130056d70609,[0x1435ba020b480,0x1cf42d81200e9,0x6a13a0b68480,0x160429e1740e4],[0x3c901a4c7429ae62c410145282605]),
(0x8318301944f830c18c05060a06701e,[0x14f2218e49860,0x418196a6a007,0xe03358f815c2,0x22835653a406,0x226992882807],[]),
(0x83c0301941f980c1830141828ddc20,[0x22835441a005,0x188339672014f,0x1ea3218e490e0,0x41835632a404,0x418116a6a005,0x100234cf125c1],[0x25843ac461b9a5441e1028c54028b,0x31a14a0c72160a1804b73c6f802a9,0x106f080e5419ac129305b8cbc2289]),
(0x522396000314c3600150dc06113685,[0xa11ad89039e7,0xa90b16f0186e,0x264b16e79ca4,0x110381a45086b],[]),
(0x522396000314c3600170dc06113684,[0x1c40b52c40047,0x2c78c442b520,0x457182903d8a,0x4b0190a7ba09,0x1c30150760569],[]),
(0x521996000c1433600473083187b3c0,[0x1cf190414818b,0x417298468068,0x208334022a827,0x410310d219c3,0x208334070a8a2],[]),
(0x5419ac0014083ec1cc1100c387fc00,[0x41215cb7a460,0x22238ab0246a],[]),
(0x5701a180130d0e19c98303cf80001e,[0x20629d6220023,0x12a0bdc83b040,0x41724c551d68,0x415ba06400a9,0x224a96e79507,0x1c1101092a966],[0x41ee6b16a4a0e520c410191d4c043]),
(0x5231930021146330109844132554a5,[0x455b9e90308a,0x1d053562080c7,0x14e22c0511c26,0x40599e98208a,0x1c452c060a445],[]),
(0x8c1803998ce1f301b01403cf80001e,[0xc53ad8408062,0xa611d4b00c30,0x14732c411b4a4,0xa638c412296c,0x22599a03c145,0x17011da92b826,0xe62ae0218024,0x120441ee0b582,0x20809a82a926,0xab5184121c03,0xc53904b1a80c,0x16629d4218024,0xc509d4b60c50,0x1c063e091b504,0x83599e02b147],[0x41ea399cb6a12520c410310740543,0x296c73e06424e101483134af48870,0x41eb41d4e625a628c4101110c8950,0x1dd03248c4156f50403134990a850]),
(0x81e03818f0fcc0619800c0c1863fc0,[0x30589c34b48a,0x4182da44806a,0x2282da351c89,0x1495802262206,0x22040644adaa,0x107500a60bd22,0x100ad2a1b044,0x18092a6a164,0xb062c64485ca,0x1211286b39608,0x83038507adac,0x12a584c512190,0x20b61483505c9],[0x41e75a4831040a731062b50e80415,0x18ab4a08a70c4c69e0103ce900d14,0x39ec52db0304052212311caf48d04,0x41ee6b16941cc520c410291d88f00,0x39ec52db04040521cc3124aecad00]),
(0x8c600e183cf7001981f0f301863300,[0x901a5a26002e,0xe84802261a0b,0x41825a339488,0x41825a440067,0x201489c33b488,0x644c1ee13581,0x1062464409c7,0x17062483405c7,0x836c1ee0b002,0xa04196a13ce1,0x107100a64a830,0xa0518e87896d,0x3000883425a7,0x10124e81b024,0xa6500e86856f,0x2280d072152d,0x27120692ae06,0x83825a26002e,0x1388a64b510,0x1402adaf3b8c8,0x2240130290e6,0x223820931105,0xe1120702a926],[0x18ac729e958c4101da82409880505,0x35e621d48740a31312102d0200d44,0x20f0628c520c4b7a5a10391581017,0x2a0d6056e79cc940c45200b841033,0x39ed414eb5120c304031248902550,0x41ee6b16a4a0e520c410191e02d40,0x41ee6b16a49cc520c4102121089c0,0x1a0d6216e794895040311cb7c9013,0x41e75a54d20c41021853390e89205,0x10ec7c0a930c4a72d010350d09214]),
(0x530990180c16230586934036778200,[0x2223a0a03563,0x22241ca03566,0x67601e97150d,0x1ee424033b08b,0xf49cc54418b,0x416c066010aa],[0x11093944c53cc080c2d72cf40210d]),
(0x5231930021146330109844326c5c38,[0x417356a040ec,0x22829eb3940d,0x16d141ca09807],[]),
(0x5231930021146330109840326cd832,[0x1cf2ad8220029,0x16e32920094e4,0x16d5184e004f0,0x1cf2904c58029],[]),
(0x5231930021146330109840326cdc30,[0x16c2bdc148044,0x1cb02926290e1,0xc071c896a16a,0x1cf0b16502444,0xaf0b16412403],[]),
(0x5231930021146330103840324cd832,[0x2b5088583dc0,0x172982215a6,0xb2892371dea,0xe153406121d0,0x14e02da7288c4],[]),
(0x52319300211463301098403325d4a4,[0x1d052da6008e1,0x16c239e510520,0x1cb510e50a402,0x476c1ca1acc8,0x14832dae104f0],[]),
(0x528990180c14330586134036f58200,[0x8b13a0a02023,0x103724ec23c0b,0x1648002a7b848,0x684bdc722d80],[0x38471b1aa5c0c9415e1010874250c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_19 : OK 16 L17.flatten (d16_2_19.map (fun x => x.1)) := bat_ok (by decide) d16_2_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_20 : List (ℕ × List ℕ × List ℕ) := [
(0x83c03039e1f980c3830181830ffc00,[0x430b56980105,0x434a9a15c100,0x414ada33410a,0x6d088a440209,0x435041041569,0x2268dc441609],[]),
(0x520796000d101f60051308c0678ec0,[0x16410dca0202f,0x1106994438c05,0x2083954030d6d,0x4434665320e,0x2086994500ce4],[]),
(0x5231930020546330103844224c5873,[0x1cf2ad8910c80,0x1ab388ce80143,0x143588d02b4ee,0x26400f0229a9,0x1ab3c1c33204a,0xed0184a0ba08],[0x31f0729671a40d40482298d302544]),
(0x52319300211427301098422305d0e6,[0x1ee0ad8401522,0x2b5120073cc2,0x1ab3a80e308b0],[]),
(0x5661ae000308ce61c18c003618331e,[0x2272d46380a8,0xe882c8d12401,0xce514090ad82,0x1683ba024802d,0xc57058a13d2b,0xe872c6d0c122,0xae518e14ac4c,0x16a0b8e82a446,0xa61296e7a420],[0x3d865b94782125204031348942340,0x314b741af4148310407324cec2530,0x24a66356a221cf38c41040cd02550,0x41ee6b16a3148940c4101d1d43510]),
(0x5231930021544730909844224c5838,[0x14b088c72ba00,0x303ad0013cca,0xea808cb6b820,0x1a13c00232868,0x1478184b6b820],[0x2186034222a92f710703ac80c0613,0xcca09528680ef22dd0130b1cc403]),
(0x538990380c16230586930036758220,[0x6e6a9800a0e2,0x22828ad58c04,0x1c618022491ac,0x41241ca33560,0x6b7292811c81,0x226994e29070,0x109039eb19c8c,0x1495b82240c87],[0x31f07296740c452040d324fe42105,0x9ee3b1442992b1a1b00050282145]),
(0x5231930021546330909842230550ad,[0xd00a90d008eb,0x2e3a9253016d,0x34058f39530,0x14613a0d59c04,0xe181868525ab,0xe23290d7020b],[0x653a506135707a981238ef40651]),
(0x8c600e1970e7c3018190c001863fc0,[0xe84ae0230025,0x22825a33ac88,0x1283ad86100a1,0xe852c2232405,0xe84944b3282c,0x1204305030ce5,0x414c168200e3,0x838358e13c01,0x1683a54228026],[0x19303b9ea69181020a312c9908944,0x296c73e084840521cc3134aec89c0]),
(0x5231930021546730909842230550a5,[0x87594ca481c1,0x1e70a60858065,0x14613a0d59c04,0x22819e05110b,0x708cd02b509],[0x1c661212c5400e7948d0acfb40561,0x1d28118642b60b53dc00b0f900651]),
(0x5231930021146330105844132554a5,[0x16c2852f70c80,0x16e290ea49820,0x1212906b601ee,0x1623120073d49],[]),
(0x520b96000c141b6005131880c71b89,[0xe86860502cce,0x18b0bdc328920,0xcb394104bd01,0xcd414800b207,0x83c1ca591a5,0x1ee1882960164],[0x46600965640ee6a90f224f2c2485,0x2d8a839e848c47004c5234e4824c1]),
(0x523193002154633010b842334dd024,[0x142098a48380d,0x16e2292011ca6,0x1ec2852322002,0x20d304e810c0a,0x1465ba0713404,0x14672da714004,0x4115cb7a54c,0x161512002bcc2,0x2e511a22b0c0,0xa308ed23a0b,0x855b9e91300a,0x161512022bcce,0xa472d8953c02,0x142098a46b970],[0x20c71a45063d64704a0534fc400ab,0x190748c415958e241e0534fc40217,0x1dac5190b1892e815e4004730021b,0x34ec329054bc7072c44004730022b,0x31c9500483356f80ca7090a6c082b,0x398902843594d07a1a7090a6c1213,0x2802639283356f80ca7090a6c402b,0x14273123594d07a1a7090a6c8213]),
(0x523193002194633010d0681c0c45a9,[0x70135e838406,0x1a7341ca18402,0x221b5ec38110,0xc13c1cb1814d,0x120590e6289cf,0x4140c1061ded,0xc13a86d7020b,0x97906259985,0xc13c1cb1a54d,0x1b038d4132002,0x10963da320445,0xc049c8b1a9c2,0xc13ba0d58d49,0x6d1418830407,0x4060c89699e8,0x120710e660965,0x20d19d0132802,0x4078c8981988,0x263adaa4c1c3,0x411b2084b5e7,0x2073356a18402,0x411bda84b207,0x12061062719e5,0x807b16513928,0x1d03a92d094cb],[0x41ee6b16a4a0e6290620811e40145,0x41ee6b16a4a0e6290620811e80291,0x100c2844942da61c14e79ccf80691,0x15802082b4254e1c1a679ccf80a91,0x41ee6b16a4a0e6290620811f0102a,0x2dee829873082d22500194e8c1291,0x1c64300b07b96a489ac404b281845,0x14222018942da61c14e79ccf82291,0x1ca03106e7c1ac4896a404b283045,0x41ee6b16a4a0e6290620812083801,0x11233a02b700b0635427990f43805,0x41ee6b16a4a0e62906208120c3811,0x102838d2072d42634b07990f43841,0x39f042809634e6188a40ad0603881,0x380a441ed624a4188e60ad0603a01,0x10412b00b4254e1c1a679ccf84291,0x358b83dca4a0e6290620811f0802a,0x414c5bdc73082d22500194e8c8291,0x18833940e7c1ac4896a404b288445,0x180538c907b96a489ac404b28c045,0x358b83dca4a0e629062081208c401,0x1d012246b700b0635427990f4c405,0x35cf82d884a862290e608120cc411,0x1c692050072d42634b07990f4c441,0x214073e09634e6188a40ad060c481,0x220f7014d624a4188e60ad060c601]),
(0x5219918020d4331810703c0619b31e,[0x6479d2b63808,0x8371d2c53c0b,0x22835e833005,0xa66c1ca0ac02,0x835b9e953007,0x60591c74b14f,0x7429e46ac70,0x1405ba053b4c4,0x10063da13c044,0xe0521c46b070,0x833b9ec5a50a,0x833bdcb62548,0x8363dc93ac08,0x323169439e7,0x647b1693b808,0x8372d8953c07,0x833ad8f5250e,0x643b16e7a548,0x16e50064324e5,0x416c18833c05,0x1ec400640a4e2,0xa68356a13801,0x643bdcb62408,0x1271ad8f2902e,0xe91b16e090af,0x603916e4254c,0x322d07729e9,0x60610e8729e9,0x3790e85a989,0x83431477b9a1,0xa6041ca0b562,0x1271b9e40b165,0x22035e834185,0x41041882b5e6,0x1058054710daf,0x643c188505eb,0xa60356a141c1],[0x41ee6b16a4a007314831051e40055,0x184b38d4873d302040d2b0bac009d,0x41ee6b16a4a0e6290620811ec0115,0x393043d4d5b0473040520c208011d,0x19433ac4f7212d28410230bac021d,0x19053a48f731a100c505a8bd0028d,0xce01182f429892b570238b340295,0x1ca83112c73db058c41028bd0029c,0x24ed440cf53163104052388e802cc,0x354c5c1ee3a0c520403124c38038c,0x3040525c1320ed28e0b23ca6c0515,0x280263928304eb20e0d2bca6c0915,0x358b83dca4a026394021911f01055,0x24a24106f7296103590398c201285,0x2464408aa73d703b581018c201294,0x34892bd1072d83118e10290ac12c4,0x292e60801320ed28e0b23ca6c2115,0x40a23b1447b5c10192b1a10343805,0x414c388ad791cb199210210343814,0x41ee6b16a4a0e520c410192183840,0x41ee6b16a4a0e31040629121c3841,0x38902a90963da3118e102d0443844,0x416c6b9e84a8e62840311121c3850,0x31c950048304eb20e0d2bca6c4115,0x41ee6b16a4a026394021911f08055,0x20834944f7296103590398c208285,0x204548c8a73d703b581018c208294,0x15e86913072d83118e10290ac82c4,0x1d8a814447b5c10192b1a1034c405,0x1c458298d791cb19921021034c414,0x358b83dca4a0e520c41019218c440,0x358b83dca4a0e31040629121cc441,0x16047214f625a1018e312d044c444,0x35cf82d884a8e62840311121cc450])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_20 : OK 16 L17.flatten (d16_2_20.map (fun x => x.1)) := bat_ok (by decide) d16_2_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_21 : List (ℕ × List ℕ × List ℕ) := [
(0x5231930021546330107842330dd024,[0x82094ca6380f,0x1016886c33c10,0x1b03214100c47,0x1ca018a43896d,0x1602a54e19c8f],[0x25487c1cc3aca46980110c24400ab,0x20a7026020bc8b7354c30cfd0021b,0x216e380b06bc23219424b0a98022b,0x350460049184ee7a9662c0e981213,0x40af034e819849629cb204c241813,0x25ae580ef140653314440455c1a03,0x41ee6b16a4a0e6290620811f43802,0x15813a0d04bc8b73443029118402b,0x3101680a9310ee7a963140f6c8213,0x1ca32212e7ad8d504c0808f40c00b,0x3da7641c5489640a060519068c013,0x34072be03111cc4a0ca58480cc203]),
(0x5219918020d433181074380e06331e,[0xc549c225c00e,0x20d289400a0c7,0x13038966080af,0x20d119003a825,0x12d3998270025,0x1809a77b0c8,0x2231c106bca9,0xa611c0d4b830],[0x41ee6b16a4a007314831051e80155]),
(0x5231930021142721109846024c5873,[0x16a33a0720820,0x4102d474ba0f,0x2d3980e83148,0xea8184d5b801,0x14733a0b0082d],[0x2a0c7adc339922010a16a0f642541]),
(0x5231930021142721909846024c5872,[0x161141c779940,0x14e5984723420,0x20e12da70980a,0xea8184b0382d],[]),
(0x5207906038140f061a16090181cf1e,[0x188794c713401,0x838356a33807,0x417b16943805,0xe66c18823c03,0x20139e953165,0x10f014c713201,0x5621c23a82d,0x322db0728c9,0xea34188195a4,0x1097b207114c1,0xed018a81c184,0xc049d647c06c,0xca811071a5ab,0x1af41c2c824a6,0x83301b04a8eb,0x646c1ca3ac06,0x2263dc942c05,0x76c18833ca4,0xa0521c28302d,0x8794d0134ec,0x185400223b9ed,0x1139054a98b,0x22039e953165,0xf0335e819404,0x1af3a070628c5,0x6402daa341c9,0x128784e658d82,0x322ce67260a,0x27618a81bda9,0xeb1a60673c81,0x103814c7535e1],[0x21a54920c52cce78c4101c8ac0683,0x1c066a5107b9821902552cdc008a5,0x15813a0d0481e21914d72d1180925,0x2181034aa3888b19a0973cf6c0945,0x86a5c1c4499886bce10150e00964,0x30026a087504a65a5c383ce981285,0x354b4b8cf814831310101cbc81854,0x408f1b4e8114ce5840a624a4418a1,0x320e7b4ab4a14638c4101107418d0,0x3da45a8ee815093040313052c1960,0x11306a0aa6196f7040311c8ac214c,0x292e640433208b3b4a103cc442944,0x4ee34109291621b1aa03d1103805,0x20e662c8983ca21b9a10291143814,0x2a025a0af70cc7231a10249783844,0x30d02b94f21d0d48c4102d1b03850,0x260e3148f5a18d5040311c4b43940,0x21a40304a3942b30e0973ce984145,0x25a801ccf831c3115440acdc08055,0x20e66142983c03135c452d1188215,0x340562027510435a5c683cf6c8285,0x416e18949230cd4040f3950e08291,0x41824a9c6191075840d2bcc448681,0x3467241e2418ab72981024a44c054,0x392653570790a21840c41cbc8c0a1,0x35e5831c95a90730403111074c0e0,0x29676bc90720a648c4103052cc290,0x40c8385c54ac831280c6bd110c405,0x2d843a0d0495e31040e6a9114c421,0x21658284e798643840c6a4978c481,0x38aa332047a0e96840312d1b0c4a0,0x14c4825cb7b10a68c4101c4b4c680]),
(0x52319300215467109058460305d0a4,[0x162505c4824c0,0x161796004a864,0x1817a4022a083,0x113cd04ad04],[]),
(0x5231920821146330105846030554ad,[0x2b01d2580dca,0xae0816a490ec,0x20e6a90712c26,0x159d23520b0,0x160385c582543,0x2006986813cea],[]),
(0x523193002194473010d0680c0c45a9,[0x242b9ec5812a,0x1a9309c01b087,0x130380625bcc1,0x12a72c0121ca6,0x2659c1070d49],[0x41ee6b16a4a0e6290620051f0012a,0x358b83dca4a0c7280432051f00145]),
(0x523193002190473010d0681c0c45a9,[0x644b5e232180,0x10913004795a3,0x1ab7180a4c087,0xd30dc9830e2,0x641250c33da0,0x1a9019823906e,0x128635e51c082],[0x394959e0863ca66886408117c112a,0x24c7021ac83dc122d4510cd90190a,0x25a801ccf8314522dc110cd903128,0x15c259d4f8300820da1498e8c3908]),
(0x52c1906020d543061071380387fc00,[0x41494837c00c,0x641412502c2d,0x1302142203c6b,0x412412503c6d,0x3241cb69542],[0x2dee8298730924285a800ce8c0155,0x41ee6b16a4a0e628c41011214c410]),
(0x5223930821146330105846030550ad,[0xea72da604025,0x81714ca4816c,0xcd51c500a00e,0x1c3095a05b0e9,0x14b398ae81020],[0x1ca32212e7adac504c0140f642521]),
(0x52319300211463211098442344d863,[0x16c239e9304a0,0x4651c8e8016d,0x25239e953160],[]),
(0x5223930821146330107846030550ac,[0x1c80b52c30047,0x1a6508e1821c0,0x14671c4d0402b,0x1a63a91070801],[0x1c457296d7902c40069340e7c2123,0x49214c80b94d3be0c1ac8c83803]),
(0x5233830821146330107856030550a4,[0x10e0b52c30047,0x40705464b48c,0x43432000bda9,0xa92316008dee],[0x14e2539666850f230091c0f40202b,0x142930d4b3b9a47a010130b203803]),
(0x5231930021142b31109844132c54a5,[0x14b2380131ca2,0x14733a0b68440,0x363da14c0a8,0x16d0ba072980a],[0x310d09c4332a055b9e40243502641]),
(0x89801819f0fc00618600c0c1863fc0,[0x1493a16230025,0x18d73e0430065,0xe82812a788cd,0x12a300e8608b0,0x1f06b8c51b004,0xa6831ae53c09],[]),
(0x538190c00996830c00d26182bf0409,[0x1ab5048570e07,0x812c1ca1ada6,0x46181e92a184,0x6b8182f22405,0x16d53a0539020,0x62019b07948c,0x1013a54e7816c,0x702882033da4,0x1013b9ec5812a,0xcf4896064103,0x1e9618e81ac02,0xb020d4d10406],[]),
(0x523393082114632110b846024c5831,[0x41700ed28d49,0x2e329843940d,0x1617292539046,0x1c80b0ed21869,0x78356a408c3,0xf48d62640a8,0xf00356a19848],[0xc244a9c663c402b51059cab82219,0x186c2a00d3a48b0be0e508ab43211,0xcca0b528200ef2add0608ab43811,0x46b299ea1398d4820821cab83821]),
(0x5231930021142721109844234c5863,[0x16472921100c5,0x1c43254b0142c,0x2202dca81c8f,0x18b4900173cc5],[]),
(0x5231930021142b20909846032c54a5,[0x1642b9e950820,0x14b11c8e804c0,0x1242b9eb0082c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_21 : OK 16 L17.flatten (d16_2_21.map (fun x => x.1)) := bat_ok (by decide) d16_2_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_22 : List (ℕ × List ℕ × List ℕ) := [
(0x5219918020d633580870340818331e,[0xa6121b002829,0x22835e733005,0x41819e86a405,0xa66c1c012d41,0x412c12863ccd,0x127030640bdc2],[0x39f04280962da730c452050600195]),
(0x5231930000d46330007846136d5026,[0x20e42da702866,0x16c1b9e929100,0x1ab3a146181d0,0x1cf48c854016c,0x820052c515e6,0x1e5010690ad82,0xcd829070b802,0x141100cd21e05,0x1d04356702866,0x18b78c8503928,0xed818680b80a,0x20d380c140943,0x12f6150322c02,0x18f480a440443],[0x41cf5b14831c834942d00817824a8,0x3a0f6b16a2a0e64902010c1482588,0x3a0f62d45204c91a0e06881782614,0x41cf63564384a93290200c1482644]),
(0x52a1906020d78346027130c207fc00,[0x83135102a820,0x412a1a34c08f,0x1051012f19c24,0x901a1a25002b,0x412b5e024183,0x85c12f208ca,0x10e580c722923,0x32356a141c5,0xe0718a953d8b,0x61209686a605,0xa72da43c066],[0x3c644998a708ad820e102ca500187,0x3828110a61a5ea5b587040ff804c5,0x358183dcb51928394831011d4c083]),
(0x5299938020d633580870330800331e,[0x167521c32a486,0xd02a1a25802a,0xcd3940a0c1c2,0x71352c33825,0x81412f32c25],[]),
(0x522790e038160f460a1600c201cc1e,[0x11022ce603c6a,0x643b510028c5,0x20621d686bc60,0x901994b3810d,0x83321b05a8e0],[0x29233942d3080b2220c7b827004a5,0x246b51dc27b1a53208104055405a4]),
(0x523393082114632110b844234c5821,[0x1c4498a15a980,0x2e02984398ad,0xea3357070801,0xc548564629c8],[0x1d245bdc3516061040d430e342161,0x3105305e41b40b51dc282513c2229,0x28a7185c032050635e9590fb03821]),
(0x538190180d169303831380337d8020,[0x7012ca603c2a,0x2051106603c2d,0x1e940d863940b,0xb1a8c140a07,0x222c00d32883],[]),
(0x8606e00611cc00540e8ac748640ec0,[0x208690a60386b,0xa41a206039af,0x20f30dc42a007],[]),
(0x5219918020d43f19981c030187b300,[0x225a9e480066,0x4b504a620203,0x2062a14268027,0x2064140d0a8e2,0x225a92428070,0xa64400d128e1],[]),
(0x5207930025140f221311884c019cf8,[0xc469d8e2a410,0x2056906833c07,0xf06986a22c05,0xc4395c98300d,0xc42b52c83807,0x120639e132c44,0x205010683b5e6,0x60429e182c4d,0x12a5b8613b446,0x1603a92e808c3,0xf2a12c80883,0x4103dc91ad88,0x4102d8953dc3,0x733a0a4ada4,0xe03356a20dd0,0xae398296b164,0x6052d023bc30,0xc429d898380d,0x2013d434ad0c,0xae325a40b0eb,0x1802250f708a6,0xc703a0a23569,0x81615c6425af,0xf00186a2b564,0x1040c8551ded,0x863da508c82,0x103a8ad1a0cb,0xe0328b070dab,0xc4695cc82407,0xa72da708cc2,0xe86c0c452ca3,0xaa6c0c41bce8],[0x292e64043321a5591e101cc440570,0x24102a0ed218237a9825b8f740931,0x41ee6b16a4a0e6290620812201055,0x24e82c006235ea08d825b8f742149,0x394b38cac411a10412f118eac3809,0x38a33ad44430106852f118eac3821,0x292e698e380985591e1020c4c3888,0x28e66b92280d64615e1020c4c3a20,0x404b1a8cd7b0a93a1c10107f43a80,0x28506392830d64695e101cc444158,0x1c8a13c6e43205599a1024ea44550,0x15222206e7c1ac5a8c101cc288454,0x21a403843485ea29967830ebc8621,0x1468209307b96a6b0c101cc28c054,0x204e011a148ca67a967830ebcc089]),
(0x5231930021d4632090d842230d5428,[0x201408ed0286f,0x1b041c4132860,0x1030b5e23b200,0x266c08a42c47,0xe20c1cd41943,0x411c0a06a9e8,0x1a8188f061820,0x1227950358584,0x12f015032058b,0x61820af3a44d],[0x28e9038a40b1e2441a658c9d81017,0x18a801d2e7ad8d50c901051281213,0x34032be0e42c26389446247b8c203]),
(0x241f219a9331c0c0700300f981b300,[0x2c12d4430065,0xce4140182c49,0xa662d0183847,0x415b1c6180a4,0xce414100ad22,0x3628417b487],[]),
(0x5231930021d4673090d842230d5020,[0x141de932c70,0xc702910585ae,0xaf4906c58801,0x204bce32c10b,0x10218030699ec,0xe2818685002d,0xe2818685342b],[0xd22418f063d64704aa034fac00ab,0x2462320e15958e241ea034fac0217,0x1c2929903611ea6b970009140402b,0x5063912e7ad8d50870014d14408b,0x202621d2260dea6b970014d148207,0x4e93150e7ad8d50c900091408213,0x1ca32212e7ad8d504d0008f28c00b,0x14e341121619ea6b970008f28c203]),
(0x523193002154673090d842230d5021,[0x1c1590e628149,0x228006f51506,0x1c15a920314e4,0x802b9ec5244b,0xa33a0723562,0x402b14e1b48f,0x14b098a43b810,0x1ca018a46ac47],[]),
(0x5231930020d4673090d842230d5022,[0x4b092062814f,0x1227950320181,0x234004f39609,0x406c18333d0a,0x1c02a54b61c83,0x14059a0773424,0xe06c1c642d43,0xaf4906c58801],[0x31ab21829821e551c0e1881e800ab,0x2d2a410af80cee699800891c4021b,0x40261314849c042bdab1b8f68022b,0x14624a02c829c65900f3b41c8408b,0x2ca1118044b4f07a9881b8fc08213,0x246442966785c7131b0015060c013,0x140930d4b3b88d43e01608a24c203]),
(0x523193002054673090d842230d5023,[0x12260c8e400af,0x20e51c4d58cc0,0x4b229e0340ae,0x1c15a92530087,0x2003a1611bccd,0x407b20323505,0x203408b43d47,0xaf4906c0880b,0x1c81804d49987],[0x29283942d782066106e12c2542216,0x15070918d0292e5887033cfd0222a,0x4b2a1a71a830611e6724f24282a,0x2d8a1942470208324ef1341a43206,0x180960ca40a0ed5be02538cfc380a,0x8c1a4e82ac30699e2728cf83822,0x80d315eb0c069629c441ca703a02]),
(0x5231930021d4473090d842230d5028,[0x4b029e581026,0x2435ec31070,0x2d31c5040d40,0x201a6077ad05,0x1a181c461a900,0xd03a90d58801,0xe23343000d48,0xe20c14643563,0x24594ce4894f,0x97b1641b8a8],[0x15a409d005a5ea1418e30cfbc0217,0x3a0f62d44434c918827014eac4213,0x114270d307b4064058559cc1c80a3,0x94903e08231c331dab094ad88207,0x5c559d4f01868491ac1410088213,0x90d03e0c22dc331d49094ba0c203]),
(0x5213930021142b3110b856030c50e4,[0x2b110e6481cf,0xce128205b487,0x1a239861521d0,0x1601120a494cf,0x13390d130e4,0xf495035c184,0x103b56a194c8,0x407192152087],[0x1d0a008640b60673d854ac4d8202b,0x29ab724e260e0103c86414bc02143]),
(0x5231930021d4671090d842230dd020,[0x18111503025e4,0x4b504102bcc4,0x18148c8f008a8,0x680320d488ef,0x6f0a0a913010,0x1e54906c58801,0x74352c83866,0x491bc0c29101],[0xd22418f063d64700aa0b4fb400ab,0x2462320e15958e241ea034fc00217,0x24831394f2c0286b0c059cc184017,0x416313cae524266350021cc24402b,0x404f4814458ce56b10e098ad4408b,0x202519d2a6ac0f71a04130d188207,0x3c874b965189803402a434e348213])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_22 : OK 16 L17.flatten (d16_2_22.map (fun x => x.1)) := bat_ok (by decide) d16_2_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_23 : List (ℕ × List ℕ × List ℕ) := [
(0x8c18c01c23c540702a6e38c2067000,[0x222310d04065,0x4182506600e5,0xa04b0417120a],[]),
(0xc1f846180c54c71aa0e08c2067000,[0x2222caa43c60,0xc53a422801ee,0xa901d900bdc2,0x8b50c0d0a182,0xa649c22721f0],[]),
(0x5219918030d533381070380600331e,[0x416c1882bc06,0xc56c1ca12c01,0x130080c53ac4f,0x1207b16313881,0x1093bc2223203],[0x41ee6b16a4a007314831052080155,0x41ee6b16a4a0e520c41019224c440]),
(0x5207906034144f0e1c16080181cc1e,[0xa63c1244006f,0x1287b0a238026,0xe66c18823c03,0x20919d656bc86,0x838356a3b806,0x97b16233827,0x1492ac8313a01,0x830194d4c1c7,0x643c1206aca6,0x83541c0299ab],[0x11233a02b7004a3160c6bd0f40155,0x41ee6b16a4a0c520c4101d21c015c,0x208b618ef825cd5144100d1144154]),
(0x52c1906024d5430e1070380187fc00,[0x1302896478061,0xad8094440061,0x416c1881bc04,0x83095b002849,0x836c1ca0ac02,0x95b9e7230c3],[0x41ee6b16a4a08501cc310520c0155,0x41ee6b16a4a0e628c41011228c410]),
(0x5233930821142b3110b846030c50a5,[0xca71c8b0804d,0x2e6a98539006,0x227192052087,0xea33a0b68041,0x1612394249cc5,0xe67290d5c022,0xc7141ca43560,0x2b7292530087,0x1ca398a1111ab,0x149710e658825,0x180185e969105],[0x184349d0f838aa591a00b0f802129,0x883519ae5bc0981d0c284ec42141,0x396d19d0933d85828440045242229,0x19ed0a480116071b14b720ef42829,0x142050dae5bc8981d0c118fb03821]),
(0x5219918030d1333810703c0600331e,[0x1a7819022802a,0x223c0a67b408,0xa60b4f002849,0x14972da6180a4,0x1205b9e333085],[]),
(0x52c1906024d1430e1070390187fc00,[0x64134b04a820,0x130111e06ac23,0xad811021802a,0x205180225a08a,0xb0100647ac28,0x1ed6002234128,0x12063dc612ce1],[0x15c259d4f830833010d0a4e8c1125,0x1ded8218e5a8c520403124fa01903,0x1d88835ea5b8c520c41024fa0310c]),
(0x52319300219463211098460304d873,[0x16c224c1781c5,0x1ab3290770a01,0x254904b629ee,0xb53845224e6,0xe18196a4380d,0x20d3a14610403,0x252254e6016f,0x12503dc41ad82],[0x298d43e0530dc70088b0a47904429,0x298d7002732d05788838247904609,0x308e03d075052b309b01951a8c409,0x3c0123928194ca609a75c0ba0c421,0x3c013316a19c88709a54c0ba0c601]),
(0x523193002194632110b8421304d871,[0x1e71a6022ad0c,0x68835e013027,0x27698685020e,0x1202bdc412d83,0x433a0a96bc10,0x607a0a90b050,0x1804bdc4404a3,0x13320823dae,0x1c0511a15b0c5,0x202381035bdaa,0x10a3c1c61056d,0xd0a150188cc,0x14972da7208c5,0xef126002a163,0x343da14b202,0x1c0611a64a825,0x12503dc41ad82],[0xa3385423408e7a5686b0d6805c2,0x11205b542194f04382f33112405e0,0x2822582097308830da579ca801056,0x316a41cc9801c20906d7951181252,0x31f072961124ed1a080314ec02154,0x3c6d339620940c81d48490ea021e0,0x1da22990f741444b0035851443054,0x192c22a0e42c0d385e228c7e430e0,0x414c5bdcd014c14a08238d1303144,0x90e496075180d185e462ce9431c0,0x1a2519633950f811c14b0dac3250]),
(0x5231920821946b3110b846030c5429,[0x1c25a92538486,0x1c25a92538086,0x1a70c1ca41803,0x162792064a805,0xe05182d821cb,0x1e9115032300b,0x52254e7856c,0x4e590e628149,0x60405e98158d,0x2076a14330820,0xe00b5105186e,0x11b52c3b910,0x11b0ed2b909,0x20800cc209ded,0x125031640bdc3,0xe5a92538486,0x1a7004ca1c1c8],[0x2802598e87358f80ca1224a6c01c6,0x1ca01998f241015b52a138aac0256,0x218131c6a6ac0f72482814f5c0456,0x218131c6a6ac0f72482814f6c0546,0x15812247043ceb7344051911805c2,0x1d28118642b60b53dc1030f8c0652,0x20a01998f240e15b52a138ab48216,0x1dae214cf64140089091ac4c08246,0x8066354828c2923dcb81cba88446,0x588208aa6806f718e982cfc88612,0x52433da0116071b14e42cef4c016,0x11813a0d04bcab7344050d13cc406]),
(0x5233930821946b3110b846030c5021,[0x1c222c2629d49,0x8e094ca4ac0c,0x14b118a43b810,0x78196a6b848,0xe06994e82c28,0x42ad89539e2,0x2b7292530087,0x1c25a924398a0,0x92b1640bdc3,0x1c2590e62a809,0x1a73060870c0a,0x91bc2c29102],[]),
(0x5233930821946b31103846030c5023,[0x1622bd401c089,0x1c4094ca62c09,0x1257ad8023862,0x16810cc74c00f,0xca3804b6920e,0x653a070b564,0x149710e62882b,0x1a03a1c11b0d0,0xa4481620a9ec,0x73345008d0a],[0x4a919948239e7581ac140a940456,0x24e83086f838aa591a1030f7c052a,0x1ca15246d3011063dc412c2700616,0x256a220a63b20d73c610091b4062a,0x1d28118642b60b53dc1030f840652,0x11813a0d04bcab734401a913c442a,0x30c273c0b6a8e848cb00910ccc40a,0x156219c0832590539e40b4d04c422,0x21864aca019daf23a0a1050c8c602]),
(0x5231930021942721109856030c5871,[0x10b0c12f30807,0x343da24960c,0x2d31d8080dc8,0xa14bdc41816c,0x4080d4d414ef,0x17b20849864,0x16d500c72ba02,0x1607292538886,0x1e900c8c404a2,0xf0008ca42da3,0x34098f3952d],[0x18a801d2e7ad8d50c820c11282541,0x258d2be0a59dc110cc80108644429,0x25f068c87409c05942c519008c409,0x25f0680a740dc15984c510f6cc421]),
(0x5469a6204208ce61e10c033614021e,[0xa2098eb781ca,0x1cb3a0a269823,0x2272d46380a8,0xae518e21ac2c,0x41715073016a,0x1c6514030ad82,0xaa7180c0bc62],[0x24a66356a221cf3c04100ccb82434,0x15266b0e8829ee5904100ccb82454]),
(0x5231930021944b311098460304d073,[0xca7356104087,0xca0adae81c80,0x27341ca68168,0x1ab0994e41c90,0x1ca22da601c25,0x1460adae11c90,0x1804bdc441423,0x207118605b50a,0xa903dc412d83],[0x1e8611c75052b309a51c11a84429,0x19ee3b14112e051a488034f18c421,0x1d624bccd4100e184b0629008c601]),
(0x5231930021944b31109816030c5073,[0x1680c12f30807,0xf05186d5a002,0x1607292538886,0x14173567040c4,0x207509a33200b,0x1ab3282e81c80,0x17352c32087,0xe68054b6b848,0x1ab09a072290e,0x1230cd4a1cf,0xb214ca789c9,0x12c03dc4184a8],[0x30e65a5c1129a51c1e0220a482461,0x15a409d005a5ea141861b8fbc2541,0x41ee3104d2ad47620030a42908429,0x41c35b087494414340a33d14cc409,0x19ee3b14112e051a488034ed0c421])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_23 : OK 16 L17.flatten (d16_2_23.map (fun x => x.1)) := bat_ok (by decide) d16_2_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_24 : List (ℕ × List ℕ × List ℕ) := [
(0x5231930021944b3110b8421304d071,[0xef1a60262d05,0xcd0a91021c0e,0x1ca218ab69c01,0x37a0a980981,0x52254b609cf,0xef1260858065,0xe0540a230d6d,0x1207950358984,0x9395037304b,0x27698687020a,0x20435ec31070,0x148818eb6b841,0x80731650bd2d,0x16b20873c64,0x12a398ab6904e,0xc351c2d121d0,0x1e01a0a908990,0xc551c8e13570],[0x3c262200b8284c49da32b906001e2,0x24321ec6a44b516033b90600256,0x2e0d52005609e40b86931c5b405c2,0x2a0c49c0658de513488704ea01254,0x20961d45209e61b968684ea021e0,0x4a8124707b08b500c76b81c82560,0x3c6d60409820463b9642a8e943054,0xe5685eb1b8c44aa026207e430e0,0x3408590a619c2c53e0e124e9c3144,0x6c685e659c4941604728e9431c0,0x3ced28404824cb730625207e43250,0x20a6a164185e51198971c5b48056,0xca24242b32890635e70381c89244]),
(0x5231930021944b3110b840130cd431,[0x12a3384b694e4,0x13011de358106,0x207309a850c0b,0x12161503201ee,0x1c402981595a6,0x146580f073444,0x34044f6960c,0x4705656bd4c,0x20635e874064,0x1202ac6221dee,0xe0141461b568,0xf0100ca1b568,0x7498687344b,0x1634a4429c3,0x65a8f02344e,0x20912166180ef,0x680418113da7,0x10080cc70b44f,0xca3adae11010,0xd32910704e4],[0x947599cd021840c1e32a4f5409a8,0x2c222012c520cf70e053b4dd009e0,0x350438cce7ad2c50045804e642154,0x3d90539683904368520314ec821e0,0x5233950b53890780c2634d182550,0x34285986201c8c53e0e2a4f542944,0x31c8200ab509e60c0693b4dd02960,0x1429520c263c806b8eb1c113029a0,0x9af521656240409dc61c113029c0,0x2dee3944150e0449808634d1841a2,0x394b38cad7918940806804e6441a8]),
(0x860ce046118c00580e0a8518c41789,[0x245c06c401ae,0xeb6354300450,0x151dc51c1ec,0xb2352340990,0x435016c3912f],[0x41e3139a92ac0821d860a8df01485,0x3e0871cca690655b0410245741c05,0x28a283120705ab7a0e619063c9c01]),
(0x8606e04610cc004a0e0a8548641ee0,[0x66441e569dc0,0x1cd8200322ca6,0xb6b10412601,0x1aa19d6283025,0x16c200228292d,0x41624e05bd44],[0x3e09718ea694445b0610205781407,0x41e20b5c96200b19d46290d9c1485]),
(0x5231930020d46e31909856030c5024,[0x5032d0153ce0,0x41819e059107],[0x3dd043027201a91aca23290c8042b,0x254e314f062c62081a8790a700453,0x80d315eb0c069629c8390a700543,0x2565430c019daf23a020a90c8c403]),
(0x8606e02618cc004c0f0b47886200f8,[0xa66a0e403e03,0xe3330b0081a2,0x1a601d101148c,0x4c5840a69d23,0x1af31d0409402,0x226012a6bd67,0x4162cc3481aa,0x415b00a19d2d],[]),
(0x2467261a8d331084610c0336140226,[0x41595c0634e6,0x22619002916a,0x1820950752c06,0x223296c6a0a4,0x146614817b443],[]),
(0xc67878180c43c67a98ccb00003300,[0xc51214b3b420,0x8938c0183c4e,0x10919c418148e,0xa60acea03448,0x83489c70a00f],[]),
(0x5213930021944b3110b856030c5071,[0x207309a850c0b,0x6f4a0a264001,0xca59c8e13410,0x12c0bdc419408,0x1c8090e662da9,0x1cf4942c58c82,0x303a1626bcc3,0x1637882881d25,0x83620af0c12d,0x67356a0c087,0xa5ba06234e5,0xb114ca4920f,0x1a2398685060e,0x68081e968987,0xc052dae11c90,0x1000b5e33c186,0x90b06f71504,0x40594f048d4f,0x207100ca1b568,0x663b45072901,0x6f4012c11430,0x30435ec31067,0x1202bdc413163,0x963dc41ac25,0xc069c8e42830,0xc225a178dc5,0x1e71a60262d01,0x50580e67a145,0x1e3426020940c,0x207352c38c86,0xef118685060b,0x45b9e9530a6,0x14602dae81c82,0xc78280b6b848,0x187698685082e,0x18048468735e4,0x37882829d30,0x120795035b044,0xc03b4500a14e,0x189081e32150e],[0x20e97b06a6ac4171810214d8400e3,0x30cb03c222346e428f02a4ba001a3,0x2d0e3098d3a4a1041ea1907bc01a9,0x14403b1061b8307912a6acee401c6,0x1c6a408af740c402d8d0a4ba005a2,0x24cc5142f740e81b40222cc0805c2,0x180152de81c1a448987714b581a14,0x3cb0034620a907339696107bc2522,0x5c559d4f01868491a28310082541,0x3cb0034620a907339696107b82542,0x1128008a609dcb7b1a382868c3814,0xed1bc85408ce531300acc0840a3,0x2d0e3098d3a4a1041ea1907b840a9,0x34644be07409c0594265310084429,0x467288c0c0ed7a50b194d844582,0x406672880784ed1250b2b0da48a14,0x35cc79a0258d21020872a868c9218,0x20e9100aa6ac6f71a01230da49a04,0x31a24a1cb21c03504d0794b589a10,0x2424799ac82843380ae42cee4c0a2]),
(0x521393002194632110b856030c5871,[0x10d38cc113010,0x1e34a0a20c00c,0x207688ca1ac08,0x12c784a41b808,0x45b9e53312a,0x1405ba07234c5,0x254bdc41b162,0xb114ea7ba09,0x1ee4942c1106b,0xe099246ad87,0x44b16e098af,0x1c8099246ad87,0x16d3985072141,0x1814012f3106d,0xa81cab6b846,0x463b56a43a01,0xc369d8153910,0x6f4260261401,0x1011b0ed79809,0x20e518a46b167,0x187698685060e,0xf01356a19808,0xaf0260220d6c,0x1607292538886,0x43820af6a407,0x1a601d81821ca,0x12c0bdc419408,0xe03290d58a0e,0x7698500ad0e,0x1202bdc460563,0x1207942c1386b,0x92bdc418562,0x1a031d8140dd0,0x1a03985072901,0x160829e539046,0x313ce848605,0x868443324ec,0x1e02a60262163,0xe03356a089c8,0xe611a64a825,0xf4942c59062],[0x54232ce3615d07a1a0224ac801c5,0x2cc7504487358f80ca4024ac801c6,0x414c098477a16d224032b8e7005c2,0xdf06ac07325c1221822a8dd01a14,0x182254189581e469d051b8e702145,0x312d79603719620a8e02208643212,0x216e188856a8f00198f0a4b743814,0x15f04b1aa59dc110cc40208644429,0xd66624ad5060703c4e410ba49814,0x2da078e08730c409d25128dd0c0a8,0x8645a1c63b1a0815417a4b74c4a0,0x258558ccf809403b428710ba4c8a0]),
(0x52319210211463211098460344d863,[0x1ee0ad8901486,0x18b204a9339e0,0x18b4b9e821825],[]),
(0x84e0c01c2cc5304629e8fb08003300,[0x223310d3c0a0,0x22240e943060,0x107100c51bc24,0xa6435eb0a802,0x1388c522189],[]),
(0x821ee00610cc005a0e8ac708640ec0,[0x103790a64b5c0,0x412306d49c0b,0x6a03c222a4ee],[]),
(0x820ee04611cc00580e8ac708640ec0,[0x4c0b52402c67,0x41625a45006b,0x1825840a21d2d,0x414ac6453580,0x22625a402c6a],[]),
(0x4e7858180c53c47a988cb08003300,[0x2232cea43ca0,0x413a8892bc06,0x1665140d0a182,0x107080c523843],[]),
(0x5299938020d43f199818030181b300,[0x4122c0a79869,0x835812f7304a],[]),
(0x85c0e0061e0c004383e1f873039c00,[0xe62a5ac7ac80,0x432c1e10388d,0x1af0150220467,0x432c1e00b88d],[]),
(0x9301908113013c27b27234cc087000,[0x22241e729860,0x4123e0741860,0x20f10cc722c20],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_24 : OK 16 L17.flatten (d16_2_24.map (fun x => x.1)) := bat_ok (by decide) d16_2_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_25 : List (ℕ × List ℕ × List ℕ) := [
(0x9181882108c88d05d91049847831c0,[0x1433904174008,0x1ae3b08849460,0x14321e0172448,0x4180d4449c0b],[]),
(0x9189880108c88d05d91049847831c0,[0x1cf21ca81b140,0x8c1a1ae794e0,0xe3730884bda0,0x2221e007a543,0x1ee41caa1808c],[0x24435bdae611063c1410142cc40cc]),
(0x918188810b08b1165811083799801e,[0x1a51418e0242b,0x227418502daa,0x1a50add062440],[]),
(0x9189884109c88d15d910490469c300,[0x262086982c0a,0x415c069010c5,0x223116900e0a,0xa302d0c13da1],[0x18444b1a1015f072c6752028c110d]),
(0x918188410988991358108904b8a389,[0xa90b4cb6020e,0x2091ac01134c4,0x1906adc548024],[0x1ccc0b460415627292f8108009501]),
(0x9301812104c96109f0024547118038,[0x30288cb53460,0x16608c0d83045,0x123434417180c],[]),
(0x91a188010b08f1165a10093591801e,[0x412a988339e0,0x4163dc8028ab,0x14c0bdc831c45],[]),
(0x9191880108c8ad03d91009447812e0,[0x4151cc41a5e0,0x14b308af80c01,0xe02250e0b582,0x4179d6052464],[0x20645b522716077a98101888842c4]),
(0x9191880101c8ad11d91049047812e0,[0x4179cc402543,0x2248ccb3be00,0x12f111600b0c7],[]),
(0x920780612c0ac1586060cbc07f8000,[0x221b0c06bc8e,0x830b8c06c04c,0x120708ec53da1,0x1289ea224c3],[]),
(0x9189884109c88d11d91049047822e0,[0x224ace383c06,0x7229880bdc2,0x605bdac09ca2,0x41598907a923,0x1ae610a04c107,0x92418d0adc2,0x225980f82869,0x460ad401c1e9,0xec6a12e03c83],[0x20b188aa73ccc69c894046780945,0x20b10caa73ccc69c8940467c1145]),
(0x90638801230a2d264c50070e00b286,[0x1ee508a6030e1,0x16a1a0af80404,0xe1508a603dc4],[0x21f0504ab49c436988c03886c4223]),
(0x90618841218a19234e10870d009789,[0x1038044b03d2a,0x103588300292f,0x41820ea5bc69,0x20c0adcd49008,0x1906a4a15a1c4,0x6b4882803e04,0x1ac0396930485,0x751862711e5],[0x244a0b4a6610eb7810e80c678a105,0x30880b526188ea8016e7946f8a181,0x396153c471b206281a44a0f50a205]),
(0x90618841218a19234e10851d001789,[0xe850caf10030,0x221a9683be00,0xe8504437ae05,0x20f0a96818807,0xc13b9e56b144,0x12b011036404d,0x62402095116f],[0xc8750509741e65b5802885a88245,0x320f4a9cb28482199a7020d789045]),
(0x90618841218a19234a30870d001789,[0x1278102e181a2,0x238ccf22d50,0x70a9ae79603,0x20540a71b5c8,0x169202036204d,0x624020b7912a],[0x20e21a42b5148d600d07b8f008245,0x320f4a9cb28482199a7020d889045]),
(0x90e18801130a3107c674033e603300,[0x223988f2a80d,0x4169a0e3a805],[]),
(0x9069880103ca0d21ce10874d800ec0,[0x22191475c1e0,0x20311d640342a,0x1873148f6806e,0x68780222ad4c,0x228208b53d20],[]),
(0x9069880103ca0d21ce10c70d800ec0,[0x221bd2b02087,0x221ace44c1e0,0xec335e470065,0xf19c222a886,0x418208b53d20],[]),
(0x9049884120ca0d21ce10864d800fc0,[0x1ae21d8681460,0x2219d645400f],[]),
(0x9069884101ca0d21ce10c70d800ec0,[0x203111693b420,0x3591e169c4c,0x1691406403428,0xb189890a08f,0x7240ce129a1],[0x25cb530e64404d2bc61010c44004f]),
(0x901d88012c0aa13848d00458c41789,[0x20f404c551d60,0x2219d8d501cf,0x16a33e0520500,0x2643e0521d4b,0x10b4998483c05,0xa6820ea4bc0b],[0x320f4a9cb284876a062018d784285,0xc0182d056254d23c47718bc44291]),
(0x90178801250aa13848700478641ee0,[0x837b14258028,0x20f2a96838cc0,0x1ee110ea0182c,0x65041e83a96d,0x1684998483c05],[0x1d6e081241bd824194d2c07ec4285,0xc4782d056254d23dc1018bc84294]),
(0x901788012a0a513848f004b8601ee0,[0xea13dc301424,0x14c10c8f72020,0xc32a0ea4c1e0,0x223b9e36b140],[0xdae788cc241053a5610284bc4254]),
(0x904788010e0a512c4872043c6210f8,[0x12f5958830064,0x1f04140451d63,0x1654906803e06,0x902816953507,0x95b51063886,0x645940f4a910,0x1a0330e15b849,0x2201d8653dae],[0x8e8501cb1b0a16a48683cf544415,0x29cf499a2594f060c8102083c4c84]),
(0x9039890104ca0d31cd9104cf80001e,[0xe62354e04065,0x1e629c411a804,0x643b8ad530c0,0x414c0082a966,0x64338ad030ea],[0x1a0d615243b94b78c410211b00073,0x20c16384038d6a234a97c082c0075,0x29cf499a2594e88040c19083c1071]),
(0x20a6487943d23270420e3d00067000,[0x412152c03468,0x2222ca801c69,0x12460e000ad42,0x415a12430067],[]),
(0x20e6427943d23258480b3f00003300,[0x22398882ac0d,0x41491ac59c03],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_25 : OK 16 L17.flatten (d16_2_25.map (fun x => x.1)) := bat_ok (by decide) d16_2_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_26 : List (ℕ × List ℕ × List ℕ) := [
(0x930180611c09c1387000c6378600de,[0x225c1e76a8c0,0x418296773cc0,0x417ad46040ec,0xe67a9622c020],[]),
(0x930180191c08d138700032c6e38218,[0x1f032d4719480,0x672a966011f0,0x16a3149079c60,0xe3590af828c0,0x1a36396414101],[0x41ee6b16a195072192100885c842c]),
(0x9301908113018c27b27834cc087000,[0x482848373c09,0x22780e434069,0x70214e26840a],[]),
(0xf30f3019e007c0f80e0767ce00000,[0x4329de134080,0x620bce58008e,0xc7092032804a],[0x354c4a17039862080a47b86d80279,0x41ec7354941cc520c4102c9340678]),
(0x930180291c09c138f0206686c30231,[0xc7810aa03c2b,0x13070443515a0,0x4058de56a4cc,0xe65149002c2f],[0x20cc1b4012b8497c14b39080c9029,0x29c97880d198ac091075c08149049]),
(0xb30003661b100f083186363a0040de,[0x1a460c07494c8,0x836b14830127,0x643b6053280c,0xe8618640c1a2,0x646a0a960146,0xea818a45b461,0x1a92298803c65,0x644b40541d4c,0xe6800221b164,0x1588c77320f,0xa8524047b46e],[0x41e8624e520c41035c652cef80985,0x2d222bd10335ca60c8101c29c2984,0xd505a5867a0ee684052086405980]),
(0x930980191c09d13870803686618238,[0x415c18d2b806,0xa030dea124e1,0x2272600195ac,0x166814870bc02,0x1ae6002244124,0x77a965440c4,0xc753e042ac03,0x14c1bdc831127,0x1ea180e6410a9,0x8303dc832987,0x83020ca73cec,0x163300227b0a7,0x1c530543124f0,0x682d450bce2,0xe6514907ac03],[0x41ee6b16a491073144100cf080037,0x392c6acc77a83010d00290a180155,0x299022dee388c5481a30a0f7c0315,0x3967824cc429a3115e1010c200827,0x198981dcb429a3115e1010c202027,0x3e0c4b94b69cc801483104f6c2225,0x2909590c3795cd11d8104023028c4,0x3dcb2414c388c5481a30a0f7c4115,0x296e4b1f069cc801483104f6c4825]),
(0x920980191c09d13860803686e18238,[0x16a341e702085,0x415c18d2b806,0x14b3c1e601488,0x16a23e0731500,0x20f3990450165,0x600a4c573c4c,0xc7248813da3,0x8582d4743ccd,0x16a390b0434cf,0x20f590a7428cd,0x120130a373c2d,0xef019041ad45],[0x3e0c2b94b6806241cc92041948429,0x3e063ac64720a96b04102867084d0,0x3dcc2416d380c5520291881649409,0x106659ca253d90425c10345a49428]),
(0xb0600c6663010f002e04f038603fc0,[0x2221d700386c,0x83141875a420,0x1a84b146180a4,0x225c1ee19c04,0x83809270b00b,0x2219d707b88c,0x1a7625e6180a4,0x1006a5643406a],[0x2d4872607635e628404188de80855]),
(0x8c61c02182c60ca1b014428c840fc0,[0xcb690aa03d83,0xcd594675380c,0x603c0cd091c2,0xe05bc612a446,0x18768ca683960],[]),
(0xb30000fe03d183083186363a667000,[0x832b6024802a,0x646b14810121,0x222c1a43806b,0x644b40c2890a,0x1a41b0a248028,0x1a41b14810121,0x831158d82420,0x413c180590c5,0x1a448c0c2850a,0x641360562820,0x4181c062b163],[0x1d6c410aa4bcce804031349f0821c]),
(0x8ce1c00193073087b010330661b300,[0xa612dcd7b020,0xcb5140d3898f,0x16013ca61a824,0x830a56f01c50,0x12478c013c048],[]),
(0xb0600e6633040f003e10f00061bfc0,[0x64141890202b,0xc54314d03ce9,0xe83352c510a0,0x838256240027,0x22491d01ac0c,0x8343209684e0],[]),
(0xb018039e0cd50320079833cf80001e,[0xcd2b14410061,0xed614c40a862,0x187280221a4c4,0xed2988a10061,0x224c1803990b,0xc568c4121d8a,0x2013896932005,0xc0b5282bc46,0x22824c55b0e8,0xc53a8411b604,0xe85c0227152a,0x418012833165,0x832a98d3bcce],[0x31305bdae41cc3114810290b08270,0x31ca3152443e0d38c4102d0dc8650]),
(0x930181211609612c7002455751042d,[0x17028023234e6,0x4081944724ad,0x1906b96608860,0x11ad0c2bda7,0xc15c18d1b845],[]),
(0x918188090a88711652102c058d404d,[0xcb80c440bd20,0xce0c0ea68069,0xc180dab01d2a],[]),
(0xb260066633100f001e10fc0061bfc0,[0x412260b0386c,0x10d3b146180a4,0x162484047406f,0x6461c414412d,0x4122d8903c70,0x1076b146200a3,0x1a801cc51b144],[0x194b38869604087b8a46c0c400915,0x356a641cf4040520c473248f4190c,0x1d6c410aa6840978c467409f04911,0x31305bdae50c45204083990b05901]),
(0xb0e00c6663100f002e04f038603fc0,[0xcd4b1453bd00,0x1a62b1483812f,0xa64b14d3bd00,0x1a9320ec010aa,0xe86b08330525,0x18021da909862,0x18d31d0978ca0,0xec6a5e5184c4,0x8361d09101a1],[0x31ca3152469d63104087c10dc5841,0x19504a167639a313c810145d05844]),
(0x6199998200d00fe00180f0f679b300,[0xc55c1ca10121,0x16d4b8e828d46,0x1c74356a19524,0x2062ad824802a,0x12a6b8c53ac08,0x1cd4012a198e4,0x1495b9072b406,0xc50c1c91296c],[0x2d8d429c730c45204097c090c2431,0x256e51cc5231a100c4883cfa82441,0x25a853dc73320520c4102cbb42443,0x2d8a2a4cf3b48100c48740cd48541,0x2dcd4254523e0101cc3130be88740,0x29ed31d0e4ad8311481040ae8c540,0x314b7ba073040311489434c94c700]),
(0x6199998200f001e001e0f0f679b300,[0x14b4ba06380a8,0x12a32dae81ca0,0x12e6a8c53ac08,0x1ab4b90730d45,0xc58356a0b922,0x1ca4ada6400a7,0x64680e813dc1,0xa65c1c960540,0xc54adaa801cc,0x14e5a5072b406,0x1cd4012a218e3],[0x2d8d324e8814831040a7b8ca01131,0x256e520c52358100c477c0fa81341,0x41ee6b1673292520c410212302c40,0x35cc5a907314831040983d1f83031,0x31a8839e520c410254732c9003034,0x398b81de84840a234a31183303114]),
(0x6619e18020c3018649830707818cde,[0x1a771186500a3,0x1c3234e54b0ca,0x1c56994461c6b,0xa63ba0c22c03,0xa66b86461c0b,0x643b9ea32405,0x414a1ab7b00a,0x414810f5c14d,0x8301d2a2b9e6,0x41581104bd8d,0xc501d6c1ba04],[0x414b7212f3898530c8d0050801015,0xca6639a45c1474bc4102103c1017,0xc245892c51dc6015a87c0abc1115,0x4645b14249dc5698087c0abc1415,0x3d8e519a782d23114810208e81a03,0x414b7212f3898530c8d00507c3015,0x41ee6b16a4a0e520c410192403500,0x25ed3160459d43104086390d83501,0x258b828a4735e1018e312087c3504,0x312b811ca2b5e63840312087c3510,0x310b825c6535e100c4521c8d83a00,0x2e0a711e84b1a100c473150ac3a01])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_26 : OK 16 L17.flatten (d16_2_26.map (fun x => x.1)) := bat_ok (by decide) d16_2_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_27 : List (ℕ × List ℕ × List ℕ) := [
(0x7819998020c301c1d800c4c601bfc0,[0x646ac4163c0e,0x1c66940a61d2b,0x16468c0163c4e,0x8313dab43020,0x1a572d49604c3,0x41435e452c69,0x414006f4ac90],[0x2d2863daa740e100c452190f01503]),
(0x1999878083c43d19a67c000061b300,[0xee6a0c55a40c,0xec5a0837240d,0x415408f32405,0x834bcec12c01,0x1ae380a65c10c,0xa60410e525a2,0x8303d0c1256a,0xc54c10e13401,0xa60c0ee53522],[0x41462906102dc84bce26b107c0155,0x41ee6b16a494831040839922c2901,0x41ee6b16a49cc520c410212346900,0x41ee6b16a49483104083992386901,0x3e0c5b9aa49cc311481021234a900,0x3e0c5b9aa4948100c48399238a901,0x41ee6b16a49cc520c4102123ce900]),
(0x1999878083cc3119e60c003061b300,[0x410296433c65,0x12d72206600a7,0x12b621e43806e,0x18b400646bcee,0xa66c10e12401,0x8303d0c0a562,0x410296f30c90,0x1070388c6a566,0x1cd400a6640eb,0x107030ae1b524,0x8303d0c12d2a],[0x414941ccd2adc323c410310640354]),
(0x1e6181e0e0cb00479980c4c6018cc0,[0x836820232025,0xcd7140c1a564,0xc53b94c1ac04,0x1a771a0460065,0xa65b00a71d2d,0xc55b06e49daa,0x81414f21c23,0xa4bccc11d68,0x41821a37a480,0x64040ce134e8],[0x410e698af09049600e35a8e501115,0x41ee6b16a4a0e520c41019248b400,0x19278358872de100c45228854bc00]),
(0x1e19e18023c13c41886b3738003300,[0x107088a620203,0xa63c18e0b402,0xc54416d13801,0x413bcd022003,0x417a0e301490,0x643bd8a12401,0x8343d6912801,0x16c6812a311c5,0x18b68149311c5,0x16c501ae19524,0x18b501cd19924],[]),
(0x1e19e18023c33041980b3f0001b300,[0xa65b4226400e,0x1241ade25002c,0x80c08f29c46,0x12458c2263c0a,0x414006f32490,0xc5701ab38990,0x645a40153c4c],[0xca74998f1410e6916102903c0417,0x41ee6b16a4a027314831012441503]),
(0x1f81e0383e03e01c0703f3f0e38000,[0x430c18e201a6,0x43804c56808e,0x1cb6b0434802a,0x203088c57008d,0x18d5b8410246a,0xa48182201c6f,0x1cd132034802b,0x1a21856c81dc4,0x221b56c225d0],[0x41c62ade83a9241b041034944040f,0x414732dc523d0313521031078044b,0x41e83906a4b1662b44103894c0c0f,0x41c62a92d5a0e2080837b0cf0b101]),
(0x30f1f30066001c0383e1f67ce00000,[0xe5310436002d,0x1c601d8d12963],[]),
(0x19990f8083c43d19a67c000061b300,[0x12a088c520203,0x1a972206600a7,0xee6a0c55a40c,0xe84b0ce23403,0x1cd380a66410b,0xc50410e525a2,0x418292578cc0,0xa60410e0b522,0x1602314f3b468,0xc50c0ee53522,0x1400bcb023443],[0x414941cc41adc113c056b106c0155,0x316d23cee828a310408498cd40171,0x41ed72d8731483104085252382901,0x41ee6b16a49cc520c41021254a900,0x3170535e83840520c4e324628a901]),
(0x19990f8083cc3119e60c003061b300,[0x1075b0046a46e,0x12d71988800e5,0x1cd400a6640eb,0xe85b0ae1a5a4,0xa60410e53522,0x10c3ad246806e,0xe84b88c2ac06,0xc53b52e14101,0xe8525a51b8cc,0x41502057b4c3],[0x41ed72d8831483104074a923814c1,0x3a0b5358941cc520c4103c9507c00]),
(0xf31730007e07cc000e0767cec6000,[0x430b1e530087,0x43604c720205,0x16a431ae29cc4,0x16a6b8e64b008,0x181188f02b8c4,0x430b0e628204,0xe60c14e13583,0x14b70109391ac,0xc70416e131a3,0x2c198a482847,0x4380586010ef,0xe534e64c168,0x1863b8415920a,0x16a7312431507],[0x396f831a8290e6080624a8be80a61,0x41ed720e662ca4188205252342881,0x3a0d5b1493150720c4103ccf0a860,0x3e0b620e67346229020525254a881]),
(0x8a60c0644f010cc189f8f40e000cc0,[0x64141283b420,0xa61b12d02c87,0xcd6140b1a544,0x221a0f04b880,0xc54b5e022963],[]),
(0x8c07c041980780aa3191403265de00,[0x226b064501cb,0x4d6040b2154e,0x6c7350412a01,0x1c3201a141449,0x1407ad060b0e2,0x1cd18a042b001,0x416916a73d83],[]),
(0xb8600e6703070101a07f000061bfc0,[0xe84b20430065,0x1c38254240027,0x1508837b60e,0x12b3b0c51b504,0x1862ad28680ef],[0x3d2e829a73040520c485b059c090d]),
(0x840fc001980790ac3191803261ed00,[0x6523dc248027,0x109190c7741e0,0xe9790c804065,0xd0adc55404c,0xd28a0e5b081],[0x39e481d63324ac42841035038400f,0x396011c686b0a1311497c07d8404d,0x394610ce869581011697c07d8408d,0x396011c682b1a1311497c0810410d]),
(0x17311f0007c87c33cce00070ec6000,[0x620aa07200c5,0x128530e62b5c4,0x1287296439586,0x109530ee2b404,0x43004853a9e6,0x10973547580cc,0x1096b8c75a80c,0x2250d853bc86,0x12c5a0a46a80e,0x2200cc72aa04],[0x29ee4ad9069862290203a0ae80299,0x38c72a48a43c6c12c206c0a3c02a9,0x3d4b63930698a4188203a0ae802e1,0x412e6b16a20cc779441020b0003a8,0x41ed72d88398a41882052523c2a01,0x41ee6b16a4a0a4188203992502a81]),
(0x13990f8083c43d19a67c000061b300,[0x1883ad246806e,0x1c83b526580ac,0xe85b0ae225a3,0x1076b86c32565,0x20508a61a604,0xe873526600ab,0xd339503aca8,0x18b380646bd0e,0x150864325e5,0x1601b14f43487,0x1074b88c32c05,0x10762d246806e,0xa1406f2ac26],[0x41ee6b16a4a0e31040629124c014d,0x112812c7079dc0504ad3311b40155,0x3e0c5b9aa4a0e100c4629124c0171,0x31cb240e9404057994313501401d4,0x35253218470c4a79d610411ac02d4,0x41ee6b1665212520c4101d2501640,0x41ed72d8941cc520c4102923c16c0,0x356c72928794831041031c2602901,0x314d72d2681d031040f2142582941,0x31ed82d4940c4731481038c8cdc00,0x3d8b5360940c4521cc1038c8cf400]),
(0x181e6618f0cacd884600c2c19e0000,[0x222196c02065,0x4141ca96014b,0x4162cc441467,0x224192500d4c],[]),
(0x8417c001980690ac3111403263ec20,[0x20f30ce90150b,0x1cf28c890a002,0x16413da551c20,0x8b135e501c2a,0xac1346b0402e,0xac58da133850,0x6d730a202c30,0x8b795413b449,0x41235ea2ac0e],[]),
(0x8187c021b018a29800703c46140ee6,[0x16a28de782006,0x8532dd078d2a,0x1a41312e44020,0xb0199ae5a40a,0xa4341ea70169,0x416b12e39008,0x166541e41a405,0x606b0b0429c7,0x1076002253da3,0xcb2c1e91900a,0xa459809539f0,0xa3ad837c105,0x2002b9434b0cd],[0x1824688aa5a5c883c0c19ce740a29,0x30c041da4089255b94383ca244229,0x41ee6b16a4a0e6290610092588a08,0x2d446b0a0425c683ce3104ed08a09,0x31054bccb7106d389410409788a28,0x144882d2c50ce673da10110348a88,0x2dcf63603124a441d410182d8a228,0x25d06a9eb398a418901030504aa08])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_27 : OK 16 L17.flatten (d16_2_27.map (fun x => x.1)) := bat_ok (by decide) d16_2_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_28 : List (ℕ × List ℕ × List ℕ) := [
(0x9089884108c8d111c9900c04f822c0,[0x223a9a41c00f,0x41490c38280d,0xc0488b01a961,0x41810ca68c09,0x1286b20e0148b],[]),
(0x8187c021b018a29800f03446940ee0,[0x8d1258e44020,0x1495990f28090,0x1a37018229c30,0x120710a60be02,0x223b5e862403,0x8743d825002b,0xa432dc97c00a,0x16a03e06390a8,0x36b0b0129c7,0x18d101c33c028,0x41681071bd8e],[0x2d446b0a0325c883ce3104d902129]),
(0x840fc041980780aa3191003265de00,[0x14e20d8d00828,0x226916c1814e,0x14510d6009daf,0x2268c0523dca,0x1c3010a143449,0x379509138e1,0x1ca20d8d48828],[0x41e071c2c1106b53525320d7c028d]),
(0x181e6680f0ca8d804401c2c19640c0,[0x415b12718104,0x1023840c4996a,0x41619634008a,0x849c412ad50],[]),
(0x81e1c8018c183207980c3c31863fc0,[0x1641c1e250029,0x83141eb72820,0x8312dd00242f,0x4171c836be08,0xe86802233dcc,0x203591a24b82a,0x901adc250029,0xe06a0a613d81,0x76a02233dcc,0x640c1eb4a84e,0xe06a0222bdc6,0x20458c0913941,0xa6600e853da9,0xd3b8cc12501,0x163810aa13d21,0x228396369c80,0x6482c0a13d21,0x101b9490b082,0x20f0ac833a845],[0x39eb530ed8212310405218b38284c,0x198a42cee83da101483124894424c,0x30c23a06b504098348573cc404415,0x3e064256773545204031305c44443,0x41c943d6c6948100c473287789403,0x35e4339854040938c4a5c11b09411,0x41ca43d6c6840520c47324c7c9500,0x19698358f5040740c452390749510,0x20ca3bdab6040523923140af4a904,0x410b7b1aa49cc100c45238cb4b003,0x35ec3394980c4521d0102d0b0b104]),
(0x8361c201e01832078e0330f981b300,[0xa6435e260029,0xc56b92708182,0xcd7140162047,0xa60a1cd7b040,0xcd2a0ec10121,0x22780a85b4c4,0x417008333e05,0xe2b587140c1,0xc54340c11d21],[]),
(0x81e1c0098c183285181c030185b2c6,[0x224b9704008d,0x1641255000c2f,0x43241ea70169,0x900adc900c4a,0x1e11016a410c9,0x1495886403e01],[0x30c041ca123c491b5cb5407bc0583]),
(0x81e1c0098c183285181c0301a53685,[0x6b0a9242be00,0x434c1eb0288e,0x1648292313c20,0x69090e05bdd0,0x12a590a313c30],[0x30c03a0a1209e34b56e5407b80545]),
(0x8187c00180c8e08a149c02331a00f8,[0x18f1196a41020,0x2262d0703daa,0x227a9065b060,0xc970c8503e08],[]),
(0x81a3c0018c183685181c0301853685,[0x12a22c23801e2,0x1647a54304022,0x90bdc8208e3,0x1630a924041e5],[0x190e6952f8302b508603907c84145]),
(0x80f9c001931e02a1860333cf80001e,[0x16913e0802827,0xc569d8408062,0x414add078107,0xa679c021b424,0x224bdc03990b],[]),
(0x81e1c0118c183286181c0300a5168d,[0x811c1eb72920,0x13a4af72c6d,0x90b97068867,0x14059a022b08f,0xc688a672910,0x814c1eb72862,0xc04144c3a9af,0x148dae59e0f,0x1495c1e310024,0x10169c092bdcc,0xf3148a38d68],[0x148f5260740c4e68161330f649501]),
(0x81e1c0118c183286083c0301a53685,[0x2869c092bdcc,0x1495c1e310480,0xa93986f6ac28,0x1896b80111e08,0x2e040ed1a584,0xb7a906208a3,0x180688a68290e,0x20724836be07,0x11a4a7235ee,0xc04144c7a9ab,0x1611a92403e05],[]),
(0x81e1c0118c183286183c0111853685,[0x107684c573d80,0x12c688e8019d0,0xe86982503d89,0xc16150703daa,0x12579c085b4c3,0x12c6b8c780102,0x107604c573da0],[]),
(0x81e1c0118c183286083c0311a53285,[0x1ac32027038a2,0x1a83b12e28806,0xc82818d588ef,0x1013b5e5700cc,0x2869cc573d89,0x2c680c5828ee,0x48254373d62,0x9741021ada4,0x1607a906208a3,0x10229c11306b,0x101395cc7a9a6,0x101399cd2898f,0xc02a14b389ec],[0x30c041ca123c491b5ca82c7bc0855,0x15cf52e08181863a4246889b80a15,0x25026802519c905a9ee330d740a29,0x30c03a0a123c491b5ca82c7b81055,0x40e6152f80daa588c722080c2845,0x2dc3789a7025462c024430d782849,0xc0509daa63c46591c98208c83045,0x10d2a4443982a7c16e1b0d304069,0x3963395a663d0920820828b808a11,0x3963395a663d0448820828b8c8a21,0x9476b10f805c53100b48ce889015,0x190e6952f80d8a5882021c7f09811,0x190e6952f80d8b5082021c7dc9821]),
(0x786661b0ce0fd80618303079e0000,[0x8628c2278190,0x4162c86400a7,0x64088cc480aa],[]),
(0x81e1c0118c183286083c0111a53685,[0xa07a8e13306b,0x1a861c4e32405,0xe0095cd7a183,0x201a9d02b08f,0xc02a14b609ed,0x180684c5828ee,0x29181d03b48f,0x12041d6f68cce,0x18d400e5104ce,0x458c504b94f,0x1253986f42c2d,0x10229c15b062,0xa033d875850a,0x10d31c4963805,0xa22c23115f0,0xb33c492910a,0x2000b9446086d,0x18069825428e2],[0x12d3a9e4440c15b04570d1cc21c4,0x29a533ce382c04605c8488dc421c8,0x35ee0402248d443b1062ad1103144,0x1c6d314482240f52e0c0b8d9c4168,0x14804b910789836996a384f1841c4,0x1020499683b5cc2c06253ce9441c8,0x4044b10b519c568a0f38ce5c6144,0x3e0a29964405c768c404b0db46188,0x25c05a887309a16160f1a07d061c0,0x29af4080e1ac303a4a4330d289122]),
(0x81e1c0118c183286981c1301853685,[0x640c1eb0292e,0x1240add078860,0x224c10d599c4,0x1300b96468860,0x1a0622023a5c6,0x163780812c12a,0x891add00082f,0x16e80449221a3,0x2041adc90082a,0x180688a672910],[0x14893ad4f82183119a103916c2145,0x14e65200b48824831af70ce3c2189,0x21805a4ee2bd43134c124095c4189,0x21805a5ae2bd4311cc12409644581,0x3dc00c0663a1656094d4907389501,0x2dc81bdac82829288e4018e24b101]),
(0x8199c10183180e818a1c01c2704c1e,[0x1ac21cc82b860,0x833214b63c0d,0xcd6220e22403,0x83435e73140c,0x646150703daa],[0x18206890f81dc44b06552cd740855,0x100a3396141ca24b5837c0df41055]),
(0x8199c081b0088e818591ca0271c01e,[0x6469c0943cac,0x64638e5325a0,0x8d61dc502468,0x56b97020923,0x8349dc57b1a0,0x643b125039a8],[0x8171d48488cb2b5837c0dd80155]),
(0x81b1c10186181a82981c1380d019a9,[0x1816b8a8800e6,0x10d298ec03881,0x10d618e570480,0xe9700281bda2,0x1cd0a2064b007,0x14022d86140af,0x1c03a58d14103],[0x35c93a165329f020c410304c010d1,0x15c05a9ac4260f188e609096440d1,0x4492be046998a020eb70cf8041c1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_28 : OK 16 L17.flatten (d16_2_28.map (fun x => x.1)) := bat_ok (by decide) d16_2_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_29 : List (ℕ × List ℕ × List ℕ) := [
(0x81e1c0118c083686183c0301853685,[0x149241e11006b,0x291b9e0220f0,0x2d3b12e2c100,0x12579d6043461,0xd608a682d0e,0xce4a20d0b047,0x12a82c2313c04,0x12022dc27b603,0x220410e2258a],[0x2dca4a0c029c23811af6087e82145,0x106a3a5c663d020b4a05c0a142189,0x20ea10d602a5cc69a0f090ee421c1,0xc81541c84ac46015877b41e84189,0x1cc153122034ab20e0f720a6c41c1]),
(0x81e1c0118c083686183c03018536c4,[0x1614c1e302882,0x291b9e722010,0x12c105ae01e08,0x1a1708e88192c,0x628102953dcb,0x1894342e3c046],[0x2dca290201b0cd3a60f1209382183]),
(0x81e1c0118c083686183c0111853685,[0x1896a202301c7,0x10d619c22a407,0xa93bda61ad00,0x50bd871990a,0x11a9d02b08f,0x44c1e370562,0x1a861c4e32405,0x12c6b8c8008f0,0x912d0683da4,0x200229c15b062,0xa07a8e13306b,0x18041825128ed,0x1ed4a1663944e,0x107031e56982e,0x291b9e702090,0xa590a3105f0,0x86b0a7704c2,0x7415c130d8d,0x2b1be092988a,0x72a061639e6,0x107281ac0b8cf,0x533d88584ea],[0x44081d4942c866bc65638f6401aa,0x1223ac6d511e50b9106191241544,0x2c88694e08194e48c417b0ec0214c,0xc3584ee411e2628b04b4dfc21c8,0x29684b8850358609de21c10f43144,0x6e619683a4817c04d514e444168,0xc043310b525c568a0f384e4c418a,0x82022e097358550ce67a0a5c41a2,0xc402b9107a5866916a384ed841a8,0x20e031483131a972e0f0a8ea041c8,0x813b90a5b58230df0494dd84522,0x1ccf629d002da520c414a0b1c4560,0x4043310b525c568a0f38ce586144,0x41e06b963124cc29107504e886188,0x25c05a847315a460e0f0a07ec61c0,0x1cb391091960a0b1af3090fca144,0x5cb4152321a0a031af388d08b140]),
(0x81e1c0118c083686083c0311a53285,[0x10d3b12e28806,0xc561d416bc08,0xeb2bda81a4c0,0x16e488706b088,0x102394113069,0x16c688a682900,0x1a04312e34047,0x1611a8e5219f0,0xa63b1e16a808,0x10d61c4e2a406,0x602052e51e0f,0x160124c883da4,0x1cb824026a083,0xa00bd871a0ca,0x579861428eb],[0xcb81d4940c2473ca2634e7c04aa,0x13059d88310af0b9a21a91241514,0x41e16b0c20154458d2e41c7ec1590,0x82922dc08154d60ce67a0ab41622,0x25c85a8c01118568e0f09c7ec1630,0x26051bce46ad011380c518e584494,0x1ccf629d00356520c414a0a8044a2,0x144c70548490e383c065b4e7c44a8,0x1ccf629d00356520c414a0ab44590,0x20cf51dcd094901312302d1009414,0x18a120ed205eb1b930298e589422,0x34430958643ce45b8098291249610]),
(0x8199c10183084e818a1c03c2700c1e,[0xa821ccc7b860,0x646b16602907,0x861b168281aa,0x5629d0188c4,0x8342d86029af],[]),
(0x81e1c0198c183286181c030181968c,[0x438102b0292e,0x818254b00c4e,0x22801cd5212b,0x43590305392f,0x12c408ee0c1a0,0x1cd431223c020],[0x10d2a4443982a7c16e60cd300583]),
(0x841dc0099807a0a831110052c35a09,[0x2268d8b70145,0x20a3040c3b50b,0xb385ea80cc5],[0x396011c682b1a13292f8108100e21]),
(0x81e1c0198c183286181c0300a5168c,[0x1c28258d22020,0x2e8258d19c40,0x201009cd5a58a,0x2869c4963dc5],[0x31687352f81cc520c410285c88503]),
(0x81b9c00183088c89961d02c071801e,[0xa823da702466,0x8379cc85b0a0,0x1a6030a472070,0x20141ea4996e],[]),
(0x81e1c0098c183286181c0311a53285,[0x18d32027038a2,0x62241ea70169,0x476a00673d89,0x2f58cc521d40,0x11a9d02b08b,0x4322dc97820a,0xe2401ae3258f,0x160190aa83c29],[]),
(0x81e1c0098c183286181c0111a53685,[0x438100953dcb,0x12a590c2801e3,0xa9780c85b4e3,0xe2419cc781a9,0x3585e581d44,0xc684c5728f0,0x53982c7a9a8,0x164541e21a401,0xed62026024ae,0x201a9d02b08b,0x140596017b066,0x10d619c23a405],[0x82022e097358550ce643ca5c1522,0x2500291e20a8f030d8d5b86fc4522,0x41e05a82731123409ac2b8798610a,0xc0f09d6a309b02912c4387986182,0x102011cac30d304356e53ca108522,0x40012b0473356450d2e43ca109122,0x14018248b70ce24358653ca5c9502,0x4008788a408d895a8ed3386fcb102]),
(0x81e1c0198c183286181c0311a5b284,[0x1218396468860,0x1415c0c21b004,0x204588614b940,0x20408c4b0254e,0x1211397000c8d,0x808254b1bc4e,0x20458c4103949,0x10d3b12e30805],[0x1cc153122034ab20e0f438a6c1423,0x1dc06a82b1a4a8209f03305248a03,0x943731660152441e0f0b45009403,0x114b105070358e2a5f01985e0a00b]),
(0x81e1c0098c183286183c0111853685,[0x189688e8838c0,0x62810095bdca,0xe82b5e662401,0x1ac0a20e38805,0xe2419cd0258f,0x12c6b8c881c40,0x64041eb72921,0x83041eb0a54e,0x41030904394d,0x14b03e0428866,0x1ac08105718f0,0x1ac401c1340e5,0xe8680c50bd8e,0xe8015c13358f],[0x813b90a5b58230df02a4dd81522,0x10026b06f81dc12a14b324dd8218a,0x2500291e20a8f030d8d72c6fc41a2,0x31a0399e20a8b020d2872c7046182,0x35905146941cc073c4122c7049122,0x213051c6c6948073c4132c6fcb102]),
(0x81e0c0098c583286181c0311a53285,[0x20f5886953880,0x4323e0b0292e,0x20f48c4b72880,0x202a9ac1c0cb,0xd3b12e0c105,0x22829ac2180b,0x8382dc90bc0a,0x8699c23bd85,0x1c903da8208e3,0x531d4168d88,0x1497b96444062],[0xc0f09d6a309b02912c72079841a2,0x3106088603c0892b56e7a89d044a2,0x31a0399e20a8b020d285b87044522,0xc8f3aa084acc1130057345a84582,0x41e85b92d61cc520c41028658620a]),
(0x81b9c0018308cc89961c02c071801e,[0xc57a90408062,0x6479cc85b0a0,0x1e5018640a902,0x8333d802ad0a,0x8362d0753da0],[]),
(0x3666c1913e83c38461400c9803300,[0x22320e902caa,0x4132548030a7,0xec12c040c069,0x14b130030c088],[]),
(0x81c3c0118c183286981c13018532c4,[0x10149c4d799c0,0x62225500816e,0x291396440c0d,0x10d71c410192c,0x474058d7b8c9],[0x3963395a663d0920820540b800583,0x106e61de50b4c05a909140fec1503,0x250b31d83229cd0960f100d00210b]),
(0x81c3c0118c182686181c03018532c6,[0xe20b8cc03509,0x189708e883420,0x107031e6704ad,0x610254f3916e,0x1203b9e169103,0x400b16a740c8,0x533da750d0b],[0x9476b10f805c53100b1a4e880583,0x1d305a062098af039a4530d5c2183])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_29 : OK 16 L17.flatten (d16_2_29.map (fun x => x.1)) := bat_ok (by decide) d16_2_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_30 : List (ℕ × List ℕ × List ℕ) := [
(0x81e1c0118c183284981c022185b2c6,[0x490b9644020d,0x61241ea70169,0x2533da85a40a,0x533d8750d0b,0x614c1e472960,0x10d619c238405,0xce6a2013a44c,0x208096a6988e,0x14b03e0430465],[0x34662258a740a83880b0bcb802189,0x30c33a1ab740a92080a0bcb744189,0x30c13a08b740691340a2bcaac4581,0x35807102942cca289e780c68c6109,0x154d189280bd663b00483867c6181,0x1dee4416a008642b0266a496c9501]),
(0x8037c101861b02e000f031437c1c20,[0x22690654bd80,0x603b95013101,0x123139e70202d,0x1897340231030,0x12a42c0679207,0x221b1e56900e],[]),
(0x801fc10180db02e00391c231f1f0c0,[0xa921dae0406f,0x642a58d785c7,0x1a41b12e080a2,0x83634e5125c1,0x1272b9e480068,0x1a41b125101c1,0xa74b9e480068,0xae234e964060,0xa7725481be04,0x1277156823e03,0x12e3941023503,0x64694404bd8e,0xa32258e3a1af,0x642b9e76852c,0x832a58d781c7,0x1c58258d38c08,0x18d200ae0c062,0x83780a9134e1],[0x30853c1e972daa30c410209f0b110,0x2dc74bdac8208530403128e90b120,0x1c855bd2d7414c30c41021158b810]),
(0x81e3c0118c583284981c0301853286,[0x28335e7024a2,0xa60bda75010b,0x615bd2029c8a,0x474340e32581,0x14058cc5231f0],[0x8043990a5b58e28df00a4dac1503]),
(0x80d9c40183180e818a1608ca01cf1e,[0x105740226a92c,0xae4c0ed0b002,0x105839426802c,0x109702016ac46,0x222a54f72c10,0x9714c713da1,0x2282ca953dc8,0x128a0952dcf,0xc021d6f6a46c,0x82316a6c066,0x1c0494cd830e2,0x602194b621e7,0x16a400221be04,0xed018ae1b124,0x64331e06a8e8,0x640194b3a1ed],[0x2dcf20cc7029222c02d620b2c20a5,0x2dcf4a085028620c0ed618bec2885,0x30ca3a0622be092040d5b8c2028a1,0x2dcf42485028620c0ed618bf03085,0x21a58098a20cce4840f3acb6c30a1,0x29cb4240123e0228ced618c049085]),
(0x81b1c101b0180e8182918a00f1d0f8,[0x12a10d6f81c20,0x64694093bdcc,0xc3839426002d,0xc9702016ac44,0x83914b299ec,0xc698e88288e,0x22041eb72546,0x1631292f81c20,0x1003914b619ed,0x1607a888118e1,0xee1a585091b0],[0x4032ace9728886b0c283ca141145,0x25002918209a0b51da37b86f44145,0x39ea811096b163398a10088904154,0x3e0b190e2499ae515010304fc6114,0x40432ace9728886b0c103ca449144]),
(0x8037c101861b02c2007073837a0c20,[0x674bdc258028,0x411b5e571009,0xed00a0e23121,0x77a54b14101,0x6c6b8a230030],[]),
(0x8037c10180db02c20311423373e020,[0xa4634ee0a402,0x642b5e270029,0x1833340e09602,0x41029ac5988f,0xc6988172850,0x20802dc950ce6,0x1128a4331eb,0x604b97069905,0xe04254f71170,0xe34240f71570,0x140598f013101,0x20f42dc950ce6,0x80795423b029],[0x2d2250a3c1c26196f194d7010a5,0x41ee6b128314831040a59c7d01115,0x20ea299621c0807242c6bcea04095,0x1cc3628897160f1040b6a0b784115,0x3dc032c2348988215503b4f0c9025]),
(0x8079c40183180e818e1708ce060cde,[0x1a62b127181c4,0x228254b3bd0e,0xc569c834bd8e,0x1c78258d098a2,0x2282ce943dca,0x415c1e951c08,0xc56b12e180e4,0x127704c583da2,0xc53b5e06112e,0x18d700a6810e8,0xee4c0cd13001,0x418012753dc8,0xc569c804bd8e,0x10120ee5b02a,0x1a62b12e200e3,0xd730a6410f0,0xa66b127201c3,0xc568ce963dc4,0x16a4002223e03,0x228292743dcb,0xd330643a0ae,0xc5680e923dc3,0x18096a4bd07,0x1ac280ee1c0c4,0x410254b741e7],[0x41e373504288e9604065a8eb40a51,0x3e04624e62886d7040852cf082891,0x1dcf5aa041984d604092a09e42a11,0x1c491ba0679544604085b4ca84151,0x212c53a0b78da101cc5208c584170,0xca85b0cd710e10244a7c11a09105,0x1a0b6b1c921d431150103d1b09504,0x41ee6b16a4a0e31040629126ca841,0x2cc963a0879d4101483134ca0b140,0x3cc97358859d4520403140910b840,0x382f52e096b10521cc3101210b880]),
(0x8361c201e0183207860330f999b300,[0xcd2a1c260029,0x1641c1e250027,0x645c1e23802a,0xc56a00263c29,0x8b80c0a13ce1,0x1a64140c0b922,0x835c0070b942,0xc54340c0b922,0x8382c0a13ce1,0xa66a00913d81],[0x29a662de74412520c410387944483,0x3ccd821495b0e520c41038794b003]),
(0x8037c10180db02a203114232f1e020,[0x642b5e270029,0x20f41ccb70d49,0x349dae5960f,0x14358041399f0,0x5690224bd8e],[]),
(0x8037c10180db028203114232f3e020,[0x806150713dc1,0x2043b12e53500,0x1603286283c28,0x10724c342da7,0x60699300adc2,0x22018ad5b06a],[0x1824688aa5a1e060cee4c0e740859,0x390d601453860922c4f30cdc40a49,0x1d4d62c08740244944f30cdd00a89]),
(0x81e1c0118c082686183c02318532c6,[0x1a1608e8838ca,0x2d608e670110,0x1a049e0e2b068,0x10c399c168805,0x1aa02d8619450,0xa1056463e06,0x801c1ea4856e,0x1af29d6340126,0xa5be0428466,0xc0604a813cea,0x10711814a843,0x12c68d075b8b0,0x1e0394264a903,0x100399cc785a5,0x1a1138c881c0c,0x400c0ca22d8e,0x105086463961,0x62bd875050b],[0x40a49cce5a1e5209b01b0b741432,0x29627246f834cc09ca80110f414a2,0x13059d88310af0b9a250d1241582,0x35e780089598aa4302e10cd081590,0x82022e09731aa28cc879ca5c1854,0x35e6800a858c8a3b04e4851101c22,0x15cf399900212a5b42410cb481c30,0xe463db0724a1199025a81e83844,0x144e5a9e849cd00308168d20cb804,0x18880dc5111670a5aa7981c8b840]),
(0x8199c18183180e81981c03c2780c1e,[0x833150d59d8a,0x8c198e8281aa,0x1841b545380c8,0x861950d5818a,0xa66408a72c0d,0x643300d29d0a,0xe06a08373d89,0x11254b3be0e,0x836b1663a8a8],[0x4492be046998a181075b8f800a15,0x352431e0562dcf50403120cd08a30]),
(0x81e1c0118c583286181c0220a5328d,[0x232a54b041e7,0x16f2a92301026,0x251acef51920,0x6f2a54b01027,0x6b7a921240a0,0x257ace953466],[]),
(0x81e1c0118c583286181c023185b286,[0x264144c7a9a0,0xa20b16a6c0c8,0xcc6944102907,0x1a8330023b825,0x11290683d84,0x453316a68028,0xb1be0428549,0x16a2002279a03,0x8b829230bc02,0x1140cc2354b,0x18d400223c0ce,0x1053b5e660520],[0x82c035cf3c12628d6452116c0a31,0x2dca4240661c23811af1147e81431]),
(0x8037c101861912e000703142fc1c20,[0x47a4a24342b,0x226008573da3,0x9410ef68566,0x1806b8a130c50,0x110018eb6a54e],[0x2502628e3740c55b5e10107b0110b,0x20a95b08d105ea838e0198b581189,0x360b53dc42990c49c2310097011a8,0x41e06b8c522d074b143104efc4189,0x304d705e0498854297019cdc84509])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_30 : OK 16 L17.flatten (d16_2_30.map (fun x => x.1)) := bat_ok (by decide) d16_2_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_31 : List (ℕ × List ℕ × List ℕ) := [
(0x8199c101b0084e818390ca0271f01e,[0xab1254f81c20,0x12079464138e1,0x5724221be04,0x836b12e39408,0x415a92f81406,0x120714411be04,0xad7312481c60,0x1c72a5840b470,0x1f0495611a847,0xa07a4640b8e2,0x743d835948a],[0x403430ea6ac89316027b87302115,0x214f5b1c669e09204031148cc211c,0x41ea7196c6a50720c410148cc4113,0x10603a90c6a42b309e58387304115,0x10623a90c6a5eb304058387584151,0x35cf399282c14c2040312cbd08150,0x3c43430ea6ac8931601038758a114]),
(0x81e1c0198c183286181c0220a5168c,[0xae3850d1a580,0x202a54b3c06d,0x18d138c809c10,0x1227003042da4,0x12c68507700b0,0x120196017b567],[0x82622ce8715aa60e0f0247e41151,0xc40716083a5866916a0bced81511]),
(0x80c7c4019808528c00f03e00ec50f8,[0x6d1312e3c020,0x14b221e629c10,0x9042dcd2a40a,0x12070c850be02,0x1ed30022224eb,0x58106943dca,0xf5a92530c87,0x4101dcc3346f,0xe0798615304b,0xa0490705a9cf,0x5229d078d0b,0x802c1eb72928,0x1896860e38d02,0x2002b9481b089,0x160521e6290f0,0x16a400853be06],[0x4083906e4c0ad1314f32cba410a9,0x18ea7a18d2156072603104ec81129,0x8ef521cd00e0162566290f141429,0x19e87418a21d255b46100897c14a8,0x2c4923ca3740cd6214101c73414d0,0x41c82bd4b6848331c4c0251cc1509,0x1cc1531e20208b1a5cd2c08341521,0x19e87418a11d255b48100c9781528,0x4045b1273206a13dcd2c07f03029,0x41e76b900104c51ac89628e703089,0x11e67418a114e35b521020ad030a8,0x18af51d8d7260820c4102c4c438a0,0x2c481c1a4794ce5312101ca4494c0,0x2460111c1418b0635e752d0f49501,0x10c97a97061503389c1034fe898c0]),
(0x81e1c0418c181a83111c0280a71789,[0x12c7340141607,0x2629d4b681ec,0xa73216f6240d,0x4180c095bdca,0x100699c438985,0xc90216f69447,0x12079c612b968,0x43041eb2254e,0x14b03e0328446],[0xcca088e062d0473e0d4946002145,0x3582214015a0c93a8707b88646105,0x4036b20732caa23c49720c086141,0x14816b10f838e2024ca58cd488511,0x10016b90a5b0463a46f814de48541,0x10a21c0ce7ad0101d2c534e709111,0x3c8a4858b101c7695061c0f2c9501]),
(0x8187c101b008528c00f03a431a0cf8,[0x905992d2b80a,0xd0515835b804,0x1642a92f31c10,0x1a36390280026,0x1a07258281c24,0x6d730a612201,0x902992e5340b,0x14030d6563e08,0x14d018eb8208c,0xa5bcc538c88,0x41021271b5ec,0x1001b1e151c46,0xc01c10a72d85,0x14922c272b5f0,0x2042adc93340a,0xb23cca3a0a9],[0x19e87418a124a75b4610109781468,0x41e07342b530a720c464a0e8014a1,0x39e43c18512c6d3250102903414e0,0x3e0e12da42b1235190101d1a01648,0x250238da522e0c339e10290341ca0,0x41e26b860424a722c26628fc03029,0x2c28694e0125c3241e6628fc09501,0x1905124647316d53e0101d1a09a20,0x3462714ea4260c599e10109789c20]),
(0x81b1c101b0581a8303118a10d361a9,[0x20522063b58b,0xd01a9c00b04b,0x1072b1e00a88d,0x521dcd7b128,0x38096a4bcce,0x14b0be0338808,0x18d2a1c009887,0x16a199e00a050,0x2a5a2063b06f,0xa7435e062424,0xe56902803d89,0x283a9ac798ab,0xe86048553da0,0x1465c1011b002,0x1638082a03cc9,0x1aa32d8181d03,0x2a59cd04306f,0x243a1ac798ab,0x1013954b699ec,0x415aa063b06f,0x14158d07331f0,0x205a8e8331f0,0x163504503a4cf,0x18b6a2013a8c5,0x13a14b619ed,0xd0500430b96c,0x1ac40085338e1,0x1103858d598aa,0xe54048d7a58b],[0x2c0a62062090a64c0ef7345f40835,0x300a0ace6190a813d307346001035,0x403430ea6ac892c04f71873014a1,0x1cc16284972c882b60303ca944055,0x30c13a08b7244a80cad03ca944415,0x40a620a4198eb4c04f7346008815,0x20030a48b6a8ec13cb07187308a41,0x4051a566521872404f7346189015,0xc012a4466a0876416f7285e89441,0x1c0a4a062090a66416f7345ec9821]),
(0x81e1c0418c181a82911c1280c71b41,[0xa141c097ada6,0xe80b5e671409,0x1a8619c428407,0x1897344041607,0x221a48e5a20f,0x57984a3b168,0x1725071bdb0],[0x25cf5a8d0031a52206209cbec1541,0x18e5580432314f405d06a49f42185,0x34a3204095990a7b8ec808e344185,0x25c05aa07334ac23c620a0a0041c1,0x36097a9c5120e102cc41b0b086105,0xd2800487514cc72c507b4ebc9501]),
(0x83c1c08198183207a21830c387f0c0,[0x415be0440066,0x109135e671c20,0x224256f68cce,0x41419cd5c12f,0x1066a5623bc2c,0xc96a00713d81,0x2243560740c9,0x12d419c260027,0x22419cd78d2b,0xc83a56f6840c],[]),
(0x8199c181b0180e818390cb0079b01e,[0xd0129c55b020,0x18d221c539860,0xc5740016a84c,0x836b12029dc8,0x836340e424a7,0x30119202adca,0x1c02c06d0a582,0x2202ca64aa0f,0x10305ae5a4a2,0x1a5730261a204,0x22580d04b94f,0x836a1272bc0c,0x1a36120e424a7,0x188014e353486],[0x2500291e209a0b728e36346fc00b5,0xd40291e60a2027312b3b46800295,0x15004ae06089e470d8a3b46fc0a15,0x29a662de70a209714831007940ab0]),
(0x8037c121861b02e0007033837a0c26,[0xac2354608c02,0x203321ae5a40a,0x203321ae5a58a,0x10b541e732403,0x203339686254d,0xb02316668d41,0x16c696060a864,0x66160322d4d,0x20688a44bd8e,0xe38192852dcc,0xca58c8543010,0x3341cd5258b,0x83a54b70df0,0xb030d0b6254d,0x1cd60070124c1,0x70700cc429a9,0x416808573d89,0x20170ce86292d,0x60839464a18d,0x22201ac3b8af,0x1101adc951c06,0x606c0a64ad8e,0x1c08258d38868,0xa06102253da6,0x41680a44bd8e,0x200724c33ada8,0x706a1864a9cb,0x80514ef3096c,0x60341cd4258b,0x650c854358b,0xc2b44133883,0x20f1adc931d0a,0x4094ef6284d,0xc11b54571190,0x412018d3b8af,0x64329b05b105],[0x14804b910799611b54c11cf180515,0x82f5920e48ce06b0ca2a07e80a15,0x416322845624e67b9a10211700a34,0x31221b9647a905341a101ca501434,0x8c953e0b71da540c81030fb81438,0x2562510ad7b06e440c101d0341514,0x1cc16284970c0822e0d2bcac04115,0x38666902b402057a54c11ccfc4291,0x30c23a0ab7346a8248103cc284514,0x2d232204569d8653e01038e308a28,0x3da9584051310351c868391cc8a41,0x20cf3a9ae1b122810a102d1148a48,0x320f10c85428ed33961024c209428,0x29a231c65491c85c1e1030f089828,0x2d4c425a531e02239e100c870a0e0]),
(0x81e1c0418c081683113c0290c71b41,[0x1a1610e8838ca,0x10c399c12900d,0xc079d4543161,0x2d610e68010e,0x1ed4946b41847,0x1402044363e06,0x1607946232547,0x1a01248e2a20b,0x1af5a4c5120e0,0xa06ad864a8e2,0x3141ea4856e,0x608082a73c89,0xc0621413bc85,0x7321650bdac,0xa5be0330445,0x180690a672910],[0x41e7735482312530460588e64109a,0x3147585e91c082434a0718d181192,0x2dc878d87328a149040834f74308a,0x314758de22c0c443520704e343182,0x2067a487415411b04b734f749540,0x164718283a5856a870788e649c40,0x1c55a1a239a041bd2c504e34b140,0x1c35a1a9392020bcac518d18b840]),
(0x81e1c0418c081683113c0290c69b81,[0x1af29d4b408c9,0xc5431e03a82d,0x1a1610a68010e,0xe56992b43c0c,0xa2044333e0c,0x1a16220e2a486,0x1a03a58e2c10b,0xb4be023a865,0xa74192f62c0d,0x608082a73c89,0x3541eb0a444,0x10d03127315c4,0xa07992752161],[0x3e09619680b9a711460510df4106a,0xca221cc1781105b92a6b0d481462,0xccf429b06092171d602910fc9510,0x16170c883a5a2628d0794f549c10]),
(0x80c7c40181d8528c0c1608388c50f8,[0x4161d436bc06,0x1652292f80c08,0x10352d8228030,0x4178cc75300b,0x1658292323c08,0x414316a68c06,0x9710e62bdb0,0xc7680224bd8e,0x147184ab121ec,0x1637a92514001,0x1282396568206],[0x1d658394c48cc27a1a1010b6c04a3,0x41e76b9002912c32d43104f5c04a9,0x2dca4244323e076b0c1014c201483,0x41e76b9001052c1ad46290e701489,0x214523da23b1691ba0101823028b0,0x3e084b0a4189ae3a96600513c8a81,0x2d476b1001052e1c1e6290e989481])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_31 : OK 16 L17.flatten (d16_2_31.map (fun x => x.1)) := bat_ok (by decide) d16_2_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_32 : List (ℕ × List ℕ × List ℕ) := [
(0x8079c019831b02e0061300f7878cc0,[0x1820b54470070,0x41229ac5c060,0x4152d8483468,0x412316a0406d,0x181135448146e,0x4a0ad8440070,0x418316a70d0d,0x2a588f01b104,0x22829ac58dc8,0x18268410229c3,0x418018d591c8,0x14942c2238e0f,0x226408372d4d,0x221a9ac4408b,0x1ac7002229206,0x168041e712921,0x168541e70a402,0x200139686242d,0xc1b4a60b882,0x1f05a0413b949],[0x2d817a12a6ba0311487300b90460c,0x2dc77a4d0621a520403128ee88a03,0x11888254f3adae28403118a348a10,0x40c771185425af5040312d1d08a50,0x292f698e872d83104052411e0a083]),
(0x81e1c0418c581a83111c0290a71b81,[0xa76a0264bd80,0x2629d4b601ed,0xe5335eb4242c,0xcc694800a907,0x60141eb72924,0x29580a7835e3,0x18d3a026010ae,0x28335e5200ec,0xa131d4b681ec,0xc509d4b601ed,0xea584c5831e3,0x101331e5228ed,0x62041eb72924,0xb7a5433c045,0xa131d4b6c1ec,0xc53b1e14296d],[0x18e5580432314f4060e4b49f40a15,0xda453c2b724c028a07430e8c102d,0x1cc1191824a9e8041ae594fd08a11,0x3ce829804585ae628434c0e489811,0x3da8399891c1642a841038f109841]),
(0x81e1c0418d180e81911c02c0858ec6,[0xa331d4b601ed,0x68618e553da4,0x68331e5680e4,0x20141eb72544,0x18369a003a885,0xe56a0664bd80,0xa240c312d81,0x208711226002d,0xc33940f6296d,0x10b4bda7098a2,0xb53e012a443,0xcc694803a903],[0x3cc3081a46410e3ad49114cf828c1,0x58f291281b4063adca80863c40b1,0x4a43b54942e03031cf308da840e1,0x4ea42d8e6c126291e310050c40f0]),
(0x81e1c0418c581a83111c0290a69b81,[0x1e5599270a00a,0x265148c7b40b,0x14b0be0330805,0x1ec2ad07088ca,0x186694813a808,0x11069c8e28989,0x21a48e7a20b,0x7424c573da2,0x1270216f708ad,0x700082a72c89,0x1c043449640e4,0xd610e8099d0,0x14058cc1811e2,0x16053e032a441,0x800b0703394d,0x1003a58d795c2,0x12079c6243965,0xd6220e32487,0x1af599251a0e1,0x10b7944930cea,0x869c8e48985,0xd3b12e34105,0x10069c8e28986,0x1a03a186490ae,0x16a7844334005,0x38082a4bd6e,0xe90216f7144d,0x62041eb72924,0xe04a16f698ae,0x1604be0328447,0xc090ad820ca,0xc235414160e,0x62041eb72544,0x608082b73d44,0x1a0638a8824e4,0xa2044333e0c,0xcc2b54139008,0x20329a42c18b,0xa0799275b501,0x66050523daa,0x700082a4916e,0x20829ac1948b,0x1003b44e61126,0x180310e80b9aa,0xf2ad073092a,0xaf32d0752401,0xf12d071992a],[0x41ee6b16a4a0e62906208125c02aa,0x2dc433c206886a4a2072b0d90102d,0x44502c67499e4641ca6a0dc41115,0x1dcf4a07002961119a5610ba81431,0x1dcf4a07002961119a5610ba01511,0x12d3a9e441a0b0b9821951cc40aa,0x29a533ce38016c225c1120dc440ac,0x1ca410c01419e95360b730d904194,0x110c32602395ca1bd600b4d844229,0x296910608031a33bcc5238d34422a,0x41e76b90a5a583104c5010f50428a,0x34c918a0b0bd48030e5238f5c42a2,0x158f52e0332502081a7710ba042a8,0x158f52e0332502081a7710ba842b0,0x2c2b8507992351d64434d844511,0x14896351078827180ca5b8d348511,0x86d3408f71d415a1804951cc9111,0x14897a97060c40404ed338f5c9411,0x14074b1480b5c21acd0790f509501,0x82e41d4b235853247078125c9510,0x11257ad0e00d811355031c88ca842]),
(0x81c3c0118c183686181c02318532c4,[0xa17986b38148,0x291bdc75a004,0x4561a0a42c0d,0xa13bd861a900,0xa133d8758d0a,0x41add050921,0xa01acef51930,0x206214673c47],[]),
(0x81c3c0118c182686181c02318532c6,[0x1883b42e30805,0x2506043396c,0xa049d6f4186d,0x1c56a588180f0,0x69041eb6948e,0x45331606c148,0x188399c12880d,0x253214b609e7,0xae69e034012c,0x45c0224b943,0x2033c4b41147,0xa586023308f,0x10191ae5892a,0x10c699c228407,0xce6220d0a447,0x1eb0292309486,0x8b029230c1e2],[0x34490941063c875b8c35211240a54,0x40012b04732daa20dc87a4a101854,0x106f08a0e42d4d614e60247d01a30,0x1ccf5320e4ada520c400a0a244270,0x3946581a1209837a0a981d06044b0,0x34862a607429e11896e030fb44590,0x20cf3a9ae094901312302d1048a14,0x260f0b00e2096d3286829d1108a30,0x342e032085106f298e24ad1cc9a10]),
(0x81e1c019b01832860673083187b300,[0x2c688a68010e,0x18d09a0e28048,0xad7198202029,0x41740cd20183,0xc54340163847,0x226960e40d86,0x1a113906830a3],[]),
(0x8139c101b0084e818390cb0079b01e,[0x1a049dc35b090,0x81b1e53a88d,0x83034ac4a1c7,0xb825423bc2d,0x413014b2be0e,0x41019302adca,0x4102caa819e9,0x64680e873d89,0x643818d7b909,0xa299e142c4c,0x65160163848,0x64381ac7b909,0x22582067b949,0xa740d462058f,0x105a4c23b82d,0x18968e0b704e4,0x149584ed78e02,0x743da35a48a,0xc234ae39868,0x20f584e810d49,0xc76a20b1a92c,0x603918d7b909,0x2012dd07992a,0x1600a92f31c50,0x1aa61cd01adc8,0x180734a482066,0xc74354b1c1ec,0x100614e433c6a,0x1103b16a199ed,0xe02212f62c6d,0x1a02312e3c068,0x1cb305a412470,0xa71b1e142844,0x22040a64a9cb,0x14d3b17019928,0x228354b720c9,0x1aa32d8809cb0,0x1091ac870b5ee,0x1405bcc239428,0xc415a353886,0x20861cca1acad,0x1ca0c0a313086,0x83401a72a58f],[0x14281ad2c51c0d1120673cfcc00b5,0x41ee6b16a4a0e62906208126004a5,0x1a0b6b1c92150778c410291b006e0,0x250101cad52c6c1120673cfcc0a15,0x35ee818e84a96c288241812600a45,0x41ee6b16a0a507314831012640ab0,0x35e4339855a4e8804031291b00ae0,0x19e46a0e95958e80c410291b00ea0,0x360b31d05225cc784031291b00ec0,0x1dcf5a9ac49a082882418126010a5,0x29cf41cd02b58b490620812601425,0x31ee341072ad4d488241812601485,0x41ee6b16a4a0e628c4101126814a0,0x35423adc520e0c784064a101814a1,0x41e47346b530a71192102101814a4,0x35cf399282c14c58403110bd014b0,0x1d2a6c18f718a820c4102d21c14e0,0x3101381a510d695120673cfcc1505,0x19cf6360a5a50728c41010bd015a0,0x41c443da5530e64840312d21c16a0,0x320b398a87b92d204031291b016c0,0x308f3a5a85b8c5804031291b01aa0,0x1c8e6950f51a0c48c4102d21c1ca0,0x41ee6b16a4a0e6290620812702015,0x304e3914b1a50d3160103cb5c2017,0x1c4e635091ad443040583cb5c201d,0x300e3894b0a50430e0d2bca742035,0x19ee6354b29d10490620812702105,0x34662258a720eb1160103cb5c2107,0x10666ace8729891040583cb5c210d,0x2d4c425a481dcf28c410188ac2113,0xc012a4466a0875320b7b85e82115,0x214c5bdc7811a9284031188ac211c,0x1c0e611090ad42334a383ca742815,0x31423ad2508c0d4120673cfcc3025,0x82622ce872989034a383ca743105,0x20ab8192d71d4c78403110bd034a0,0x2dcf3a2064b1aa290620812704015,0x29c24258d190eb3160103cb5c4017,0x21c252ce41b5893040583cb5c401d,0x21c052ce209189334a383ca744095,0x29cf41cd02b58b490620812704105,0x30c33a1ab7248a1160103cb5c4107,0x1cc36288972da81040583cb5c410d,0x358a71d6f8250428c410188ac4113,0x820220676a4a65320b7b85e84115,0x398a6910983d67284031188ac411c,0x1cc16284972c88034a383ca744145,0x29c042584088eb30e0d2bca744215,0x244a00d8d0ace54120673cfcc4245,0x144a181ac41d690920673cfcc4485,0x30c13a08b7244a00e0d2bca744505,0x34c182d89728e878c4520126446c0,0x29654b6067310778c41010bd054a0,0x34b07208f524eb60c410188ac6013,0x19aa42443014870b20b7b85e86015,0x38b06ace953c88604031188ac601c,0x3e0549d6d6390450c410188ac6103,0x1daa4a062090a60320b7b85e86105,0x26057910e63567504031188ac610c,0x342858d89100e55120673cfcc8145,0x19ee6354b29d10490620812608245,0x1e0b6352e7a0a620c410291b086c0,0x21cf52d8d2c0c7488241812608845,0x2dcf3a2064b1aa290620812608a05,0x21cf52d8d2c0c7484031112688a40,0x384a80dac22ce5784064a10188a41,0x1d426b203215cb799210210188a44,0x25ee541ac298e858403110bd08a50,0x348e3b20653d054840312d21c8a60,0x1c8f614ce5a1a980c410291b08aa0,0x21c4818ec515af48c4102d21c8ac0,0x41ee424c75b58a28c41010bd08b40,0x352a3a0a673d902040312d21c8e40,0x248f2b1c68350758c410291b09460,0x154963db0720e62040312d21c94a0,0x21e4718ac81d2d584031291b094c0,0x25cf52d8d340e808c452012649540,0x39e443527830a658c410291b09640,0x15704b98d798e8204031291b09860,0x2170725ac21cc5784031291b098a0,0x3970414c7231a978c410291b09a20,0x3149298e8741af20c4102d21c9a40,0x25702a0e67b58e20c410291b09c20,0x148f49d0d819cc584031291b09c40,0x10261258a720eb00e0d2bca74a105,0x354259ca94006c0920673cfcca805,0x30ab341a97a8e870403110bd0aa40,0x28264b1707b50771483101264b820,0x1d656a4d07a18a70c41010bd0ca40])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_32 : OK 16 L17.flatten (d16_2_32.map (fun x => x.1)) := bat_ok (by decide) d16_2_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_33 : List (ℕ × List ℕ × List ℕ) := [
(0x81e1c0198c183286181c0331e7b300,[0x1820b546800ae,0x16150a0428066,0x412b16a3c0cd,0xc56354242c27,0x76a0c54bd8e,0x1400aca61bc44,0x412a9ac1c0cb],[0x39485b52c80c473040523ccec8a03]),
(0x80d9c48183180e818a1609cc01cc1e,[0x10c2b54470070,0x8361d406bca6,0x6c23545020e6,0xad4300471c70,0x18d21d0533860,0xa88058d50dc2],[0x30a432e096a0ef70403128cd08a90]),
(0x81e1c0418c581a82911c0280c69b81,[0x411c1e92016a,0x411c1eb2292e,0x126404e57ada0,0xa73216f6240d,0x2c33540240a8,0x12c3b44e2c008,0x180238c811db0,0x4180d6923c0a,0x43041eb2254e,0x6431e56a8e4],[0x40a2191c753d2c32d000b4d701185,0x1dcf5a8700358111925410ad81511,0x2d4763503225c2080b0798fec4185,0x1cc362a09734ab23c41020c1c4191,0x86c338907952151d60434d548511,0x3e08624a41b5c6080ea5890f49111,0x8074b548231c532c70784e689501]),
(0x81e1c0498c181a83111c0280a71781,[0x12c3b401440ae,0x1ac238c881c01,0x2280c092396a,0xc10148c5b547,0xa73216f6240d,0x1491ac0179602,0x1263a16f008ad,0x62041eb72544],[0x29858004331d6d205e9438f402145,0x144f1840e42c87824cc534f8c3141,0x29a9104a403070721e659cba49111,0x14804b8d07b04d08d0b51cdb89501]),
(0x81e1c0498c181a83111c0290a71b81,[0x18d32027238a0,0xed2a02c4b8c0,0x18d38506710a0,0x1013b586490ae,0x2869c8c301c5,0xe811226a06c,0x6385e56296d,0x1a04312e240e6,0x18d38506810ae,0xa63b1e06a901,0xd7312721510,0x62041eb2292e,0x60141eb72924,0xd6220e2a486,0x1604be032a847,0x1607a9232c046],[0x41e07350b5244c19cc5204f2c0465,0x34a3204095990a7b987140e340a15,0xc80541884ac4609dc56bc244102d,0x2d4763503225c20820533cfec2845,0x10453bc2b7006a62606434b803045,0x396138c8663d09100ad828a6c8a11,0x11077314f805a5300434acec09411,0x394610d8123d28381a582c7f89811]),
(0x81e1c0618c180e81911c02c0858ec6,[0x18d38d06710a0,0x18628d0d010ea,0x68331a7538a4,0x1ac32067038a4,0x10b7a4c7080a2,0xa032da75246f,0xa240c312d81,0x1687a4c50b4e2,0x1604be012a847,0x68634a7700c4,0x20141eb72544,0x183201ae51e06,0x16053e0232425,0x47406c129a1],[0x21900944f69dc04994458cf1808a9,0x41e07350b5244c09cc520d00810a9,0x3c85081825c0ee6a92830cf2428c1,0xc4941a0a63d6d01dc509089840e1]),
(0x81e1c0218c180e81911c4280659ee0,[0x1a7415c33012c,0x1ae43123240e0,0x6f4ad07080a2,0x1a7615c332500,0xa869c061bd89,0x897002243e0d,0x6d4258e040e5,0x1074b5e571803,0x6d4b8a783101,0x62bd88590ea],[0x296918a080b1a43bdc5018d900195,0x90e21a0728d896bd610284c49114]),
(0x81e3c0118c083686183c0231853284,[0xc8285ac008ef,0xc53b1e16a900,0x18833427138a0,0x188385a6008ae,0x4561a0a6ac28,0x10c3b426008ae,0x2d32007638a2,0x728523639e8],[0x1dee4416a008642b0264b496c0855,0xd872c12e09162321aa03d1280a15,0x3dc00c0664a1656094d21c7380a31]),
(0x81c3c0118c083686183c02318532c4,[0x188334222b807,0xa04bda759903,0x18869c4e30405,0xa269a0b4280c,0x253bd861a900,0x8050c507b961,0x1022dc953462,0x10c399c02882d,0xa22c2f81862,0x1a06220e2a446,0xc0621416bc45,0xae69e0040d89,0x5799275350b,0x10c699c238405],[0x1dcf5a9ac484468100828d2600854,0x206e21989129ed01d702851800a30,0x24661110f740a7530205b51000a54,0x250f5320e22da730c4101496c0a70,0x41ee6b16a4a0e6290620812740e30,0xc82639ea5b4c901ca80c11601430,0x2c01614483a5c66920f50ce8014b0,0x106e3b0af834c05a909104fec1530,0x3c4360404435c649d4b8150f41590,0x2962038a41b4c783d096050081630,0x106f08a0e42d4d614e60248301a30,0x20ea1888b0a5cc69a0f014ed01c30,0x1cc162849734ab20e0f020a7441d0,0x1ccf5320e4ada520c41020b144270,0x11103040f135cc49d4b1950f444b0,0xc41495683b1c66920f028fbc4590,0x3e02030a41b4c75a909704fec5430,0x1cb21d283160a131af1851008854,0x304f585ae014903212351d0f88a14,0x1cb21d283160a131af1850f48a30,0x156e6114f33467408204c12608a50,0x304f581ae094903212351d1048e10,0x39202b20732daa20c417a0b149150,0x106c3b8aa5b4c083d091050089430,0x2445699881a9e401d707051809810,0x390068a041ad41614e67a48309830,0x38803b20942daa30c4179496c9850,0x20c351d2071604131af5850f49a10,0x2921331707a0ed290627012749c10]),
(0x8139c101b0180e898591ca0079801e,[0x6d23906030a9,0x836a1c6380ac,0xc97160220023,0x83698ec2810e],[]),
(0x8c19c0801b0780a1ae1530c3e00c00,[0x222b4e48006e,0x1e5184c702482,0xa00b60e1b044],[]),
(0x80b9c40183180e898c1508cc01cc1e,[0x1281160e0342b,0x1092b9613c04d,0x1a63b12e1c004,0xc569c644bd8e,0xaa5bd0408062,0x205721216ac40,0xc80308373550,0xc501c83735e9,0xd3b1261c1c4,0x2202dd07a12a,0x64029ac7a0cb,0x16053e011a444],[0x2d446b0a041c620a5c683ced01095,0xd48825825b8853040d3bc9d43091]),
(0x80f9c40183180ea1861708ce000cde,[0xc72b5e44806e,0xc5235e762460,0x1283b9622c02d,0xa621d8d7b860,0x1141eb72928,0xb4282223e03,0x14b4002223e03,0xcd29d8470069,0xa669c091bdc4,0x1a03312e240a3,0x22580e9539f0,0x1af19cc55a481,0x228016a73d09,0x16053e011a444],[0x41ee6b16a48c41020e629125810c5,0x308772d06815431040d4bd1541541,0x31cb2b5287c08100c463a90a430c1,0x1dc06a82b199892a0827c05244055,0x30a232c696a14778404838cb84151,0x39485b52c815e311cc1010cec4170,0x25c66a9eb3a18520c41040540444c,0x30a432e096a14778403138cd04550]),
(0x80c6c401a0d8628a0c14483c0c50f8,[0x1af38cc9101c1,0x6a5a1e228030,0x180429a221830,0x35a130134a1,0xf5a924098a2,0x8582dc943c0a],[0x1186441e3694ee50961024a2c4055,0x2de0814683284d225870b87904145,0x1dc25aa04199ac4950103c9e44407,0x146a241a879c416180972ccbc4415,0x1da062e0409869515027b86f84505])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_33 : OK 16 L17.flatten (d16_2_33.map (fun x => x.1)) := bat_ok (by decide) d16_2_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_34 : List (ℕ × List ℕ × List ℕ) := [
(0x80b9c40198180e898191ce0381cc1e,[0x225c0a94380a,0x14882d8609c02,0x6469d2533c0c,0x602158d49dcf,0x20588a9539f0,0x128716011ac4d,0xa67a4e40b46b,0xcc3b5481c004,0x83680e64bd8e,0x41582087b945,0x369d2433cac,0xa9700640bda2,0x112dc94160a,0xa9780221b964,0x418016a4bd0e,0x83381ac2b8cf,0x60694c473ce9,0xd238cc4c065,0x1ed58d2531027,0x1a033064838e8,0x1860354821e03,0xb0bd0a49c45,0x10a02d860c0e2,0x36912563dc6,0x1a02312e34067,0x224816f828ae,0x9714830bda2,0x1588a9839e8,0x414add02a00f,0x1588a9439ea,0xb128af41c30,0x22040a942dca,0x1604284133e07,0xc06354819e04,0x18669e081a804,0x16a400223be06,0x16053e0232427,0x64281ae7b127,0x8301d25335ec],[0x144882d2c534e32040673d03410d1,0x41ee6b16a4a0e6284041892781451,0x3dc4818ec5a1a550c4102521c14d0,0x314f4260722dc568c410188cc2093,0x39e281ca90346141166628f7c2885,0x90f62a04004e61b5692b89b42a05,0x3e084b0a4188c00b5c752d13c3085,0x2c468258a190e87040d2bca503091,0x39ea81d096958b204031188cc412c,0xc4f2a607405cd019845a8f7c4225,0xc4f2a607405ae019845a8f844245,0x19102912c081e219d4d72d13c4425,0x21e3825cb21ca2534c10311704454,0x1cc262a09721641b4a103ca504524,0x21e18254b31dcc68c452011e04660,0x1de88118a19841024ad5b89b44a05,0x320f58864334ae384084a88bc4a41,0x1d024b20b20cad519c103d0348524,0x1dcf5a9ac29a08490610092789504,0x348e3b206515e85840312521c9520,0x35e281ca90386141166628f84a805,0x15f0191623b98d321210288bcaa04,0x146f72e09509072040d331170b101,0x382f52e096b107314831011e0b880]),
(0x808fc4019818528c00703e00ec50f8,[0x164814ca4bd00,0x226346e32407,0x110dac79dc9,0x208229c0330ab,0xcc69e080a802,0x8b541e0424c5,0x1655106f82408,0xc061e0a12d01,0x661e086ad42,0xc33422838e8,0x978c850b962,0x1650292f81068,0xc5229a879e0b,0xc33bd825040b,0x667854713169],[0x29cb4240123c676b0d0114c0404e1,0x190e6952f8114b100e160c7c810a9,0x8ef429ae58c306100532500c1129,0x18ea0218d215614b84383ce704229,0xcea021ac089644b8a683cf5c4429,0x248058c273218a13dcd2c07d45029,0x39002342339965141ea624a148a21,0x312d2b907586007a84620ca889029,0x148c3b568725507982310058c90a8,0x35d04b1e329162518e10211a09128]),
(0x802bc101819b02e003118263d2e009,[0x701316a680c4,0x221a9a67818b,0x1c2640a431da0,0x411a8a05bd86,0x1ac28dc111804],[]),
(0x8c18c0801f0780a1be1530c1e00c00,[0x413940483469,0x640bca759840,0xb23da21b82a],[]),
(0x8139c101b0184e898590ca0079801e,[0x1267160218024,0x83430a66b807,0x57a42223963,0x2051040953966,0x415a54f800ae],[]),
(0x81e3c0118c583686181c0231853284,[0x16f5148332420,0x2f50cc521d60,0xa63b1e16a900,0xa17986a3b168,0x12178d07200ab],[0x3dc342ccc0c0023a4a46a8e240a31,0x212b11d412358e30de02c0e244055]),
(0x81b9c101b0084c898790ca0071801e,[0x642a127035e6,0x642a507035ee,0xa07a464138e1,0x7435e36248b],[]),
(0x80c6c401b818528c00703e00ec50f8,[0x1ec10cc772820,0x642a54b7820e,0x100329ac5c0e4,0x20522dc950c08,0x1ed101c931027,0x416b12e30c07,0x1a37002281d2c,0x663548110e1,0x12a1be0b090ae],[0x352622c6a3bc228018e41461c4215,0x1cc0532020a08b1a5cd2bcac84445,0x944339e758c20425856c0a684505,0x31a24aa041ade72a0c10387684544,0x35823387079d6a225010146906214]),
(0x80c6c401a0d8528c0c1608388c50f8,[0x20f2a54370164,0x642be0902dca,0x1ed31c89101c1,0x778cc24b02e,0x44c0cd5a1c5,0x1801354834027,0x20f2a54b1808e,0xd3312e140e8,0x414316a68c06],[0x40e1a8e62bd64136084b08b04145,0x820311e942d471b1a58387184505,0x3e036a88b6190e488a101c5a04544,0x41ec5a9a940cc7288810386846214]),
(0x8149c0418c180e81919c02c0678fc0,[0x10d619c328087,0x208634a7224ce,0xed615d042406,0xa73216f6a40c,0x1106b125200ee,0x18d410e5740c3,0xd00316569d44,0x10c334043b865,0x220292b241e3,0x70239426802c,0x22041eb2292e,0x6621432bc8d,0x32290613d81],[0x4483b86f8192b0148a6b1060a841]),
(0x81c9c0418c180e83911c4280658fc0,[0x701248e0342b,0x10d399c361005,0xc72a16f60c0d,0x1072b5e960c06,0x12078c223b968,0xc690a672910,0x1ed1ad07094c9],[0x25cf5a8d01b1a42a04101cc201544,0x3921634463a9eb01510190a982145,0x1cc1191824a9e8040ad72cfd02185,0x396138c8663d09101456c0a6c4185,0x1cc262a09734ab23c61020a5041c4]),
(0x8169c0418c180c83919c0280678ec0,[0xa661d4b43c0d,0xa8699233bc0c,0xa83b5e930c0c,0x201254b1c1ee,0x10d619c428c07,0x41041eb2254e],[0x354658468810af3b04e0251241115,0x1cc262a097348b2bc61020c284194]),
(0x8117c001b018a28a00707c06141ee0,[0x2240d8d038ef,0x23689203bdc8],[]),
(0x81c9c0418c081e81919c02c0658fc0,[0x10c3b46e29006,0xa73216f6a40c,0x1a029e094396c,0xc040caf228ec,0xa06ad864a8f0,0x180690a672910,0x1604c1e22a82d,0x8050e013384c,0x18831c832b80d,0xe5435e962c06,0x41040645a9c9,0xd638a722510,0x220292b241e3,0x532d8d7c0ea,0x6794685b0ea,0xb4be023a825,0xc310ad1c10a,0x41b9424402c,0xc029d4f60d6d,0xe02992f6a16c,0xe86992b23cac,0xea33d885a465,0x1a06220e32485,0xc0621436bc85,0xce621472146d,0x1a029e093396c,0x1003b0cd710a3,0x6d61c88299d0,0xf04b5e54316e],[0x41e60b8e3224485358b0150fc00ad,0x3e02515264306d591c101c83c0a38,0x3dc852c8610d8d2a60101c83c0e30,0x41ee6b16a4a0e62906208127c10a9,0x3dcd80d2a2150c5984101c73411a8,0x29cf3149019d0d62d2208127c1461,0x29ae62ccf120b01a48101c7341464,0xccf429b06092171c8b0150fc1541,0x25c85a8c2830ad23c6101cc4c1630,0x2470591e24158d519c101cc4c1a28,0xc074b1480b5c62ac4483cf9c20c5,0x3ce8298045b42e62a021a4ec02145,0x82e41d4b235853240383d25c21c1,0x2466591e7115ac541c1020c4421c4,0xc074b5480b1c62ac4483cfbc2845,0xc8c438f07a441534cb0150fc3089,0x20ef51a011248e0158b1b4eb03141,0x2182500a17912e340eb1b4eb03181,0x2189690a1818ef5396310107031c0,0x3c4482cca6a0ac1a5c101c7343460,0x44c71a083a48a015eb1b4eb04065,0x5e7700a86112a3404b1b4eb040a5,0x2dc129922031a83a88383d25c40c5,0x60b790a8618ed5392310107040e4,0x11077314f805a5301621a4ec04185,0xc41495683b9866a80483cfbc4191,0xc41495683b9a66280483cf9c41c1,0x1cc362a09734ab23c41020c4441c4,0x41840a9a33092871deb0150fc4461,0x288260d2f71510599a101c73450a8,0x11707180f3b425629021a4ec06045,0x1c4e611e9195ab540c1020c4460c4,0x3e0b2b144405ae300e21a4ec06181,0x25c25aa07334ac23c61020c4461c0,0x41ee6b16a4a0e6290610092808a10,0x386a815ac2082b301e849d14c8a11,0x3963395a6621e924041028b5c8a18,0x260f430865144d70d6101d1148a30,0x384c392061bd092b561028b5c8e10,0xa036a8c9730ab23d0101cc4c9430,0x190e6952f8306a5904101c83c9818,0x90e691e91958b51a0101cc4c9828,0x19f06b869588a86114101d1149a10,0x18506ac8f70d8a2a50101c83c9c10])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_34 : OK 16 L17.flatten (d16_2_34.map (fun x => x.1)) := bat_ok (by decide) d16_2_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_35 : List (ℕ × List ℕ × List ℕ) := [
(0x81c9c0418c181e83911c0280658fc0,[0xa37ad09300ea,0x701040e5112b,0x221a92b241e0,0x12a5be00104a3,0x607a44143967,0x10038dae3112f,0x203104045a9c9,0x180690a672910,0xc70216f68cac],[0x190e6952f8302a010e21ac8042145,0x3ce829804585ae62a021a4e482185,0x28c93bda5821825b8610110e021c4,0x394610d8123d283816d2c07f84185,0xd02694f07ad4461921038af041c4]),
(0x8159c001b0084e918392cc0271c01e,[0x20f1156a01c29,0xa64b9e408062,0xab53e0202427,0x646b8ec49406,0x836a1263bc0c,0x412c1ea72c09,0xee2a5830b490,0x83634ae3a408,0x1af418e45a460],[0x396138c866244a021e56c0aa84115,0x3dc4818ec5b4aa48c4102121c411c]),
(0x8077c0018e1912d000703182fd9020,[0x412bda602483,0x41235e6024ac,0x683adc97820a,0x867950a08162,0x862bda15004b,0x83780aa0b162],[]),
(0x8159c081b0180e918392cc0271c01e,[0x64694ce3812c,0xa67246413da1,0x1a41b12e400a7,0xe67a5040b46b,0xac381a38388a,0x6469d2063ca8,0x1a460c08718e5,0x97984123963,0x6463408718e5],[]),
(0x8117c001b118a28a00703c06141ee0,[0x1651be0a498e0,0x1af38c2202505,0xa359d305340f],[]),
(0x81174021b018b29800703c06160fc0,[0x6f59009404ca,0x222390c03469,0x41621c33808d,0x416bd88010e9,0x9790a613961],[]),
(0x81174021b018329800703c02941ec0,[0x222258e7b460,0x120734c50be02,0x1ee4b48230025,0x75950f1b550,0x189138606c081],[]),
(0x80d8c481a3180e818a1609cc01cc1e,[0x83620c052da5,0x8361d4033cad,0x1841b548380a6,0x832b54c01907,0x18468ca8328e0,0x16a400221be04,0x64614c753da8,0x112dc9441ea,0x833b1e06a8c5,0x643018d5a0ef,0x1852200a6c067,0xc7680644bd8e,0x185520e40b470,0x1aa6146471d10],[0xc8f3aa084b8cb6844c0145a800d5,0x20e410ca15a9ac025c683cf000255,0x8af32a084b8eb6840c1905a408d1,0x944339e758cad804084b0a681095,0x3e036a88b619c8384091145a010d1,0x30a432e096a0ef70403128cd48a90,0x40293a1a66296f70c452011509890,0x116a4b0cd71d0f804031150dcb810]),
(0x8147c001b118e28a00703c031c10f8,[0x1657a544040c3,0x100798ea13161,0x226bd88198e9,0xc07a4a40b962],[]),
(0x811fc001b0188e980190cc0611b3c0,[0x831258e7b420,0x22239e961860],[]),
(0x2e66c1b03e93c184e1800c9803300,[0x2221d6c0246a,0x222300b3a46a,0x4c0ad4448068,0x70a8c51bc44],[]),
(0x81474021b018d29c00703c029c00f8,[0x16432925041e8,0x20628c8b0292e,0x226a12f3980c,0x12a32c042c1e3,0x1f022da029d2a],[]),
(0x802fc10180db02e20311423371e020,[0x642b4e9081c2,0x80795414b047,0x1435bcc240027,0xd194c14b04e,0x22201ac798aa,0x605bce909502],[]),
(0x803fc10180db02e80191c231f1f000,[0x832bdc710121,0x64135e562420,0xa9239e76a060,0xf1154b1a024,0x834940f708ed,0x6523dc9120e1,0x1c901da441470,0x657ac89134e1],[0x31cb3352541df0204031290bc3130,0x21f02b88c3accd48403128e6c3190]),
(0x803fc10180db02c80191c231f9b000,[0x64135e50242c,0x185690c21802e,0x64689250bc0c,0xac0b48333850,0x64634ee12401,0x74be0822963,0x140598f013101,0x416006433daa,0x4103ccb21543,0x492846433dab,0x222158d79860,0x10059cd04b94f,0x220188d5158b,0x412bccb18144,0x411958d7988b],[0x218558c4d81dee2040a49908c10b1,0x208962d4f834e628c410391d030b0,0x34854bccb71d8880403128a643130,0xd005b1aa4860f718e42890604095,0x35ee340ab4b08750403121164b030]),
(0x802fc10180db02c20311423373e020,[0xc46354270030,0x4795413b049,0xb519e280c28,0x941c6f8156e,0xb1bcc242829,0x1041cca73169,0x46b12e11601,0x1202b9e76a083,0x78110963dca,0x40099eb68d4c,0x16053cc238c28],[0x2d446b0a0419e71882e4c0ed00859,0x8a95980d7b10e0c06a3911cc0a49,0x29af115d031d0359181024f980a58,0x41ee6b128314831040a59c8301119,0x3da95840513103341ca3911cc4059,0x1cc3628897160f1040b6a0b744119,0x40c771185425a37a9610091d04158,0x1ccf5320e494835b441020b5c420b,0xc4f2a607411613300e6a8f9c4249,0x412b21d4e31462635e1020d944258,0x1a0f12dcd51d0c29061024f984858,0x19cb231498146f3b441020d944a48,0x39236088639600505eb6a0b748a09,0x20a773d86825ab228610091d08a48,0x24c021c2b70a0f634a81a92609109,0x41ec5a8a43b4ce4a061008bac9308,0x190e6892f814806046a59c8309809,0x1c8c5a4af834c3521c1008bacd108]),
(0x80f8c401a3180ea1861708ce000cde,[0xe62bda470069,0xc521d8d7b860,0x12f3b96230025,0xa6735e700d2c,0x227adc9540e0,0x414adcf828e0,0xe97b96230025,0xef484c558dc2,0x1604282223e03],[0x30a432e096a14778403138cd44550]),
(0x803ec401a0d942b00190c83387fc00,[0x22231e50286d,0x1af201c909862,0x1ec1146453820,0x16f014c712921,0x75be062b949,0xad2312e08062,0x64285c9635e2],[]),
(0x802fc101861b12e0007031437c1c20,[0xa901041335eb,0x1896b890080c2,0x12c23422838a6,0x14b401e3814e6,0x1806b8a180c46,0x110dac7b8a7,0x8e0360613121,0x802b16a140c1,0x1c40a58d39850,0x22031e56906e,0x1e33816a11501],[0x38cd608aa386097810458cf144509,0x214f1356e618a03c06909068c9109]),
(0x80f8c401a3090e818e1308ce000cde,[0x18f391c6180aa,0x1a72988370189,0xa6231e76b860,0xc521dac0386f,0x83331e76a8a0,0xe02bdc9208c3,0x64035482b166,0xc56b12e19c04],[0xd4173166009a54910783c4ec4055]),
(0x1e6698303e83c6058130c31863300,[0x4153d8438068,0x7320416bcae,0x20608c52216a,0x415b1e32a886,0xc12cc522423,0x14013c643c028,0x20389ea31105,0x2260cc551d64,0x4162d4331c85],[0x1cc85bd4d4948c80c4103878c0a13,0x4127434cc52de3114810391500a43])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_35 : OK 16 L17.flatten (d16_2_35.map (fun x => x.1)) := bat_ok (by decide) d16_2_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_36 : List (ℕ × List ℕ × List ℕ) := [
(0x803fc10180cb42e00390c231f1f000,[0x832bd8248027,0x22231e56a860,0x832bdc708122,0x65791070b922,0x646b12e11401,0x1a51902270189,0x64095ac4b84f,0x22611456bc03,0xa3791413b049,0xb53e0712501,0x523c414a867,0xa023d2712061],[0x320d7ace5219ca404031249702a90]),
(0x803ec401a4d982a80190c83187fc00,[0x412158d7a060,0x416354821403,0x411958d5208f,0x1e85a841300a7,0x16a41c4583c06,0xa013c835242b,0x64135e562420,0x222a08d5b06a,0x1e8594c712921,0x412a08d5300b,0x14b41c4183ca6],[]),
(0x80f8c401b3190e8186130cc6000cde,[0x6431dac020af,0x83331e76a8a0,0x4b504103a50f,0x871bd86500ab,0x18419da6500a8,0x833bd0b30145],[]),
(0x803fc10184db02e00190c233f1f000,[0x412bda45806a,0x832bd8238029,0x45231e16a860,0x22231e50286d,0x64794090b4e2,0xa1208ef6286d,0x227940a1b164,0xa31116f61c2d,0x1eb0292711501,0x2513da35a48a,0x1e70254b19504],[0x2d4f4260469cac70403118890085c,0x2d4c4a0ad21e0f70c410188901413]),
(0x803fc10184db02a80190c233f1f000,[0xa41bda248027,0x64135e562420,0x64795824b427,0x16f515070a402,0xa1789245b46a,0x1e70254b19504,0x416b0a302886,0x8578c090b4e2,0x50bc6459c4a,0x41291401b1ed,0x901b4e90b8ac,0x1eb2a9270a002,0x412b54623163,0x2263540194c4,0x41500af61166,0x3234e9115cc,0x64015c9134ef,0x74254f8156e,0xa83bc645852a,0x14042d8638a0f],[0x360c7948a4a1c65840311c8c41413,0x148d82d4f7192838403130fa01423,0x216f219b051d2e60c410149c41510,0x148882d2c519ed38c41038fa0284c,0x18e97a97060da520402438d949411,0x20865b0f07b549704031151d09510]),
(0x7e607b60ee0c184604c3c9998000,[0x480a96c28126,0x4162d4819524,0x224296c30d25,0xa6500227110f,0x64580223998d,0x2262d4920103,0x222018b32065,0x64281ae11cc1,0x28129692c186,0x18112d4921d03,0x2030948230a3,0x416208351569,0x22430c559149,0xa321cf140a1,0x16c4802239110,0x28129692bd86,0x226248351568,0xe3354f240a3,0xc5080644344a,0x4c0ad4920103,0x414296c28126,0x1aa4160f33921,0x10a480228198f,0x20188a66288b,0x480a96928186,0x181124834396a,0x4159d0923d83,0x18b0810924043],[0x35c681569610e100c4f4291641481,0x3166415243be0100c4a7350d41581,0x34f03112b615c31040f4291642a01,0x320833c89395631040a7350d42b01]),
(0x9301818113093122d04305a790084d,[0x8182d4703c66,0x130080cd1adca,0x160330644bcad,0x22429ae3c00f,0x1f051c040ac43,0x1021542338e3],[0x14033a1868088152daf7247c88425,0x31a731041541ee5a4604146c88445,0x4b4414c310650b9277b4ddc9421,0x39f03ad8a18921694c0220e4c9441]),
(0x9301818113093106d04305a7908845,[0x25818647016d,0x130080cd1adca,0x4b380b06348f,0x20f20c4a580e1,0x1022c451b4e6,0x1021542338e3,0xf3a9881a444],[]),
(0x9321811917093136740134c1e1c000,[0x2222cd02b460,0x41240ab33460,0x1a90b8a60204c,0x220198e1b524],[]),
(0x187861e3f03f00018063c3c679801e,[0x20789cd51a09,0x3590c53b988,0x1e04c0413b948,0xe0621491c164,0x1a0138c58102f,0xa069883131c1,0x93aa0f6090b,0x1601b10732885,0x833016c6a0ae,0x64600a63b968,0x1075016c8112f,0x1f00812a6a04e,0x41801ae499ea,0x22681f0329c5,0x12a381f05890c,0xa6201ae6086b,0x1689f0329c5,0xa33102d59dcc,0x6b231a53a4c8,0xe95202f58e0c,0xeb620a353c89,0xad719e122c43,0x1e95416713501,0xa0219cd6086b,0x603116c720ad,0x74a18b8114f,0xe85812a23d83,0x1f05002243527,0x1274286b78590,0x1ae28022240c3,0x1e01412a7202d,0x1ae100a680c2f,0x1a0338221c0a4,0x12a800e80b1e2,0x97a8e813201,0xa6680640b1c2,0x1e1808e97154d,0xb43064518e9,0x1a11392f30e05,0x18b3806451909,0x16c180e82a886,0x1653b58349881,0x251bccd489cb,0x1ed2a5c11c047,0x6d0adc6390af],[0x4031148d7312853cd03ad0240155,0x3dc941cc3135810148b5408dc0333,0x1cc52254f70c4d6041042d2880511,0xc410414f7250d61cc522d2840513,0x148311d097840d6394b340ff40515,0x1cc103dd05250520c4d62d2840531,0xc4b539ed61487304094411fc0533,0x14810358b40c47339497c0ff00535,0xc4521d0d639497840b340ff40551,0x40733dc520c505250d62d2840711,0x2d43139e73040d614894411fc0713,0x25052360312d4101ccc7b86100731,0x405235873394b40c497c0ff00751,0x148940c473358b53dc10408dc0c33,0x25073148f70c4d6041052d2840d11,0x1cc520c4d82d4c7a5010386100d13,0x148311cc97840d6394b440ff00d15,0x148311cce7840942d4d6411fc0d31,0xc4521ccd639497840b440ff00d51,0x250520c4b53dc7335810408dc0f03,0xc4521cc942d4e7840d6411fc0f11,0x358522d4313dc1025073408dc0f30,0x14885040c4b5c3140ef32d0241145,0x148f59cc98354e40c410305d81150,0x40980c4f5b8cd514874305d41151,0xc4d5040e33d6981d052305d41154,0xc4f5a607335410148e4305d81441,0xc4f5a6052354101d0e3305d41445,0x148983d63138c74040d5305d41451,0xc4f335d0384052312852d0241505,0x40e52cc97948d60c47440ff41511,0x40e52d097948d60c47340ff01513,0xc4e525eb414873040d640ff01531,0x40e33547426031148f5b05d41541,0x148e31d0d5260f584031305d41550,0x1cc103dcd60c4942d452408dc30cc,0x214520403140ec4b5cf32d0244055,0x260100c4d51ccf5b9052305d84114,0x260100c4d5148f5b8c74305d44115,0x35431040981d0e33d652305d44154,0x3d6312601014873354e4305d84405,0x38c103543114874260f5b05d44415,0x3d631260101d052354e3305d44445,0x3cc3135c5231303840852d0244451,0x260523d6740403138cd5305d44505,0x394102ccd60c4979487440ff44511,0x394102d0d60c4979487340ff04513,0x38c521d0f5840d526031305d44514,0x3943125e73040b4148d640ff04711,0x254f71481035873410312d2885044,0x1d0d61481025e312cce540ff45045,0x414f70407335831148942d284504c,0x2ccd60405225ee51d03140ff45054,0x2d0d60405225ee51cc3140ff0505c,0x3dd050403114873358942d28450c4,0x39ed62d4101cc3125052411fc50cc,0x3d674148e30c49835410305d45114,0x1d0978c4e5358522cc1040ff45144,0x1d0f594898354e30c410305d45150,0x358b4040e51cc5225e3140ff051c4,0x3547438c520c4103d698305d45405,0x1d0d538c103d6520c498305d45441,0x2cc97b9431358101d05240ff45444,0x2d097b9431358101cc5240ff0544c,0x40e853121035cf3148312d0245450,0x25eb4394101cc313585240ff054c4,0x35d03bccc494831214102d0245504,0x312f340ed7040850c4522d0245510,0x3dc521cc9441410358312d2847044,0x35873148312d01025ee540ff07045,0x39e730c452358b525010411fc704c,0x25e730c4522d0e53581040ff07054,0x36031148730409431eb53861070c4,0x40733dc942d4d60c452408dcc0cc,0x148f71cc1035894414312d284d044,0x1ccd61481025e312d0e540ff0d045,0xc4d81489431e73040b538610d04c,0x1cce78c4b52505235810411fcd0c4,0x1cc978c4e5358522d01040ff0d144,0x40b5358521ccf70c494408dcf00c,0x1cc941481039e31358b5411fcf044,0x2d410358f70c4521cc94408dcf0c0]),
(0x7ec61d30cc3386060333379e0000,[0x837b96a30125,0x412ad87221a3,0x416b168280e6,0x645954f0b922,0x6f7114932c05,0x1a26050732c05,0xd0b0e834045,0x1e01b94934085,0x83301ee0a8a2,0x83281cf128c1,0xe85c04d4b00a,0xa6200227b06e,0xc5080646bc4c,0x1490408f42dc7,0x3291cf0a8c2,0x415b48541867,0x12a5c08f3b808,0xe80404d52d89,0x13098d1a0a4,0x837acc1488aa],[0x41ee6b16941cc520c41029284040f,0x41ee6b1673148a48c41021288041f,0x3d887356312541040c521c9100447,0x3a0952da313d0730405231210044f,0x3dcd6216950c410149031c910050d,0x394b825af40c4731481031210050f,0x110b825437b4c101dc22b11980545,0x21696b8c728c41029e46409801505,0x21ae5a4c311ca10118a7c09804445,0x354c3b9e31040521969440b645405,0x41ee6b1673148a48c4102128c5410,0x2e0e5352103d0521cc313089c5444,0x2d4d8392f4040520c4733089c5501,0x41ee6b1673148a48c41021294a810,0x41ee6b1673148a48c41021298d410])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_36 : OK 16 L17.flatten (d16_2_36.map (fun x => x.1)) := bat_ok (by decide) d16_2_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_37 : List (ℕ × List ℕ × List ℕ) := [
(0x6661f84f000cd87e1e00001e7b300,[0x1508a61b924,0x7321495b4ac,0x22700642a9e6,0x1076816c49a0a,0x14928022410c7,0x2070883329e5,0x76a18b49a0a,0xa0399495890c,0x12e0bcc51ac44,0x149080a61a044,0xad3c14960d0b,0x60111497342f,0xb430a6838ed,0xa63812a6090b,0x90a8a622043,0xa6500e80b122,0x18b800e8719af,0x6079022829cd,0x64780226a9d0,0x1189497188f,0x7620a66a970,0x29509a333c85,0xe541a0c53969,0xc32852a71c4b,0xb830e8719af,0x14b49cc51850d,0x16c401b033ce5,0x14888333d45,0x92a841410c7,0x222012a7186f,0x107600a66a970,0x73216c540a9,0x5498e813141,0x83101cf4c02a,0xf1b9b00b082,0x121508e523cc3,0x222a5cf51066,0x167621ed2a606,0x2320a0e495ea,0x105b5cf40d87,0xe5320295c14c,0x1072a5903356a],[0x30ef82c83119a1024ae5210c00445,0x3d494040522e0730c4e6b047c1341,0x39e860c4734121029652352101344,0x41e1714894358b51cc3100afc13c0,0x1d9079521029c312d062350b41445,0x158a7260440403134eb33c9881505,0x3e0e09ccb50c494148d600afc2033,0x29e848c47339a52040b83047c2071,0x3dcc429610148730c504b52102431,0x30ef82d03118810152a7350b42445,0x30ae534e312cc44260103c9882454,0x21e43a8c3140a10316e6a49ac4445,0x19442b501030e970c4b83c8c44451,0x260e594c103d4c3a0831349604454,0x1dc648c5063d410216523478c5144,0x28c520c4972e010350c3bc8c48145,0x3d0723161039a3128d02a49ac8445,0x412b7208c38c41014cf5349608505,0x38e9321610149060c4f53478ca411]),
(0xc78c1e44c180e81981c00c679801e,[0x6463546380a8,0xa65a92220023,0x1c652d8408062,0x2252e0f325c5,0xc1b50734085,0x1662a92218024,0x837316a39808,0x1070408c4b9af,0xc50ad8a49062,0x224ae0f2b806,0x832a9ab038cc],[0x29e87357060c473148102447c260c,0x3d4941d8b30c41041a52389a86604]),
(0x8c0fc04018c780aa2d158033605020,[0x1ab08d8a03845,0x4153dab31460,0x6c52c22701a8],[]),
(0x3306fc055000c03801e4f0c9803fc0,[0x41239ac7a060,0xee7c04428066,0x4121d8d7a460,0x1826840343889,0x6411dcf6c020],[]),
(0x9321811917093116740134c1f1c000,[0x2222cd003465,0x83596023802f,0xa6081a922043,0x416a60660dc5],[]),
(0x9301818913093106d06305a7908804,[0xc22b8906002d,0x130080cd1adca,0x23a8b07b888],[0x1d4522d0313e0e3312d00463c801b]),
(0x934180191609e12c74004543618c26,[0x415c18d2b804,0x22811ca2a40b,0x1658106713c01,0x18a024c8139e1,0x1cc6a46809802,0x6a39a007b8a8,0xa77906b3400a,0xe4b4c810d81,0x4102dcd24185,0x60430ef6acce,0x582d443bc43,0xa111c981825],[0x3dcb2414c11d2d2982800cf840329,0x2d4c6ba0f4248229cc30051182231,0x3dcb2414c11d2d2982800cf7c4309,0x86d315ca63c8b820e10242cc82c8,0x309069c4a339634a0a103cb4ca2c0]),
(0x934180191308f126740034c3e98c00,[0x20b111a029c23,0x642a97031c2f,0x6451caf82cc0,0x41634ae0412b,0x412b20b4b46e,0xa033c644ad4c,0x22715ac1ad30,0x83794ea0c0cb,0x18e02441315a8,0xa07314613d21],[0x198929dcb43daa10410190bd4003d,0x392c6acc753ca814061010bd40117,0x3dcb2414c388cd015230a10040135]),
(0x934180191308f126660034c3e98c00,[0x41634ae0412b,0x222c12e23403,0x6479caa5c0c0,0xab091801bc50,0x533dc923143,0x4182ca36b080,0x6482ca13bc40,0x65228417a606,0xca03dc939504,0xa0240ca0b862,0xca281e449c6e,0xa11388361a09,0x640404151567,0x1c90314669502],[0x904818a71a5eb7040a6b041c003d,0x8c77a0a45a603729a103041c0117,0x1877ada932a08714831045f40135,0x1827ada90aa0871cc520c6000835,0x169831a2429e17148730c6004115,0x12279da4096037310b3286184815]),
(0xf600d985cd8f23e006430c980001e,[0x14759126180af,0x165328e34bc88,0x107499a258025,0x14b300644b8a8,0xa63a4830a962,0xa659d0920823,0x125419a251c2b,0xa652c6449c08,0xc54242251c0b,0x413a60d2b006,0x8301dcf2ae06,0xb228a67206f,0x120120c56a82c,0x128300225b4aa,0x16a180a67a48e,0x128100a66a82c],[0x106f698ee11581021704a91980075,0x38e86b12f59a0520403128ff40570,0x18ea6260b6a1c100c4523d2645540,0x2928398a4188206b20b7b85ec8055]),
(0x8c15c0081b0788a81c3500d3804085,[0x836056d01546,0x2b1b0ad53880],[]),
(0xf06331914de328e0001060a06701e,[0x141120e64ad80,0xc20b16868147,0x413ad8602145,0x415192b60107,0x16250407414c9,0xc699ee0a202,0x46605483ac0d,0x10a4adc309882,0x141588683b126],[]),
(0xc1e331914de328e0001063a667000,[0x8352dc808122,0x2252d87180c4,0x41500ec1b4c4,0xaa5892438061,0x832ade912001,0x2231c0d5158b,0x14112d861a0e4,0x14322dc809922,0x644240f595ca,0x10e4bd4383080,0x6452dc910101,0x1863b54103850,0x222ada719804],[0x41ee6b16a4a0e628c4101129006a0,0x14d05118d59d2e78403120e7806e0,0x15443418d4b96778c41020e7807a0,0x2a087980e62567694831046802a05]),
(0x3c6031994cc30c818190cc079e001e,[0x1620a926400a7,0xa65a9226002d,0xa652c6d12581,0x834b60f33805,0xad619e35a48a,0xc5634835a40a,0xc56a54118964,0xc55a58d09062,0xc56342b1a544,0x83025cf33605,0x16a600a6389a8,0x2202ca642927,0xb0a8a643047],[0x39eb4a1aa38c46804052305403a10,0x3d4b41e0933981014831351e03a40]),
(0x8f00c06062c18c298c65760a845200,[0x103225ac08162,0x130190a26040d,0x12043dab09542,0x4419ac14141,0x16d5312470d00,0xe0805c533c62,0x18b228604392d],[0x41e072c861944c6a8e14a068c050d,0x3580711665144f80ce14a068c090d,0x35807256450c4f820a1398790110d]),
(0x8f01c06060c18c298ce5b64b006100,[0xa324022680ee,0x8680c22620ee,0xa3810226a4ee,0xf010ca403826,0xc41c022700ec,0x943dab09542,0xc481d8e08c02],[0x31e081cc428c4e4b5614284d8880d,0x31e03c0861944972da14284d8900d]),
(0x821e07807c18ce99999cc00061b300,[0x12e789a40806b,0x225a926780ae,0x644bd07131a1,0x2f709a45a46a,0x1e2704645240b,0x1e32392162c4d,0x834b44f43807,0x227a54521963,0x6d610e87a40e,0x2252ca67a40e,0x1ee200226ac6c,0x2202c8f325ca],[0x24853410f704075a9a31304180117,0x248543cd071d6100c4a6b0418014d,0x280d6416f72507314831045ec0155,0x414973d8d41cc520c4102d2985500,0x41497b9ac41cc520c4102d2946a00]),
(0xb0c104185e1a628a0c7638088010f8,[0x6649c22281af,0x12c31c22781a4,0xed1186963c20,0x1a2384033392c,0x1008388a0b162,0x12038c856c1e2,0x22699cc4a007,0x223b40c4b8c3,0x42bd0a3b166],[0x40e214463b1104b5e352c4d40155,0x1403129eb624cd221c13c055c0545,0x240313a0b694cc411470bc55c1505])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_37 : OK 16 L17.flatten (d16_2_37.map (fun x => x.1)) := bat_ok (by decide) d16_2_37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_38 : List (ℕ × List ℕ × List ℕ) := [
(0x209ef0651300c038307433cf800cc0,[0x1641a8e6600ad,0x41635c818124,0x223b5e922003,0x6452c2d31d85,0x414240f61dcd,0x8338165128c1,0x1820b5c920103,0x224246d79d8e,0x64634ab11d41,0x416012e1bd04,0x1876912258023],[0x41ee6b16a4a0e520c4101929c1a80,0x25ca5990f6b2031148101d1681e80,0x2928699905bce520c410386409a80]),
(0xb031070046ca1e818a978843019c20,[0x6b4284163e0e,0x4182c6a4bd00,0x2203d0a2ac64,0xa4481a6130e1,0x163129100382f,0x523cec10da9,0x225bd0a20c09,0x1005418311dc1,0x895bccd11401,0x1035418011dc1,0xc69de530c8e,0x7315cc20da9,0x922ce6141a1],[0x30452412d7b8e33290102c084048b,0x3cc53b964824606a98112024404a9,0x244723dc681563521a10302cc7500,0x15a9509cc39960821e32042708521]),
(0xb019070047ca4e818b96c80181cc00,[0x1250920079c43,0x2252cb07a500,0x833b12d2bcc0,0x1115707a544,0x2282caa4bd00,0x646b127014cf,0x189391cd2bcc3],[]),
(0xb019058013cb0e818f93cc01800cc0,[0x1270920079443,0x833312d3bca0,0x83334ec03ca9,0xe02b208228c3],[]),
(0x934180991309b12e760034c1e18c00,[0x6451c0f82cc5,0x227340c82d25,0x6451c307aca6,0x22734704acac,0x1a27040c2ad30,0x8750c0f2acd0,0x416b9602b209,0x41800ad1a5c4,0x12e2b4c80b142,0x645c1e70a802,0xca29d2823dc3],[0x299022dee388cd015230a10100135,0x41ee6b16a4a0e628c410112a0a210,0x14cf4a16d740ec20403129290a290]),
(0x934180a110c98d23f48184336c6020,[0x4179c8b54006,0x1e351841400e9,0xea10de682020,0xe25040f82cc3,0x164280226be0c,0x4151c0f82cc3,0x1207208c33daa,0x1e3518224b0e8,0x83281ae14121,0x802adcd13201,0x4151cb07ac66,0x8502dcd14181],[0xa0469dcb1952a619e10209980037,0x20c694c750468591e24b8aa00135,0xdcb229a612585821e101c21812c4,0x20a694c760468591e24b8ab82035,0x358e29d435a60813c810190649244,0x30246992353d6e0404741516ca205]),
(0x934180811309b12e760034c1e18cc0,[0xaa01a0349c8e,0x147215e682060,0x417ad2c23403,0x11418d23963,0xaf51883480e8,0x1c96b0a811801,0x4182dcd23003,0x14031dc524103],[0x1cc3220497a9c50b58b040f784305]),
(0xb119038043c90e818f93cc06000cc0,[0x641212f03427,0x646b126400af,0x227a5401c164,0x1a760dc6400a4],[]),
(0x934180291609e128f4206583c31809,[0x4382dcd23005,0x14679d2828404,0x8579c4b54006,0x1c96b02819802,0x1460a0a74bc0e,0x436348b4c00e,0xa0240c718542,0xa43be0b3080a,0x9731481bcc2,0x146405e771409,0x435c18d23805,0x1c00a60d3086a,0x3609ae5c124,0x579147140cb,0x21ad2c23db0,0x280d646b0ae,0x43601ae5c124,0x1207204c0bda6,0xc0520a7705e9,0xa3bc282a4c4,0xa482d4713c03,0x802ad471c1e2,0x1207058d52066,0x12e634c810403,0x1c06b02811923,0x12e0a06d53006,0x1c04b54164102,0x1207204c0bdaa,0x65208f0b0ee,0x401ad2c2bdb0,0xb188a46be0c,0x3134b06056e,0x802accf130f0,0x14031dc17c105,0xa31dc12410f,0x85780ea5c0c2,0x807958b50c46,0x160208e51c1ec,0x146081092bdc7,0xca780e540489,0x1c06a60162868,0x64298f09127,0x53903078d4b,0x60134b060569,0x42accf1b0f0,0xa021c7078566,0xd4b84344181,0x1c9081066b143],[0x20e57848d4b04e0414332cfa40135,0x400553c8d4984c3ac23720f900315,0x3e0c3394b6888718525020f90092c,0x41ee6b16a4a0e6290620812a414c0,0x12279da4096036216653861814c1,0x24012aa0613dab430643b86181cc0,0x41ed100856194908ceb720f902035,0x209338432a88159d8d7a0f90282a,0x296e331f06888718525020fa4282c,0x3dcb2414c388cd49461020f904132,0x1c3240490a8c5635677a0f90430a,0x299022dee388cd49461020fa44312,0x2546682015bca21910c3b861854c0,0x1c032b92a2360c320225bc8b858c0,0x2c012b9a612608530643bc8b85c40,0x396849cac341aa20c4103c8b884c1,0x38ec6aca8541261048303c8b89481,0x292b79cac3360820c4103861894c0,0x30017a8c7190506b8a95a0fa4a20a,0x39e7100c1591432a5ac820f90a20c,0x380153cc71904b6b0a9820f90a212]),
(0x934180991309b10e760034c1e98c00,[0x6482d4713c01,0x18572441301a8,0x642c0ca09c02,0x1a27040c2ad30,0x22734704acac,0xcf01d281a984,0xcf3a9881a404,0x4182dc01b1a4,0x8302d47141e1,0x1134906156e],[0x272c0cc40c4a7b5644b8b700135,0x3dcb2414c388cd015230a0ff84115,0x3dc659d8a8152440c41034e78a290]),
(0xb019078043da0ea18797c801800cc0,[0x2282c0a4bd07,0x833340c4bca7,0x1a62140c3b869,0x123390a6101a1],[0x3db05a9283b8c520c4103129c8170]),
(0xb00704e058db82a801f1f800667000,[0x831158d03829,0x1a410c0c4b825,0x1a21840c4bc85,0x830b40c4b845,0x8d115834b820,0x836350e11401,0x412340c4bc65,0x41634cf1a404],[0x1ec728661412d59d040950cc0515,0x3d4c6b88981962184074142181511,0x2d8a6b889189e681d010142181514]),
(0xb0c104e058da0e898d95c80c00401e,[0x1092c02220163,0x832b8ed83128,0x643b40c4b8c5,0xed2258603c65,0x836350e31407,0x4b8040a2bd09,0x2282c0a4bd05,0x1100384b21543,0x8d38c0c2b8c9,0x2252ccf82408],[]),
(0xb019078043cb0e818f93cc01800cc0,[0xa6234ec03869,0x833312d03ca7,0xe9200a60c062,0xc53b1234348e,0x2080384a29d66,0x644bccd0b002,0x10e800e65b0aa,0xa33110768589,0x224be0b22803,0x34902231de5,0x227a54b24003,0x413820a22d03],[0x106a3c0a97a0465840c734554005d,0x2c261c1a57900249d0c538a948055]),
(0xb019078043d30ea18797c801800cc0,[0x833258d03ca7,0x2282c0a3bd09,0x224be0b228e3,0x6403ccd12581,0xa6380648352e,0x83499ed2b007,0x832a58d3bcc1,0x8349de228026,0xa03990e23203],[0x396943dac828e3114810191688170]),
(0xb6010161c0c14e1198050a0396401e,[0x414ace5041ea,0x20a018411ad04,0x16c2254d2bc60],[]),
(0xb301106160c14f018c05060a06701e,[0x6442d89015aa,0x834b14d2b900],[]),
(0x9c00830798020c41a2898e308c50f8,[0x223a90b03cc3,0x20f2b80818889,0x644940f831cd,0x1e712c6a43020,0x473060058d0a,0x1e602c412214c],[]),
(0x9c00830798020c03a3098e308c50f8,[0x223a14b03cd0,0x14b10cc77b420,0x103141ee01427,0x415986704148,0x2219dd05200b],[]),
(0x81871801360a8fe0046143809010f8,[0xad78c8b640e0,0x12f19c415a00d,0x16c2153078da8,0xad22d9038c0f],[0x445729ab0118819d267c0dc44055,0x182311c8504ab69d237c0da45045])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_38 : OK 16 L17.flatten (d16_2_38.map (fun x => x.1)) := bat_ok (by decide) d16_2_38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_39 : List (ℕ × List ℕ × List ℕ) := [
(0x9c08830798020c41a3098e308c50f8,[0x223a90b1bcc0,0x1620a906780e3,0x223a14b03cd0,0x411bceb0214e,0xe20ae08500c3,0x4b09de340146,0xe65a9026002d,0xeb3298d08c02],[]),
(0x81e11801330acfe00660c0f001b300,[0x647a1823802b,0x413218f010aa,0xa613d4801c2c,0x10e11a0a62425],[]),
(0xe0301b0301a219b05c0189802315a9,[0x128541c7104c3,0x242bcee601ab,0x16863e0320045,0xc13a8ae481b0,0x2649dcd01550,0xce3b504500a9,0x1cd09de551009,0x1a871547780c4,0x8808e661143],[]),
(0xe0301b0301a219a0dc0189802315a9,[0xee5182d41520,0x10b608a4801e3,0x1cd09de54900a,0xc149dcd81540,0x66408f062544,0xb63e0320445,0x1a523960305e7,0x10b63e0320045,0x203a4ad52dd0,0x90a9707086d,0x1c63b504500a9],[0x25cc01a0f4354b214613889ec20aa,0x407799a3641054904e52cb5022a2,0x392b508ed618a403e011a084080f0,0x316e50de66c0e808122290cf888b0]),
(0xe0301b03016219b05c0189802315a9,[0x1c6221a7028a2,0x411c1eb50189,0x1a83b8a403cca,0xce69ca44a00a,0x120829613b466,0xa223cce6010b,0x201ad497b60c,0x1a8238e6128af,0x52358f3856e,0x475180e81128,0x10b608a4819e3,0x109808e61b940,0x52358f38566,0x16c03e0320825,0x73360920545,0xd71de550489,0x1cd3008553ce9],[0x25cc01a0f4354b2146111c9ec08aa,0x18237a1a0641425a4ee2909546282,0x392b50c452058d782063a09f880aa]),
(0xe0061863142381865181383207fc00,[0x41238ad43c60,0x222350e2bc60,0x1c56892478061,0x10d2382253c60,0xa8101ec21c23],[]),
(0xe018198310220d985604c8c8018cde,[0x64338ed03ca8,0x871b58b301e5,0x833bccd6380b,0xa63b60922803,0xc501d4923603],[]),
(0xe30000db182910c1f06181828ddc20,[0x12e129a81bc20,0x1c81354903c24,0x417354920105,0x22720ad4808a,0xc361c0a7a60b,0x4e0a48d50103,0x14d4b8c8111e1,0x10d4b8c0111e1],[0xcc012829634ae441eb21ce102a05]),
(0xe0301b0301a205b05c018980c315a9,[0x263ba0a2a12d,0x1a1480ee59543,0x1a871147780c5,0x2643a072a540,0xc76b8a452009,0x242a16c381ee,0xea4ba013200d,0x1c63b504500a9,0x1c7328a9405a0],[]),
(0xe0301b0301a205b05c018910c315a9,[0xc76914e02125,0xae3a1a40bcc0,0x14433849401a7,0xe64a88e821a0,0x20d4a96338046,0x1052398f30407,0x149698623c00e,0x812a16c701e7,0xea718286c009],[0x41ec30d42385cd4950022cde01458,0x100d2a141489cc3986f82cde01548]),
(0xe00618e3142381865180383207fc00,[0x830b8ad02448,0x1c568c414a08a,0x641350e02825,0x1a8138837a820,0xae1b44450029,0xa88008360947],[]),
(0xf80006c0c188986314ad8b801081a9,[0x221c1e940146,0x18e695e159804,0x87414406ae0e,0x1ab600ae79c89,0x242ba066010d,0xc953e0260061,0x870216d815c2,0x2060214328444,0x16d030e44b8af,0x14903e036044b,0x20200c88498ea,0xa470107641ab,0x1cd2818b3bc88],[0x31aa2c08f481c8398620ac71460a1,0x3587301c314081515e942c7148831]),
(0xe0181b8310220d985600c8c8018cde,[0xa61b8ed42880,0xc72b60918144,0x83699ee3a005,0xc551d0069209,0x833b58b2bc06],[]),
(0xe0180b8310e20d985604c8c8000cde,[0x10d71146780a3,0x1a67140921d43,0xa61b8ed02488,0xe04c16233025,0xc0ad0f38c50],[]),
(0xe0221b0301a219b05c0189802315a9,[0xe6221ae828a0,0xed7182a28124,0x8a31c507010d,0x1cd31c0a28524,0x10b63e0328044,0xae3b5040bcc0,0xee6982a2a124,0xc753a0869009,0x1a73380550489,0x17adcd624a3],[0x392b50c452058d7820641c9f820aa]),
(0xe0a0186300e20d8651860e0201cf1e,[0x1a83b8647a8c5,0x10d71d4478066,0x16f2b1a711801,0x41596097a80c,0x6e2350653ce9,0x109541c408062,0x836b8e64a00a,0x20596026292f,0x412ad497c00c,0x105780413a98e,0x100398647c1cc,0xed3396f21403,0x64719203c1a8,0x64028ee4a1b0,0x1c02354939466,0x1ae200c753c69],[0x392b508ed619e04149008c84008c5,0x8b03b5894186e5040b23cad060a1,0x392a6948730e024040f5b058460c1,0x94982cc573c643840d6209786281]),
(0xe0301b0301a205b058218980c315a9,[0xa43350e03ceb,0xee2a1a602881,0xc13a13070145,0x1a17014978ce5,0xea4ba013200d,0x1b04a96330047,0xa87102f33007,0x1c731549205a8,0x146381a9409d0],[0x28289c9229e760cd05b4b50302a]),
(0xe0060661c428800f85eccac271c000,[0x64134ce2a020,0x41238ad33c60,0xa4be0c09962,0x22281ea21923,0x8333a0811c01,0xd2bc814b84b,0xa16896f22923],[]),
(0xec00036060e440318c6536cb80401e,[0x647358b30147,0x8e1a8ed600cb,0xa63c1c408062,0x832ba075980c,0x6472cca601a5],[]),
(0xec00036060e04cf03c1500c381cc1e,[0x6472cca281ac,0x643ba053300d,0x1455bc8e10181,0x1c028deb23587,0x3215ae61d70,0x1c32358a30167],[]),
(0xec0000d8782110cc33114030eddc20,[0x2272c8a601a3,0x1cb131aa1bc20,0x225b8035158d,0x412ba032300d,0x4e6840558c8a,0x18d5b8ca091e2],[0xcab3a0d04b941635e4008ee41621,0xcc01258d09cae441e45a8e101681,0xcab3a0d04b944635e1008e787600]),
(0xe0180d8180e10fc0078700f8660cc0,[0xa6438036b089,0xa67312724003,0x643358e03ca8,0x8303cce53582,0x10671409241a3,0x833380c6bca8,0xa66b80921d03],[0x41ea6ad85438c32040911c5c0009d,0x3e0e688682a4e6604045a81b8101d,0x41ea6ad85438c31040921c5bc208d,0x1d6c6a130539e520403118608700c]),
(0xe0180d8110e80c3e479400f9e00cc0,[0xea1904f28026,0xc5238ed0246a,0xc52354e3a060,0xea0920079443,0x64699ee3a805,0x6451dc57b4c2],[]),
(0xe080198300e20db85600c8c8060cde,[0xa6221ae02870,0xa67352718144,0x1a8238c50286f,0xcd2b92718144],[0x3d483b16e69a03104052248b482b0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_39 : OK 16 L17.flatten (d16_2_39.map (fun x => x.1)) := bat_ok (by decide) d16_2_39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_40 : List (ℕ × List ℕ × List ℕ) := [
(0xe0381b0300e20da85c00c8c201cc1e,[0x6469dee320a0,0x8d1b96f380a6,0x105781c409c62,0x1a83b8642bcca,0x1007b1c311881],[]),
(0xe0c00c19072830a87c0130c381cc1e,[0x12873547080c2,0xec53d061b5c4,0x18943a023002a,0x18d7002232d0f,0x226a5654400e,0x1c943547080c2,0x18751864401ee,0x6023e0c3ad45,0x647a8a0340ec,0x1286b8c70a802,0x1c6429a703d2c,0xca3b883431e9,0x6403e0b3b0a6,0xc703d2e1a9a4],[0x3dc78254c588cd4040520cfe86a01]),
(0xe00606e1c428800f85eccac071c000,[0x83134ce02025,0x83138ad32020,0x83414c068a07,0x1072360502c6e,0x83438ad004e6,0x221b4ce2bc89,0x41719a37a880,0xa32360712d01],[]),
(0xe098198300e20da05600c8c8180cde,[0x8d1b967301e5,0x1a8238a67a867,0x83681eb330e5,0x64419ee63405,0xc5021a353890,0x98296229c26,0xc12a12a63a03,0x647b58071967,0xb3bc83131a1],[0x10a97220c6bc610094b31cd986085]),
(0x98618060f00a0de05063033187b300,[0x1c20048333205,0x2203106215e3,0x16d700642a586,0xc563dc10204b,0x1c41b2025802d,0xcc7140b0bda2,0x41700702a886,0xd5b92334085],[0x1df04248c6a963138a1018a204807,0x3ce92410a5b1ae28c41018a20a013]),
(0xe0c0181b05221181d0660c430c50f8,[0x1c233501028e9,0x413a1ae1a8c0,0x2243a0a32407,0x226994e3a120,0x104a96508c82,0x4e0994d38128,0xce081a941047],[0x41ec30d42385254008d72cde41461,0x100c2a141488e61be0d72cde41521]),
(0xe30030c018e01c3c0c64778a8010f8,[0x1c95b1a81bd40,0x16a7358928104,0x18978d0102c4e,0x1cb524a040dac,0x1445950d819c0,0x684b022741eb,0x6862441701eb,0x411be074980c,0x18972061589ea,0x856a8e67400b,0x12c4382f50c0b,0x806956a3c1c6,0xa46814b3c1c6,0x417b0c04c103,0x4163e0341c09,0x10e5b58923d40,0x4100cc74be0c],[0x14023202a7352f59e0c1905a80389,0x392a59d8143cc02b602190c0c03a1,0xc06220ea7352f5960c0885c80589,0x3e0e6a92308164608a641cf000a89,0x4c22306f0290b495c76c09b00aa1,0x3da0815437044b2212c31cecc0c89,0x41ea6acc7215814384900c5b41189,0x312031c2e1c164695e8128a681381,0x144072c284c18669dea1909381581,0x38445a867799a82c1210300846888]),
(0xe30030181e2050318f054638e010f8,[0x1b0128e659020,0x1097358a0116f,0x12e5b1a81bd40,0x109531ae23d60,0x1cb5244160da8,0x1ea411cc3012d,0x1ea424c4615ae,0x12c438af58c0a,0x22041cb3a866],[0x8aa491eb19dd03218103497432a0]),
(0x98078220c608e18c468c0a00f180f8,[0x4170d6d02586,0x1631358e01c29,0x227300b1bda6,0x1e31192a0142c,0x189588ed08c0f],[]),
(0xe00e06c3c028800d876d4b80719020,[0x412b4ce1bc80,0x41219ae53ca0,0x4d0b92f20065,0x4e095e3201a6,0x2270c0d7a4a6,0xae0b4c41a047,0x6d715e13ac48],[]),
(0x98078620c608e18a468c0a007180f8,[0xc92a80378a04,0xcd1b8080b202,0x6b6b92238028,0x642c0063a149,0x8381409328e8],[]),
(0x980d8180f00a25e0512060d6149b81,[0x183708246bc0b,0x16268d2763c0e,0xce2b2015900d,0xad598e96400e,0x411bdcc42c87,0x12e6b206110ab,0xce614815c00d,0x1cf188245a187,0x170298e90b54e,0x20c314814b94d,0x1af10d2762164,0x83be0a11123,0xa0c1e832485,0xe62c16d525c1,0x455b5e760d2e,0x1cc58062291a6,0xc37304b23da1,0x66639a50c164,0xa25b4ce3c189,0x1621b5e77240c,0x164608cd1a5cf,0xc3608245a1cd,0x4558d27721ac,0x66714815a98d,0xa2698e97296c,0x205018e9729a1,0x1ab700a612583,0x278d272216c,0x823e0a11c23,0xa4c1e8284e6,0x20510b0438cf,0x800a18f50870,0x83be0a10523,0xa4c1e8290e6,0x1ab7004331d85,0x1cd580c514183,0xc0814814a9cd,0x5818e90b54e,0x60788245b107,0x6f008245a187],[0x3e0c335c3520292ace2010e140055,0x41ed730c808d4710125590e14012a,0xc8831ca07894d6260b704cbc0e30,0x14401848651d097b570638de81454,0x8a1200674194b8312f6b8de81522,0x8a408c07699905a9e9438de82815,0x14430102661daf4a20b538de8282a,0x10672a0c2501f05b9ac484cbc3086,0x15cb53589140207a0e61909dc4c05,0x19c57b46a42d241302081cb484c11,0x15cb53589140207a0e61909d04c21,0x41ee6b16a4a0e6290620812ac4c30,0x15ca5b1a91c10f004c71109dc4d02,0x15ca5b1a91c10f004c71109d04d10,0x19cf28daa82d822240141cb484d20,0x250d3820a2bcce0888b1b0efc4e10,0x2980834e92bcce0888b1a0efc4e20,0x3e0c5b9a83a923104c52012acb006,0x38cd195eb4a9010408261cb48b00a,0x38ad62d500a44730c0f4109d0b00c,0x38ad62d500a44730c0f4109dcb028,0x38ac6a97042466389e00909d0b042,0x38c36bcab62a000a04449cb48b044,0x38ac6a97042466389e00909dcb050,0x2120834ef328a458dc1130efcb082,0x314d3820f324a458dc1120efcb084]),
(0x98298600c0c89d81c46c0a431c00f8,[0x70118e80382a,0xc953e0228024,0x1cc5a0a369807,0x697802229d4b,0x802a5cd5416f,0x74416d0a5c2,0xcb639e54106d,0x1cf1996551181,0x41041ea41927,0x160734853a588,0xd5b924440a7],[0x4cf1a84772d25600886c09542035,0x3c6061daa4ac8871601118d8420a5,0x39f03ac4a499a829061030fe82234,0x3e0d620eb098a4725431008c428a4,0xd6d4a90f74047214c103054448a4]),
(0x98198300e0ca41c1d200c1cc07f0c0,[0x4122d0f0246d,0x224a9b0400cf,0x417912b43403,0x1ed12c044b061,0x414a1a05120f],[]),
(0xe0180b8300e90c1e4f9800f9e00cc0,[0x1c4329a303ca7,0xc57354440069,0xc52380d52467,0x642b82a33ced,0x6a3918273c26,0xa621dae0246a,0xce1940d3a48a],[0x3e0e6a9073148c4840312cfa02a50,0x3d104a966731a31040521d1e08270]),
(0x980780a0f00a81e2540032331c10f8,[0x1ab10d8e39420,0xcb7300223c25,0xcd700850c182,0x1af02c414b0e4,0x2203dcc3acc8,0x83be0a11921,0x6d038e12ac50],[0x1df04248c6a961714c3100a201544]),
(0xec0000d860e6000d8f05478a819c20,[0x1436ac227a40e,0x1405b5017104f,0x6a5b58e081e2,0x18d7b80332cea,0x685a4027c02c],[]),
(0xe0602e0003e40f06067330c1e7b300,[0x1862a5e238028,0x10773526580aa,0x12c29c41740c8,0x18549907101c1,0x10772d896c0aa,0x1c7435865a4aa,0xa64b00143c47,0xc92b0e8101c1,0x10e3b586580aa,0x10e3b526580aa,0x12763a082ac06,0xe435865bcea,0xee6a06b2a546,0x1c64140d4bcec,0x6c284e97c0c2,0x1c34358553ceb,0xae618e87b520,0x10371d6a2c1ac,0xe86b80b2a546],[0x3e0e69cc52258102163128fa01074,0x31cd4254f80c410148732d07825c0,0x1d8d8296e7840312505218b847030,0x25c862ded8148310407328c5889c0]),
(0x980780a0f00a21e0518030f6141ec0,[0x1631358e01427,0x1ed02c224b0e6,0x2270d6d21d80,0xe41a00a13e01,0x181139e06ac83],[0x2dc879c646984c54121014c4c1047,0x3e0c1b4e6415441012172cd8c1055,0x354b3104848dc061c2583d11c9045])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_40 : OK 16 L17.flatten (d16_2_40.map (fun x => x.1)) := bat_ok (by decide) d16_2_40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_41 : List (ℕ × List ℕ × List ℕ) := [
(0x9839860044c0cd81c46d0a0196001e,[0x832b12b035e6,0x647accc4b8a0,0x201192a2c1e8,0x837b12b034a6],[]),
(0xe0c018c30622618350c60e002315a9,[0x1682b0c783c81,0x10b615e7800c4,0x221ba0a7812d,0x1a873d4330047,0x4148dae83d40,0x221b6097ad4e,0x109541c228064,0xc13adcd281ec,0x201a5ed52dd0,0x10061a04788a7,0x10d708e6501e3],[]),
(0xe0c018c30622618350c41e002315a9,[0x853216c540e0,0x16861e04780a6,0x2062144a6010b,0x14248c906a00e,0xac3ad040c0c0,0x1c26a9e61a009,0x1af0396719822,0x10b61a04388af,0x148008a471a03,0xab6103032407,0xc13adcd63c05],[0x40442e0c4bcc238cae5344e808aa,0x6b28a0a23c2849dac338a1422b0,0x613aded340a92204a73055c48a2]),
(0xec0002e060e04cf03c1500c381cc1e,[0x1c458c0569d8a,0x1cd2196a3bc60,0x64730c05c145,0x8372cca601a5,0x8372ce0615aa,0x16c505c41146f,0x6433a00530ed,0x18b53841215e3,0x1455b083141c1,0x645390661dab,0xcb60dea2342e,0x1ac5196e411e3,0x83301ca3b1b0,0x645b80551d8d,0x836b807594ca],[0x8203a0d04b98d7916a28cee41605,0x2044839aa7952c58cc101c41c1684,0x2dcd391864c0a878c4102899c6a20,0x152d61dca43d66804031111687600]),
(0xe0c018c306226182d0c60e002315a9,[0x4733c8c6810e,0x128541c328044,0x10d73d4338046,0xa2240cc4810a,0x10d708e653c03,0xa022d493860c,0xe032dcf285ac,0x11a5ed82dca,0xb61e0578486,0x90a9656920e,0xd704cf4acea],[0x40442e0c4bcc238cae6a84e802aa,0x2c4ae0443ce3308ae6a84e820aa,0x402315a33b9044b16f8284e8228a,0x23395a23392c4116f8284e822a2,0x1406411614b98768c507a8318c086,0x1407609e36c1064848e5a8318c882]),
(0xe0180b8310e80c1e479400f9e00cc0,[0xa62354e02067,0xc5238ed0246a,0x1aa71106780a3,0x1a67140921d03,0x2038a0c22963],[]),
(0xe18019830c20cd8641ec0c31863300,[0xc51220c3ac20,0x8e50c0d0bd22,0x14470c090c1a2,0x1864140b0c0e2,0xa63896c0c10a,0x8353a016bc49],[]),
(0xe0600e1983340007987c3301863fc0,[0x1220c1c8180e4,0x10773586080a2,0x10e3b52230025,0x1b00808342847,0x4149c834360e,0x41824e823803,0x1070ba096b045,0x107030492ba06,0x10713a090302d,0x20808833b528,0xc50394f43587,0xc5731a77a900],[0x3506831e7704031254522c8d43007]),
(0xe00602e3442e0007c1e506cb81cc00,[0x412354e03c65,0x64138ad01c2a,0x1aa2382233c60,0x8d1b8a238026,0x10903e0c12961,0x2253928201e3,0x20c02d4829927],[]),
(0xe060186310223181d0670b08060cde,[0xa62216c73c60,0x1662b1a7181e4,0xab019e71b1a4,0x1001ba0a28886,0x120541a221c23],[]),
(0xe018189b00e20da85c00c8c207fc00,[0x224158482c6a,0x411b0ab04088,0x4122d0c2c060,0x4b0958480069,0x1050820a21c43,0x201408c52d09],[]),
(0xe0180b8110e80c3e479400f9e00cc0,[0xc52354e02067,0x833354e03ca7,0xc5238ed0246a,0xcd2b8e440069,0x14d71106180af,0x832b54e0bcc7,0xcd7140921d03,0x9441a659cac,0x1aa338834bca8,0x2203e0c1a964,0xea180222c086],[0x3dc78254c2906b119a1020fe82a14,0x1a04735057a96100c4961d1d08231,0x40cd639242a1e312d4101d1b08234,0x19b05b12e51de31040522126482b0]),
(0xe0602e0043e00e8606733001e7b300,[0xc54358e03ce9,0xe863a0a2ac06,0xc563d0e0b402,0x1496ace8241c3,0xe86954e33169,0x189280223c0c8],[0x3dc7830a41896d32901024fe81154,0x3e0e6b16a41cc31148102494815c0]),
(0xe0602e0043e40f0606733001e7b300,[0x1c83b586580aa,0xe873585524cb,0xcc2a5e238028,0xa6431ae03ce9,0x10e69cc55b00a,0xc54b06143c47,0xa63b1ae0bd09,0xb6a907241c3,0x1e9088c520183,0x41625e580cc0,0xc2a4e8140c1,0xa67b1ae12001],[0x41e941daa3148e60c4102c58805d0,0x21af5258b8148101cc31392a889c0]),
(0xe0600e19432433019e1f0001860cde,[0xa6625e440067,0x10771441625a6,0xc5621ee3b409,0x120440cc110e1,0x10e3b586100a1,0xe86a5c6130a1,0x1c869ca613001,0xa63b1ae1bd09,0xa6625e442c67,0x1c93a0cc080a2,0x1a94002232ce5],[0x21ed7258b80c41014873292a889c0]),
(0xec000398532130c1b074330e00331e,[0xa67358a08162,0xa67358b09d42,0xce2b58b10141,0xa672c4161daa,0x1ac538c54056f,0x16c50cc579dc4,0x20808a6434e9,0xa65b8e05098d,0x10b531ae195e4,0x1c56996a13001,0x20b530c521dc3,0x41680a64c1c8,0x16c5006471de6,0x41301ae820a7,0x1c03356a0bca2,0xc572c4051dac,0xc57358b08142,0x837818b41d49,0x53984163a0b,0x2b2a8ec68cce,0x22800a6438e9,0x41680a641dc9,0x72c16c110c1,0xc1ae077948a,0x6e5358b0bca8,0xe534a64096f,0x1ac338225bcaa,0x1011d0931025,0xc5081cd3ac50,0x1cd500a64096f,0x1405bc646a18e],[0x41ee6b16a48507314831012a80c70,0x2c8c4b4f0728a100c4f4190dc3281,0x110b498a77418f50c410349803290,0x35e84a9c43aca100c5061910c7081,0x29ab73ce86192310405240b608870,0x41ee6b16a4a0e520c410192b48a30]),
(0x98078120f00a20e2510070b6140fc0,[0x4168d8e39160,0xa05a5867a9a7],[0x19c441c432a54b831e1034d941544]),
(0xe0600c61833100c63074330e060cde,[0xec7b966080a2,0x1462ada46006f,0x1662a8ec201e3,0xed73d2230025,0x1ac03946115e1,0xa65a8ec201e3,0x223ba096200f,0x4101d0963a0f,0x8303566428a9,0xc56a9cf1b004],[0x2db0621c733d2520403128c803130,0x1d4f425cd5c1831148101847c7030]),
(0xec000cc060e01ccc0f054608819cf8,[0x2260d4b825e0,0x14312dec03829,0x2b509cc48de8,0x415b1281c14f,0x2252d8f40c09,0x1837802274167,0xa43360872407,0x80694e6441c9,0x1430acef4b982,0xc4680a7441ca,0x414ae0353008,0xc071ca47c1ac,0x7315ee20db0,0x1004a8ad11881,0x1437ac227258d,0x8524c4141a1,0xa4680c74c1c8,0xa0241c748cc8],[0x3886388af081485a60d1b0b480a29,0x18ea6250f1888d2ae01038b182e08,0x39e52016a399228046d6209d04229,0x4861350c038ef58d492c054842a1,0x39e94016a2906281c2d6189f85209,0x390b5092f0808c2b603398ac85221]),
(0x98078120f00a21e2518030b6140fc0,[0xd38d6183849,0x6f3a00151049,0xe040d300b542,0xa3698e972a0b,0xc5b9e231025,0xc74c16d538a3],[0x41ee6a5865a0833a841014eb41047,0x19c57b46a42d24130e1040b481145,0x21837b4aa32ce223921040b489045])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_41 : OK 16 L17.flatten (d16_2_41.map (fun x => x.1)) := bat_ok (by decide) d16_2_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_42 : List (ℕ × List ℕ × List ℕ) := [
(0x980780a0f00a21e2518030b6141ec0,[0x6b3b4412b809,0x1c068d8281025,0xa06c169198ee,0x1ed02c414b0e6,0x2093a9a541803],[0x150c535693c0c27b88100c9e41047,0x150958d8a3c0c07348f1046f81055,0x15cb53589140207a08730c9d01145,0x90c535692c0807b82730c9d09045]),
(0x980781a0f00a2162518030f6140ec0,[0xee1b4222ac10,0x16c6b926100a1,0x6c5b822311a5,0x1c068d86090a2,0xe41a00a0be02,0xb01b5473240e],[]),
(0x980781a0f00a20e2118070b6140ec0,[0x1a51a5c63ae00,0x6b6b926080a2,0xb3bda253029],[]),
(0xe0380c1b182980c67181360a01cc1e,[0x836a5ee428a0,0x12e220ad50460,0x83725e551da8,0x1c41a5e5501a8,0x8353d253b5c6,0x642bd2e3a9a0,0x8e1b54878125,0x145201e74b06e,0x1097354408062,0x1a94384121403,0x1ae215090046f,0x83429ae33d20,0x6e225e5431aa,0x83429ae33d30],[]),
(0xe0180f01443800f00c65303266701e,[0x1c51358f01027,0x64628ab725e0,0x647954b0258d,0x14d4006433dc9,0x20d398a240029,0xa84808382da7],[]),
(0xec000360472600360c65363a60401e,[0x1485a5cc181e4,0x20d394c408062,0x1c56896f3b001,0x10d5a8837192f,0x20d29c6409802,0x1055a40c241e3,0x100524c37c08c,0xe7b50a09962],[]),
(0x980b8180f00a25e0510060e6149b81,[0x2d5b125700c3,0x8b639e230061,0xa67342b82580,0x17912a1990c,0xb69d834bc45,0x436016d79dc4,0xe04c1e868945],[0x2d4d2380533d07824620b0f704511,0x354b3104848dc061cb078511c4521,0x21837b4aa32ce223820824b484c11,0x90c535692c0807b8e61849d04c21]),
(0xe0e0301863260027b194c038603fc0,[0xa65b58e3bd40,0x1cd31d4b788a0,0xc5531ae43d60,0x16e328ed004ac,0x1c62ade7601aa,0xce6ade5530e0,0xea7344130d65,0xed72de510cc1],[]),
(0xe98018180f203219e003c3c679801e,[0x1e41ad88300e5,0x10e3b58a7812b,0x1076b86f53169,0x16f680e8291c6,0x1cd580e80a9e2,0x12a73588080e2,0x226a4c55416e,0x647ad88300e5,0x1e400ce832d85,0x14e025070b582],[0x41ee6b16312928384062912b01451,0x41e941cc5239831040a6ac5c43441,0x412f31d010398a6948312c5c45450,0x21af525c52040730c4c5c12a87401,0x21ed725431040c594873412a87410,0x2dae7c1810148940c473291fc74c0]),
(0xec000c601f21c0c63074330e000cde,[0xea2ac64634cf,0xc72ae046006f,0xa622e0753060,0xea5998f180a4,0xa619d4f83164,0x1607a8a67118d,0x64500a64416d,0xe55982c241e3,0xea32c83600af,0x96a022241c3,0x16a780a67118d,0x22701287c1ac,0xc552dec21c03,0xa6391eb82803,0x10968022241c3],[0x3609538875bd03104053309244541,0x1d69431a2190ae3040a7c0ae08851,0x3d8e3b60852d2100c452188608870]),
(0xec00031807e07031bc1500f3e67000,[0xa41ae027802c,0x6412e0553020,0xaa58c8c0c1e2,0x145590416006f,0x836154b005f0,0x1451ad8f13881,0x412c16339880,0x641154b03c30,0xaa1adec08082,0x1c86a5407b0c7,0xa458c0c141e1,0x8724c7641af,0x14f031ae22d03,0x669d09141c1,0x1a03990e0a922],[0x3dc6292086354b4840311c97002ac,0x382a7820c3a4c868ca222c3d82605,0x354c7896331c85426010384745604]),
(0xe0601863c0280c6611ec083619b300,[0x41701e51b0c4,0x83141c851c20,0x8870c07141a1,0x1862a9e258029,0xa60bd4c72c40,0xcc5140b0bd22,0x8372007141a1,0x8870c226c007,0xc55300b0bd22],[0x220c525cf2b56101cc31109506083,0x410f2b56c525c7304031109508a03,0x3cd062d2a41da520403138854c083,0x19ea41db062d2101483138854c803]),
(0xe018181bc020c06186650a0396001e,[0x41541a941c06,0x67148f0b062,0x10d380225a9cf,0xa871cc10404f,0x1665006c83c88],[]),
(0xe18030604f24c3061e130c00618cde,[0xa0219303b068,0xe8200a653c6d,0x18333e09384a8,0x127341ec204a3,0x64400a66c0ea,0x107780a66918e,0x2002254b30865,0xa0498837a20c,0x5618e8491f0,0xf431ae308e5,0xa6ac41241c3,0xd538413bd68,0x5398836410f,0xa02190783c69,0x5398837a50c,0x8f28ce84b4cb,0x83800a65212b,0xe5322036288f,0x17094b7c1ac,0x811a9303acad,0x14f3b1ae28828,0x283b58f515c3,0x1b048483128ab,0xa6600e8491f0,0x107301ec1b8a4,0xc540064640ef,0x642b60b42927,0xc2be09388c8,0x834014d2ace6,0x83280e8834c9,0x1072a9ee23583,0x120341ec188a4,0x3291074a8d0,0xa3311e84b4f0,0x72a083634cf,0xa7419cc1c1e4],[0x2db0621e65148e38403124c80141c,0x35cf8298b4040311cc5224e28150c,0x356f32a0c4040e39483124c8022d0,0x3588741ea49cc10148312d0882430,0x39ac5a1f051cc310405224e282ac0,0x418f3392838c45229a102c5cc4134,0x3a0d5192838c4103d6523058850c4,0x414f3250e6948b6040311c9a850d0,0x3a0d5250730c4103d652305945104,0x414f325c86948b6040311c9c05110,0x11cc3156a4040980c4d3bca345111,0x198d3a50a70c4102de52405945504,0x39a983d6c5040521cc31210886430,0x2a08735e64840b6148311c9a8821c,0x41c941daa33d6100c45230588824c,0x320941de6729a520c4102c5cc8870,0x2a0e435e64840b6148311c9c08a10,0x388b5218628c498040d3bca348a11,0x41c8399aa4bd6100c452305948a40,0x35cb6293079cc520403121088a430,0x30c8539a74ade100c45240594aa40]),
(0xe018069b00e08ce85401f2f1964000,[0x6412ccc03c25,0x22230ab34060,0x4128208198e4,0x83c1ca09922,0x225920c19805,0xe54a1707082d,0x2512d071b604,0x415958439870],[]),
(0xe18030194c24c3018190cc01e7bfc0,[0x18b32930384a8,0x20d1254b19424,0x1ea3adcd30505,0x1c91c1ec09482,0xe07a0c56a98e,0x3490227ba0c,0x1688645c1ca,0x14f431ae30ce5,0x5598e84b150,0x1c92358f11c61,0x18b2be0938cc8,0x1b00b96a19c44,0x3710417a5ac,0x7520c573d6d,0x56190782de9,0x20808835b52a,0x83700227c1ac,0xc5600e84a9f0,0xe8500a66b16e,0x4168064541cb,0x77a0c56ad8e,0x3490416360f,0x83480227ba0c,0x6470022625af,0x2068864525cb,0xa0599074bd50,0xc5580e84b150,0xa6600e882de9,0x20808835392b,0x22800645b52a,0x107500a66bd6e,0x107780a67298d,0xe0520c57316d,0x2072a54b1982c,0x6b0a930688a7,0x60710417c1ac,0x1430adcd81c45,0xe2358f0a062,0x64081306b04e,0x64480226360f,0x2f1b1ae29c89,0x5618e84a9f0,0x1c53b58f52061,0xc53816a6410f,0xc2be09390c8,0x1201c1ec09882,0xad3b96a78503,0x64101cd4bc30,0xc5580e84bd50,0xc53818f5a50a,0xb2a930388c8,0x1811be09710a7,0xa42dcd288e6,0xe8301ec5b8aa,0x1e0431ae290e6,0x22800645b92a,0x22680645a5ca,0xd1396a21c23,0x101254b19824,0x41201ae82869,0xe92c1ec59861,0x107780a672d8d,0xe82814b634cf,0x41182096ac8e],[0x1cc1214434b1cb6aa0803d2ac0055,0x3a0d5256f4148101cc31305ac5500,0x2db04a9c879cc3114810305acaa00]),
(0xe0301e03c028846314c062531c01a9,[0x411ba073010f,0xcb629e580081,0x16a4b0f020405,0x1a2701072246f,0xac229e658409,0x1666160a2052f,0x806bd2573162,0x1023806e819a9,0x74360972c43,0x242bd4c72cc0,0x12052d0723605,0xd708a4425e7],[0x3043584508e62ac6973ca042231,0x40450d304156e11dac33ca0422a1,0x3c1029123405ac5a8473387a0c025,0x1e3408f02ad460b4896387a0c821])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_42 : OK 16 L17.flatten (d16_2_42.map (fun x => x.1)) := bat_ok (by decide) d16_2_42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_43 : List (ℕ × List ℕ × List ℕ) := [
(0xe018189bc0288029946c0a0396401e,[0x12e69422200e3,0xe51360072d21,0xa1125cd80cea,0x41720a7341a0,0x56b921188e4],[]),
(0xe018189bc0288009946c0a039e001e,[0x1aa2a46408162,0x185228064c06b,0x642adcd53c09],[]),
(0x81e1c00180d832861e1c0301860cde,[0x1883b4a6101c1,0x1071258d7b820,0x1a861dc6080a2,0x224258d7c0e0,0x1876a0c5081c2],[]),
(0x8f01c00018c1b02e0d85c63a60401e,[0xc53c1e220023,0x1ac5a90e10121,0x1ed5a8a248028,0x1f029c4121803,0x18f52cc048448,0x1a05b0a24c02e,0xa679c221c004],[]),
(0x980b8180f04a25e0510060e6141b81,[0xec1ac01115ed,0x1702b40770926,0x8b1b001119ee,0xc72a5cb53430,0x1c06348234065,0x40191ae7c188,0xa0825c63adaa,0x1a12ad4760d26,0x62c18e511a9],[0x198311d0523570485e0538a800455]),
(0xe0c018c30622058350c60e030315a9,[0x263bcab731a8,0xc13bcab4018e,0x20d4906258145,0x2243a0a7a403,0x6a4ba011200d,0x4e68ccf4a00a,0x149136041940e],[]),
(0xb061060180d80e819e130c0186331e,[0xc72a18e081a2,0x1f05a54408062,0xc5080e87b449,0xe8080a653450,0x1f04ac411a804,0x12c7b4a61b804],[0x3a0f5258b41cc3114810348c05130]),
(0xe0c018c30622058350c41e030315a9,[0xc96a96570082,0x1a873d4338046,0xeb2b1a60bc80,0x8d3144a3a40b,0xa45b5864a8e0,0x1652313030407,0x120541c328444,0x34082e825ea,0x207a16c1c0ee,0x1a8798623a9cc],[0x56483d2e0350238ca6530c00142a,0x2dc0621aa7c0e6290620a49543070,0x10b28a0d23c233394c49ca143230,0x3cf00a588009cd3146b228e985422]),
(0xe0602a01832133c0006433cf800cde,[0xa621dec5b860,0x8333167040af,0xa623cec0386a,0xea1b1702a486],[]),
(0xe018181b00e241b05a00c9c067fc00,[0x1656120278023,0x1a5201ee11c61,0x851b1c8081e2,0x6412cac6bc20,0x7329ee821a9],[]),
(0x8c064cc01ee06c300f054638e01020,[0x1435b1e270029,0x1405b109091c2,0x12e5b1a81c140],[]),
(0xe0c018c30462058350c60e030315a9,[0xc72358b03cae,0x1e43358b700e2,0x1a873d4338046,0x242c0ec4816a,0x10073d4338446,0x12c0ec4a16a,0x96a96518482,0x18732d0f28404,0x1300296519022],[0x396a7c0410152819dac310c041258,0x28ce83d2c1902241da0594828142a,0x19483b40112d83741e9214828150a,0x2dc33b5894182053e02290c043248]),
(0xe30013331829800f40c181e2ac4409,[0x1014b1af3816a,0x16a3a60c40026,0xec32d4980500,0xc74304a5c009,0xec5260132c08],[]),
(0xe060186313230181d0640b01980cde,[0xc52358b03c6a,0x645b12728206,0x835992d62805,0x1641b12728206,0xc503c8b4358e,0xb1b0a63bc90,0x14b19185834c9,0xea0402222503],[0x2db0638e67a54520403120c80130c]),
(0xe018189b00e241b05a00c8c067fc00,[0xad0812a1b844,0x222b6091ad44,0x20d4a96238026,0x222c08c52c09,0x1a022dcf09862,0x18156c51049],[]),
(0xe0601c1b602d0007c060c0c981bfc0,[0x14b325883c0a0,0x16a4a0e5830c1,0xc562c083b52f,0xe861a0958145,0xed7adc0290c3,0x12c51a082ac07],[0x8ac7120f329633b5010240840554,0x1d4b419ae610a31260103c54c4c44,0x38aa5b50c310e31260103c99c8544,0x38ea5990c690a31260103c9948c44,0x39e96a18b818e100c452281188d40,0x258e5a20f698e1014831282a4cc40]),
(0xe0601a6303230181d8030b01818cde,[0x6432cec6c0a0,0xc53b1c823c03,0xed1812a2b886,0x833b1302ac06,0xa601de81b1c4],[0x65509e45ba013a50d618c241415]),
(0xe060126303230181d8630f01800cde,[0x1276a841241c3,0x20d4a96410061,0x1e743986100a1,0x41729e93c1a8,0x1c20a9ed40127,0x4a0ba08680e9,0xc5611eb1b407,0x8359a0c69c05],[]),
(0xe0181f03602c4031ca00303266701e,[0x14b4248380186,0xa85246438190,0x20309ae5bcf0,0xa63c1c24840a,0x1891a9682c080,0xb6bd0413061],[]),
(0xe0181c1b602c4031c266060a06701e,[0xa85246408190,0x10e68022228c3,0x12c2296804065,0x834b0055bd48,0x644240c6954b,0x12c220aa0406b],[]),
(0xe0e0007983380027b07433cf800cc0,[0xc521d4b03c6d,0xc72b5647806e,0xc522da753c60,0x2068909241c3,0xc55a8e47b46c,0x1602a8647c0cc,0x416a483740e8,0x1077342278d25,0x22681281c1c4],[0x1d69431c653e0d10403214ae03051]),
(0xe060107b032900c1c87803ce060cc0,[0x486846474009,0x418292723803,0x6459a0c2a80d,0xe0729e5130c1],[0xd06696023b9e458409628f98101d]),
(0xd8060660f0033c1e0783f3f6180000,[0x4173c86580ac,0x1c2784a66106b,0x831150774026,0x95a9076c18f,0x1388836390b,0x22625cf39568],[0x3d8e6c10100c45229673248602407]),
(0xe0601e0303243161f8030031863fc0,[0x10e3b44a30025,0x223a8106910e,0x14772041041a9,0x22541a71ad04,0x1076b805524c2,0x1c869c2228146],[0x31aa825e871cc520c4102c6e87003])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_43 : OK 16 L17.flatten (d16_2_43.map (fun x => x.1)) := bat_ok (by decide) d16_2_43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_44 : List (ℕ × List ℕ × List ℕ) := [
(0xe300131b1829100dc0e181b2ec5020,[0xc33a8414ba0c,0x22715432400d,0x22341a451407,0xec4a9661c100,0xea80cc10244c,0x1c66804142889,0x412ba036a804,0x8d7150f12c01,0x41541c331407,0x1873260050d68,0xa4680225c1cf,0xe48296c0a0c2,0x12c41de030d6a,0x109331ab3bc0a],[0x1de85312410dae28570018f4000e9,0x4cd20e0f124e82ac0c538b2002a9,0x38af19e0c12da652121010fe81063,0x3d3042dcc31c856844a00d06810e1,0x38af19e0c02da652121110fec1161,0xccd5960f224e81040c538b8c12a1,0xccd5960f490e81040c538b801321,0x65509f009d286b0c45b8c241461]),
(0x83e0107b0ceccc667980000061b300,[0x413300b540a9,0x644380d4c0ea,0x12a38083289c8,0x14943c6e340e5],[]),
(0x83e010794ce8cce65990000061b300,[0x12a100a61a024,0xa61312b03c2a,0x834354e040e9,0x835410e0b402,0x22540cc22c03,0x14b309e90c0ac],[]),
(0xe600266230f3001e0663c3c618001e,[0x10c3aa024802b,0x14c4242203ceb,0x22531af39528,0x2261de941550,0x1070b0704ac4a,0xe81314982c20,0x1074896c0c140],[0x29cf6b2052040730c4942ccd8c803]),
(0xe060127b032830a1c87803cf800cc0,[0x6451d850acd0,0xea1904128206,0x64330ea040ab,0x832a96c0c0c7,0x675104130205,0x60240cc0ad42,0x1206a0417c1cb,0xe41a85028026,0x224ba003a90d,0x2020054449c68,0x22041a919d04],[0x1d4b419ae4c1e31308101454c1047]),
(0x81e048794ce4cf00199cc00061b300,[0x64431ae4c0e0,0x414b09028066,0xc224e881862,0x12033041390a8,0x413254c5c0a0,0xe81b92c03c8d],[]),
(0x8f80419833f30c060180f0f6183300,[0xcc2ae0270029,0x1075b1ea08122,0x2262e06400a7,0x12a2b80d63ccb,0xc55380d6412b,0xa66412e13561],[]),
(0x83e040794ce4cf00199cc00061b300,[0xa64b1e8100e1,0x836260240027,0xc54bc4b3a808,0x646410e0b402,0xc512d8903c2a],[]),
(0xe018119b502e001e4784033e66001e,[0xe20c1a6580ac,0x22328f0030ae,0x1a62b8e218024,0xc553a0220023,0x415199071c05,0x18b3c1e90a002,0x16c01d090c1e2,0x1c400ca6429af],[0x31ae4bd4b41cc5204031410742a03,0x41277358a33d6520403120c648330]),
(0xe0181c03182940c66380360a01cc1e,[0x12f281c413461,0x1a073d0409862,0xa8024221ba04,0x1006a5621c024,0x1e903822234a3,0x83735480192f],[]),
(0xe380119b0c28c007e060c0c1e7b300,[0xc54300b4c0ea,0x60690415c1cf,0xc53a96c4c101,0xe83256c03caa,0xcc3a9602c109,0x12b3a0c56818f,0xca2a588080e2,0x53410c0a962,0x169431af30ce5],[0x28ec72606784085948313456011d0,0x360a7b90c4840520c4732ccec23c0,0x2a0e5b1ed4148730c41024cf449c0]),
(0xe0381c1b602e0031c266060a06701e,[0x8c48c055bd48,0x128501830ac82,0xa85246408182,0x8c48c0b2bd0a,0x56b883129e1,0x835b1af41409,0x223ba002a8cd,0x16503d2c68c87,0xc7680227c1cb,0x55398313c81,0x832bd2c72d4d,0x1ae03c27194c4],[0x38aa5b50c2193078c4101c99c1113,0x1827434a0590707b1424b8a981115,0x2da553089439e780c41018cd0221c]),
(0xe3001181132830b87604303860331e,[0xc509dcd02450,0x413360702cae,0x4d3840f33965,0xce6952812801,0x1c60152813541],[0x29ac82dee41cc520c410246345140,0x41e572d0d51123130e10190c45144,0x3d4e5990d6412100c4521cb385540]),
(0xe0601c01132830b8760430c9800cde,[0xec5c1e220023,0x1a079c412a566,0x10973546100a1,0x1e06b96133045,0x16a79d8124043,0x84ba0153045],[0x1ca6821ee20c4d5040962c42c5051,0x216d831ee524c520c4101c62c5070]),
(0xe0e0107b032830c1c87803ce060cc0,[0x41402046a86e,0xc5531c723c03,0x64540cc12c01,0x1ae3bc4932005,0xc55b1af19c04,0x80c1a91ac44,0x22725406c0e8,0xd724cf42ce2,0xe69c413292f,0x228214303889,0xa0331c75bd44,0x60240cc12968,0x1cd09d0933c45,0x5331af22cea,0x32296c09a02,0x10a20c222ba06,0x83040cc12968,0xc53bd4d62dc0,0x1ae03c2931d05,0xc5531c7181e4],[0x20902b04d3a960325c30bd13c2215]),
(0xe0e0107b032830a1c87803cf800cc0,[0xc559d847a86d,0x6451e0228026,0x8a19d86100a1,0x642a96c3c0c1,0x3240cc0a962,0x14021cc513861,0x64330ea5c0a0,0xc55806c7a88d,0x1206a0225c1cf,0x414ba006a907,0xb331af220a3],[0x38ea5990c4c1e3134810149941047,0x2d8f534d04a0e3114810391d42270]),
(0xe0381c1b602e0029c266060a06701e,[0x1ae2bc4719804,0x1285408c0ac02,0xa06b8640a9e2,0x2271d406c0a6,0xa4244119604,0x1265406c12d01,0x16a4248309590,0x834b0a043d4b,0x83780ae629ab,0x94286411590,0xe694227a8e4,0x22301c7815a8,0xe6680227c1cb,0xd3b96f110c5,0x413ba002a8cd,0x64625e04156a,0x18b4006483d26,0x18802d4482466,0xa01392a3902d,0x1004b0502194b,0xd73c643aca6,0x140225c560868,0xd73c47198a4,0x811a5c54354b,0x12e694411a8e4,0x1004a96c0c082,0x620b92a6a0a6,0xed301c15944f,0x1c94286409582,0x1004c0226194b,0x14b4306433d30,0x128501830ac82,0xa669c415c1cf,0x1cd280e121843],[0x3dc7440853298b48c4103524c0313,0x3ced71483429893400112cffc10a5,0x24505998a794ed201011b8f7c1115,0x1de8531266b8a41845002cffc1485,0x39e6531693a2042840313524c221c,0x92f29da482ccc50460438f7c2285,0x1cb062dee5186940881034d006824,0x14ea30d288316f70402234d008541,0x10e92adf0428cd704031302b4c210]),
(0x1e0606783cc3cc781e0cccc0003300,[0x14c4adee081a2,0xe00a0a624043,0xb0b14923843,0x12a5b1ee081a2,0x1ae5b1ea18124,0x15886452189],[]),
(0xe0061701052260239c61b9b08c5020,[0x1467250c6c007,0x1e6038224b48c,0xc76b80252029,0x2203ced2b864,0x1c33b40153c49,0x10933a0c3a881,0xa023e0b10d81,0x1d0330e942d44,0x603b6090ad42,0xc8010e28382c],[0x19c23946b83c884a9a1030d942928]),
(0xe0381c1b182980c67181060a01cc1e,[0xa8729a909062,0x64735482812f,0x64725e5401aa,0x1220ba0a2810d,0xa84b5c220023,0x10e4a9a220023,0x224b60072d05],[]),
(0xe300506018c84c89f066060a06701e,[0x645ba056280d,0x83735485812c,0x10552483101c1,0x6e229a82a580],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_44 : OK 16 L17.flatten (d16_2_44.map (fun x => x.1)) := bat_ok (by decide) d16_2_44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_45 : List (ℕ × List ℕ × List ℕ) := [
(0xe0e01c1b032830d8760400c8060cde,[0xee6a5e6100a1,0x224ba0868147,0x224a0ed801ca,0x109129ae01830,0x1cd31d09784a0,0xc5725e7501a8],[]),
(0xe180181b0c20cde07863030186331e,[0x223a1ca30125,0x14973448180e4,0x413a4c55410e,0x1c74a06d0bd42,0x1490ba0041047,0x22428c0740e9,0x1493b80d11101,0x1ca4240d110e1,0x836812a5c1cf,0xe80b8c053c49,0x41300e8638b0,0xe8138c553c29,0xa6600227a20b],[0x3e0b6290d70403114873248c015c0,0x214c73d631412521cc10349482843,0x360e7a189504073148312ce282903,0x296c6bd0e48403114c7240fa02905,0x29ac82de7314831040e42464860c1,0x25cd831eb51cc520c4102066870c0,0x302e7c1a31250521ccb5001088303,0x3cf04a96310405231c66a11e08305]),
(0xe0185c0018c9402e4d80363a60401e,[0xce235487b060,0xa63be0220023,0x14d221c903066,0x644a9a8019c5,0x1c04916d2bd03],[]),
(0xe0881c1b062860f07c004182819cf8,[0x12d7206230027,0x224ba081814d,0x12e1354819820,0x1c9429a708cc2,0x14943a0238026,0x1ae4a06238026,0x224ba0a1b10d,0x14641e044940e,0x1c94340238c26,0xc7721e0491aa,0x148724860c0e2,0x2913a0a69503],[0x1d2d10c857196c53e01020ae083a0]),
(0xe098119b602e001e4784033878001e,[0xc553a0218024,0x6473546780a7,0x14d3382221ca3,0xd3b883119e1,0xa650c4e23428,0x1c0234c578867,0x64719e02a1aa,0x22680a63c1cb,0x57284624023,0x642b9096bd46,0x64781cd494e8,0xa2c088124c1,0x145339030b082,0x1c81a9e92b086],[0x41277358a799052040312cc64230c,0x3dae429698306101cc5208c8c82b0]),
(0xe0065c001508600dc366078a819c20,[0x227354900d0f,0x1b05b003424e6,0x1006a4cc74161],[]),
(0xe3001383032930d86e00303860331e,[0xc57354810121,0x1c64940768548,0x1a01396f32025,0x1c62b54808122,0xa64b80d50907,0x22680a67c1cb,0xce6954909d02,0xe533a0148c4a,0x1c64940d50507],[0x10b0638c969d0103d4312d1902344,0x3d4e5990d830e100c45224b382b40,0x2c687c12e63541014873090f08270]),
(0xe018119b60290019c87803c998001e,[0xc52354e0046b,0x22818ea2b808,0xc11140d521d0,0x7729e30b082,0xa6129ae01030],[]),
(0xe0381c1b1829808e7181060a01cc1e,[0x109129ae81020,0x1cd2150978460,0x480a9ae60130,0x416a560740a8,0xaa4806411dc1,0x64725ed500a8,0x41724086c145],[]),
(0xb18308c031889a83171d82101001a9,[0x1ac384850390f,0x1854102d338e0,0x221bc065a907],[]),
(0xe0605e0043cc0c19e660c001e7b300,[0xc5525c70b502,0x10e3b546580ac,0xca2a5c8080e2,0xe83392a6b0a0,0x20488642be06,0x107329ae4b0a0,0x10760dcd81569,0x1c0434a65bcec],[0x3d2e42d90534831040531d24c8341]),
(0xe0385c0018c980364d81363a60401e,[0x1c92354803065,0x83735482812f,0x83725e5401aa,0x12e220ad52c60,0x64721e0519a9,0xab6340e13d21,0x18b6a441740a8],[0x3d2e42d90690a638c4102924c7410]),
(0xc186c1850c0f03e001e33331863300,[0x10f3b96a10121,0x4c00483335c5,0xe0bce822843,0x12a7b968200e3,0x5698228218b,0x14903ce81b964,0xc1348334025,0x227b9a443067],[0x2d0f825c1031a521cc31290f02843]),
(0x8c19c00180c780a83c1500c381cc1e,[0x16053da311481,0x1ec5814222023,0x1ed2ac2222803,0xac581a224023,0x180534c31388b,0x1457ac221b404],[]),
(0xc0381c03182940c67180360a01cc1e,[0x1e86b8c408062,0x644a9a8299c0,0xad0bd2e0104b,0x2d009287ba0b],[]),
(0x8c06436183f830098c0506fbe04000,[0x64114c70402b,0x22218a70346a,0xa610da704024,0xa638a0468061],[]),
(0x80c65c0078ce0c0dc2e601828c5020,[0x832bd426802e,0x89020418194b,0x6601c41625ed,0x605158e0b602,0x802be0d0adc2],[]),
(0xf00205c0c18899e054218380d281a9,[0x1cd395eb23008,0x8572167341a0,0x1c5434c123007,0xa472d07641a0,0x78112b43445,0x187691e0289cb,0x1a071c285a4af,0x605082f33130,0x144394504196e],[0x30c92bc8d70e0a3a04102c8301550,0x198740e020bc80495ae52c830244a,0x20ec725a38002f3144b228e686442,0x21c5691838002f5a84732482c7440,0x390b50022391862b4707a482c8458,0x1d06280225a5a4638707a8e688550]),
(0xe018119b602d0019c660c3cf81801e,[0xce2b54218024,0xc513a0a69c20,0xa67354220023,0xc53ba0a20803,0x833b96f2b586,0x836b96f31c05,0xc53ba0118944,0x22541c6480a8,0x130520ec0ac02,0x140141092b026,0x22519002b60e,0xa6734e410061,0x16c03e0919d04,0x1c03348313ca1,0x83734e502ccf],[0x34c4724aa81d0103d6313058c2344,0x410f7358629d245040312c4cc2350,0x31a9720e653e052040312d0746340,0x3e0d618a45a923138e102126c8074]),
(0x8c19c30180c60c89b011060a06701e,[0x1607a8a30b482,0x1407a16121843,0x6402d0a2bd8d,0xaa02c221bce4],[0x3e0e52d8d3990908c45200af80aa0,0x3e0e5a9ac3852830c45200af81450]),
(0x80c65c0078cc1c0dc36601828c5020,[0x6849d425802c,0x16c3a5a8040c3,0x84a8c18104c,0x645140e13e01,0xc03a1ed11169,0x73098908d0f],[]),
(0xb019038600de02a00787c33e60001e,[0xa63b60220023,0xec69822180a4,0xec334640bca2,0xc538483831a2,0xa63b5c408062,0x531c221c1a4,0x72b8501acc4,0x1608292813dc1,0xd2b08313cc1,0xc76940413861,0x1207214b1be04,0x16a8012813dc1,0x1287016a1be04,0x41600a6541af,0x64600a67b9a8],[0x34eb824cc2a90100c4473c9701541,0x2ced824aa33101011c313c9701544,0x28a94418e5b5e730c4101092ca070,0x1de822d85699d048403128b94a150,0x21e722da6615d048c41028b94a450]),
(0x80c65c0078cc1c0dc2e601828c5020,[0xc7425ac08162,0x124020228194b,0x8c42d503392d,0x414180753d24,0xe04986263c2b,0x110cc72bd2a,0x1063ac416112d,0x1a022cae33e08,0x10f2344159ca6],[0x1dc91bc4652d8d820810149e400ab,0x15c91bc0452d8d820263889d010a9,0x28eb7b1a9720a681023100c7014a8])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_45 : OK 16 L17.flatten (d16_2_45.map (fun x => x.1)) := bat_ok (by decide) d16_2_45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_46 : List (ℕ × List ℕ × List ℕ) := [
(0x83c0501878c91c2a4f1801828010f8,[0x416214649c0b,0x18f4340b23926,0x4149d861a900,0xa80c8511dc1,0x83344c22d2f,0xa83248d3bd81,0x41619683812a],[0x402311ec494706b9483ac7d008a9,0x106553c463a2096adc103083c0a23,0x41e6410071892c2ac2e6a8f500a29,0x158d811cf5a92839861008bac1930]),
(0x8780e004cc000c1e0780c0c679801e,[0x1220a8a6581ec,0x12c5a907081a2,0xe86a40a1bd8b],[]),
(0xe0c01c3301a818f0700601822c45a9,[0x242b1af8016a,0x14b6400120ca2,0x12b00da7104d0,0x16e7b404094c7,0xe46980b709e8,0xa805092b86c,0x1408112863845],[]),
(0xe30010db062860c1c0f806088ddc20,[0x64814225a54c,0x832c1225002c,0x684b4a27802e,0x22015a920d10,0x122405ae20c05,0xa22060a48c08,0x22195a98200a,0x642a9228002c,0x14380022638a7,0x86a4cb711e2,0xc059d0f639b0,0x4814cb1218a,0x1a04396611de1,0xb79928391ac,0x2040296c114c1,0x224b8806a903],[0x1061398457a1d0581aa624a782245,0x25067b8ea2c1a25906103108c4914,0x39493958643c8d18a0102cb189007,0x384f51e0c020836852532ce8c9045]),
(0xe0c01c3301a818f0602601822c45a9,[0x4832d23240e0,0xe469808589cf,0x64140c86016a,0x16941e023006d,0x6412d5003106,0x3488303b146,0x74982e1bda2],[0x38ab20d4d6184f8212708103c04aa,0x15c63a46452d8d821e00889dc14a8,0x1d242b86652de08218d0889dc848a,0x3dca5b128800e6290620b520c9488]),
(0x83e1c00070d83286187c3001863fc0,[0x12c3a041301a5,0xe84984d2b00f,0xe8135e90142c,0x1af3a44128d06,0x1ed3a12228026,0x12c3b4c510101,0x943c22290e6,0xa63b5e86012e],[0x1da8624cb54083115c103c4104154,0x1de8824cd51161030a3138b944544]),
(0xe0061cc3062850c1f00036088ddc20,[0x648140b50589,0x10b01022334b0,0x41495a402d03,0x16a83003314e4,0x41695c958d04],[]),
(0x1e0660783cc3cc781e0cccc0003300,[0xb0b14923843,0x51190753c29,0xe0120642c026,0x1435a4226958e,0x12460c2271d6d,0x4d5852a19584,0x4d6046451d69,0x205892a19984],[0x256522a0730c4c7a1a10386e40417,0x292732203131cb6840523c92c0453,0x2d2522a086b1e311cc10386e40543]),
(0x80c65c0078cc1c0bc36601828c5020,[0x1883352b240e0,0x832a9e28002e,0xe6425ab08182,0x120428e160c50,0x2010cc72bd2a,0xc83b0415912d],[0x41e628ce26b9894288102ceb400ab,0x18eb8146f4a9c222181034d980aa8,0x19ca810477946d5b1200a0b4810a9,0x39e569d902194b4a023100a6418a8]),
(0x8c184d811f38c02630140038600cde,[0xc521d095c060,0x83328eb03ca8,0xc54308a4ac10],[]),
(0x80c65c0051ce0c0dc36601828c5020,[0xc33bd226802b,0x683a4015a84c,0x100398416112b,0x16c49e0033468],[]),
(0x80f05c00550e600dc3660030e19c20,[0x6e835425802c,0x18b41a0e4b407,0x18b49e0343406],[]),
(0x80f05c00544e600f43c60060a31409,[0x20642c4e4b40c,0x1e82180e3ac45,0xc379dcb2a1a4,0x16c3a5a034028],[0x2983485c8800ed591e2298efc24a2,0x2080584ea715ac4984f80cdc824a8,0x25035382c3b600591e2298efc28a2,0x2d4041c246b1c54984f80cdc828a8,0x3e04408204b1cd19ccb514ee02ca0]),
(0xe30010db062850c1c0f806088ddc20,[0x4150c8572600,0x22215a850130,0x222a92883883,0x1c4408c00a9a9,0x83115504b020,0xd4b96f09d02,0x22215c980d0a,0x128134a472c20,0x6a80022638a7,0x642a92161c50,0x101111cd81925,0x242896853530],[0x41ee62502398a45346102c584120b,0x41e961907188ab0102e6a8f701229,0xd627954e4a1ac81cc1010ad0900b,0x30670a5c02c10d119e45a911c9029]),
(0x83187019473e000e0c05003267fc00,[0x222154b6c060,0x1aa0820e21843,0x4122da50406a,0x14112dcc22203,0x602150912ded,0xaa5892480061,0x2282da55100c],[0x25e2741aa3a08b614c100c5802207]),
(0x80d85c00570f8031ca60c03260401e,[0x6449d6603d05,0xae135507b020,0x645a1e661c09,0x1006246451970],[]),
(0x80c65c0051cf803c4a8031828010f8,[0x168019812244e,0x641dc413d41,0x415a5e661c08,0x4149d661bd00],[0x2d50410e06352e285e2198dc404a9,0x1401525cb63487441e2198dd024a1]),
(0x80c65c0051ce0c0dc2e601828c5020,[0x1e80182259c8e,0x16e21a086b00f],[0x41e531c436b9894288102cea400ab,0x2090584ea2b98d101e930cda404a9,0x2983485c8800ed788cb214efc20a9,0x396769590491ea4182310094024a8]),
(0x8780607bf0330c1806033331863300,[0x4c5849040067,0x16c209400a070,0x6c22c4149e0a,0x228398428066,0x203090ae5b44c,0x307086b33085],[0x35f0639010148a59cc3124c8c8413]),
(0x831851805f0ec0a1f064c008000cde,[0x83330eb034a8,0x8758c057a4cd],[]),
(0xe0181c1b04e80cc67001c60a07fc00,[0x22215095c060,0x641256543420,0x222256504068,0x12b1148303430,0x64425627142d,0xa8224220406d,0x1200a0838384a,0x522c227b06d],[0x1061398455320e4bd0b034a780455,0x298f4388b814c7684031252289110]),
(0xe180386203f031e018633336183300,[0x4c0c1e6180a4,0x22641e6234a3,0x7120646a82f,0x412259041467,0x14940064740ed,0x149180e85b490,0x417950730dac,0x417b58538cc8,0x17890730dac,0xe0521cd23d23],[]),
(0x83e07019bc38c0e0019000c1860cde,[0x1093ade6100a1,0xe81254b69420,0xb0a9078184c,0x1495a0c5100e1,0xa0518e81bd64,0x1283ada228026,0x1233bc2d2b906,0x2252da8824ec,0x1eb09d8a49848,0x414b56774100],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_46 : OK 16 L17.flatten (d16_2_46.map (fun x => x.1)) := bat_ok (by decide) d16_2_46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_47 : List (ℕ × List ℕ × List ℕ) := [
(0xe0601619432830e1d8700301863fc0,[0x1071354e49820,0x41541c8180e4,0x223a9304106e,0x224293070ce0,0x107129ae01430,0xa60358f3b968,0x830258b141e1],[]),
(0x81e05818fc0ccc1e07e0c0c1e78000,[0x22480a661150,0x12a6002241a0b,0xc5100644bc2a,0x14962c4141607,0x1864942240d47,0x1496410709562,0x418012a2198e,0x228394919584,0x4180d4971584,0x14961c4159608,0x14d6250781561,0x120628e809962,0x1496050781562,0x2080883499ca,0x2282483519cc,0xc4c10b13541,0xa61012a22023,0xc55002239128,0x23209b02a5c6,0x2028883540c9,0x2001308e53429,0x1202a9070b0c2,0x295097028d86,0x647002269a0f,0xa11198a19d24,0xe9429ac30565,0x23111902b5c6,0x1075812a6998f,0x121129cc29e06,0x221c0c9228ae,0x830820e33445,0xe95220b2b586,0x1075018b33525],[0x10a8598e1025e31358e540e900075,0x18a75910e53583125e1040e900174,0x3e0761161019a3124ae5210d40845,0x218f6aa0730c4e4948102cc7c2813,0x10ec6a5c10194312ca87c11642845,0x120b63cee524a3119a10210d48144,0x24ee691887aca3119410411648544,0x29906a1e10148e48c4732cc7c8710,0x25ec6c0ee514831040642d15c9901]),
(0x80f870191f3830383014033e60001e,[0xe62ada218024,0x225a8e6600b0,0xc552c8311c01,0xa611d4b0102d,0x1aa1020e2a026,0x1509d02b586,0x64780a64ace8,0x1c72b46f124c1,0xc55a8e30bc82,0x22540c57356c],[0x3570619e75392101483120b5422b0]),
(0xb031270006ca0e41e0054f80819c20,[0x1a72ad861b880,0xe62b50b0388c,0x16c2b4e603883],[]),
(0xe0601e03032c3061f8030031863fc0,[0x1c83b54228026,0x10773526080a2,0xd1396f41827,0x41800643bd68,0x107729a104049,0x20450c0c12d21,0x49541c8180e4,0x10e3b526100a1,0x10703a0a30525],[0x21eb638c78254520c410348b41443]),
(0x9039890110ca4d31c79004cd88001e,[0x41516064240f,0xcf514e220023,0x415c1e742809,0x1490960603848,0x225a0ef82809,0xe553cc30ac82,0x63a9a40b870],[0x1d306998b43dca20c4101521c0233,0x1c047186a1242c595a87c0a740235,0x1c4d718aa2246c584087c0b5c2231]),
(0xc260161b00ec0c7858030c0186331e,[0x12d7adc430065,0x41300e84c0ab,0x12d7b96619ca4,0x1805a4830a9e2,0xe8300226a8ae,0xb831a313c81,0x40484a66216a,0x107100a68342a,0x97b98432865],[0x39493958658408791a3140b180515,0x21e97320d58c4101487328e280d03,0x398d43e0958c4731481028e284530]),
(0xc0e01c1b00e90cd8680300c980331e,[0x169409a6080b0,0x1074994270025,0xb641e313481,0xe073d4433065],[]),
(0x93c03039e1e61f00030181830ffc00,[0x430a60b60148,0x12852c6238026,0x109504e61b162,0x624840c5150b,0x435841049548,0x411b2044b8a8],[]),
(0xcf00c03e060180300f07867ce001f8,[0x430ae0d7018a,0x435840e61d4d,0x620ba07580ca,0x16a6346240409,0x62704e65c00a],[]),
(0xc4c00c3807c87cf3ccf801830c6000,[0x620a547800c8,0x624041031527,0x221c1444b0a8,0x10930da00c0e2,0x433840a414c9,0x2238dea494c8,0x430aa0530087,0x2330909540e4,0xe8324436802e,0x23408c782924,0x6d0892821cd0],[]),
(0xbc0102318c06a0b831141068a41789,[0x411b607595cc,0x6d12dc76040a,0x1ab62820195e2,0xa0384c95be0d,0x1405bc4c321a5,0xa2019ab828e8,0x21b20e6a08a,0xa0498277ae08,0x823e065152c,0x1cb1882763604,0x201b607615cb,0xe08d30690ec,0x7804c51ad2e],[0x4032ac8613dca4a2076b0f0c022e,0x125804cb611ae10cea43d1cc0466,0xd8f31d4b6844e80109214b480626,0x15cf030c7484888354b10c9b8062a,0x40a3bca41360672d091b0b780662,0xe4494233384d521ec5c01e83882,0x29af58e07488ce005042b0d348446,0x418079469134875b941418f9c8462]),
(0x918588010948a996780111258e400d,[0x417b0c02ace8,0xa743001735e2,0x1404b8c440a07,0x12b5ec1a170,0x1e0288644296c,0xe56200e0b44f,0x1ed00588594e3,0xc523e031056a,0x4819ca58923],[0x340a314e3121ec838815a4f644095]),
(0xbc01038183023ca61074033e01b300,[0x2242a047806c,0x224118f18150,0x4142a036148f,0x14e605a6400a2],[]),
(0xbc01026184c0cca1941403cb90001e,[0x83515ab01d86,0xad52c0361c8f],[]),
(0xbc0102398c02b03a31140078640ec0,[0x411916a8300e,0x4170d8482807,0x223b96d83003],[0x10625316d3c1e54b8c10207f4020f,0x10206b98580c485a9e931ce94022d,0x144e801645242f199876a0da4028d]),
(0xbc0002398d02b0b831140078640ec0,[0x2250dab21d80,0x226346b71d40,0x1e3419802ac8a],[0x3e0a0b8ed188045a585320db4022d,0x28ac135e75b903240c1024b4c0a8c]),
(0xbc0002398d06b0ba31140038640ec0,[0xc8190a903e0a,0xc9814883bc60,0x1ca230024342f,0xa4199285be0a,0x140230cf0ad02],[0x25c01342c2c1e720d0b5187d0022d,0x18a22406c3bdc95a90103436802ac]),
(0xb80302318c06a0b831141068c41789,[0x6d5b0e11380a,0x140609eb219a3,0x1a36082e59c0a,0x54982f3ad10,0x10238c911d03,0x147008ab199b0,0x10499c438905,0x1ca1b2040204d,0x1202a0f00b8cf,0x50bceb419a9,0x6d588275380c,0xa1116c83c66,0xa5bc4c291a6],[0xc82619203950a7c1ae0ad1200622,0x39637a124104066c0e5530b80062a,0x35ee2a8c8608e458c30024f180632,0x412b0bc4a390c0715036350080a8c,0x82f2a9ac19cd0721640248341612,0x360a3a0a41040672de91b0b804622,0x35ee389092902b51a030308144a0a,0x28c0808692902b6bce87308144e08,0x346e501e83c12b104c5230e685290,0x38ac43c6a390c0824225b50085a80,0x824300a83c12b68d4f730e68828c,0x39005a88c19cd0104ad7a48348606,0x2c600aa08608e46bca6724f188622]),
(0xb80302318c06a0b831141068a41b89,[0x6d6082e51c0b,0x1415bc6d30185,0x2a5b4c563ce3,0xea58043341a5,0x7286095b8cd,0x1ab530af18402,0x934027438a4,0x6d62dc151c02,0x37082d830e4,0x533ce143569,0x48206e4b046,0x2004244e31c85,0xc9014883c1e1],[0x9470b8a62016f4258d1c0e88062c,0x2209215677298010c2f3351241292,0x82f2a9ac19cd0721640247ec1612,0x4001635441b902399657a4a041a82,0x34607aca9129813c08871855c4e08,0x346c781483ad30104c5238ebc5290,0x40606354513901399647a4c245a80,0x824300a83c12b68dea638e68822c,0x4473010a625637ba05234e748612,0x829515003b48b831e61b8ea08624])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_47 : OK 16 L17.flatten (d16_2_47.map (fun x => x.1)) := bat_ok (by decide) d16_2_47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_48 : List (ℕ × List ℕ × List ℕ) := [
(0xb0610e018c183286181c030185b2c6,[0x4105307adca,0x1a6430050bce2,0x188334070b8a2,0x416a1e672d89,0x223312d7b90a,0x2233d0c5b9aa,0x41619c87c1aa,0xcc6bd012a840],[]),
(0xb0610e018c183286083c0301a53685,[0x1611a93078085,0x4743609601c6,0x130711021ac01,0x453316a681e8,0x161190af80149,0x12e0c1a71a004,0x4533d0d5818a,0x70010ee5a42a],[]),
(0xb0610e018c083686083c0301a53685,[0x453354b601e8,0x2b1a9302808f,0x10d3b12e30805,0x209711020ac03,0x57b06131d4d,0x150d8521df0,0x457980c6a14b,0x2030a5443ac0e,0x612020951dcf],[0x386b618ed500827851049478806a2,0x8a90adc4181ed640e64289f8150a,0x1cc55a58f829c4188206a07a0450a,0x1d8a13e0132c89021c36945b4540a,0x15047882082563628ed3387145502,0x29e66082d381c34c0a822c7088682]),
(0xb0610e018c083686183c0111853685,[0x62241ea4856e,0x628100a4bd6e,0x10d619c23a405,0x7720614960d,0x1615c750d0f,0x1a62b16f40807,0x4322dc95360f,0x203010ee5242b,0x453354b601e8,0x14b03e0428866,0x10d3b12e30805,0x107038ac83429,0x232d09541af,0xc50316f43547,0x1c03a0706a42c],[0x25cf6360642d4520c4101ca100aa2,0x29a3584ee411e2600b0498dfc380a,0x38cd5948a3818878470488d4c580a,0x2d4012505231a171a0f19cda0680a,0x2d4049448231a670e0f09cd88700a,0x25c0134907ad41614e61a08307802,0x3daa8002c3208b3a465138d6881a2,0x20ca291ac1bce15b80914112482a2]),
(0xb0610e018c083686083c0311a53285,[0xa26ad86429e0,0xcf629a22ac01,0x16153e0328086,0x14f0948362c06,0x10d3b12e30805,0xc28507538cf,0x18b308ad521e0,0xa061d4168cc8,0x1a62a1eb3880c],[0x8a90adc4181ed640e6520bec06a2,0x3906780702a584584ea134e10540a,0x186e441e0488245958a3b4d1c5422,0x39e742d490c044014c3634e105502,0x10ef0b2021812d7214b314dd48682]),
(0xb0610e018c583282981c030185328d,[0x1813144f429a7,0xa233d0d5818a,0x181315a77810a,0xe2438cc481b0,0x14f598820b005,0xa13016a38de8,0x12080d072382b],[]),
(0xbc0102618cc0cca9b01402cb90001e,[0x1465958378082,0xa059de222423,0x559cc124043],[]),
(0xb0610e098c081686183c030185328d,[0x18833427138a0,0xe1401c928e06,0x2d4312e300e5,0xa0328e158d8f,0xe1438a080d89,0x1076b12e30405,0x35a9302848f,0x1208396443467,0x1c9820820b407,0x62241ea70169,0x2090396438861,0x47438cc481b0],[0x41e022c2973585508e61a082011a2,0x1d8a13e0132c89021c32b45b414a2,0x3906780702a584584ea688e101582]),
(0xbc0103198606503c141402386210f8,[0x1681a92f29180,0x832be095810a,0x12a7958320168,0x1687a54500c8c,0x227198d82807,0xc7801c223425],[0x10d3054f82dcc2086549cd300615]),
(0xb0610e018c083686183c02318532c4,[0x2d330023b9e8,0x43229d05802f,0xcf5316513401,0x43241ea70569,0x7415c960da6,0xcf608aa02c2d,0x70010ee5052b,0xc50354f43167,0x14b03e0430865,0x1a62b16f40807],[0x106d3840c519c24960f5a088c600b,0x1cc1694507b14458d2e020c006803,0x10a25a18638e000a5cf534e9880a3,0x148171d484b580119f058cd688223]),
(0xb0610e018c583282981c022185328d,[0x1a5385864bd00,0xcd4302503ce2,0x223016a6c1e8,0x1a72a00c4b8c1,0x161516037a406,0xc50b54f3b168,0x104b96438868],[0x25cf2920042d4d608e61848280271,0x14013c08650d024b56e7b07cc02b1,0x39464ac2c80c4f4140d390a9004b1,0x44a418038258e23da72ac5f40591,0x140312888704ed32df062455c5111]),
(0xbc0002e184c60c31941402cb80401e,[0x642b0ed53960,0x6469dc62c00b,0x20b3944920023],[]),
(0xb0610e018c581686181c022185328d,[0xa13316a401e7,0x1864342503ce2,0x2d614e87a4c0,0x22329007c18b,0xa233d0d5818a,0x14b03e0330482,0x453316f4014d,0x10763425724c0,0xa16186f42d47,0x2050a54b40067,0x1a1414cc4bce0],[0x1da23106c481e55c10e50484004b1,0xc04499683b1c568a0f0a8e8c0591]),
(0xb807078103cc306650070b3001b300,[0xa61310d0382b,0x412296f43060,0x168308e068ca1],[]),
(0xbc00039993033087b0103706603300,[0x22598876c005,0x413360e024ab,0x222c167710c0],[]),
(0xb0610e018c083686107c031185b284,[0xcc2a14168807,0x2d621e6100ae,0x432052e5020f,0xcf5144c5b420,0xcf629a00ac45,0x1a7400c54ad8e,0x60590e97ba0a,0xcc794410214d],[0x106e09d6928188799b0128b08600b,0x5660350a13a0c1bd2429c8206803,0x2dc65006d415e149190388f2480a3]),
(0x930181211609612a708214a73088a6,[0x20c588c16b880,0x130338a06a823,0x20619eb69489,0x4522d50080ef,0x122639e04282d],[0x41e83b8a222981599a900d098820b,0x2dc8781b038cca21521608a48840b,0x2d4d10085719e708d88824fa49403,0x50e619f0688891a8e02acfbca00b,0x5256adf02186c3a1c0508a74b003]),
(0xb0310e0186181683141c0110d361a9,[0x411a9d0780cb,0xc7720014c18d,0x411996a73e00,0x242b16a401e7,0xc07346243d2c,0x1a83b12e21805,0x16a03e0328444,0x7424a472db0,0x46952762d0f,0x14f02d8518482],[0x1ccf5b60e43140290620a4a800aa1,0x39464ac2c808647a0a069ca882825,0x35895140838c8132c507b868c6025,0x31062400350447495ab73c9d06821,0x254c31dc543d6d10483040bc082a1,0x41e2605433b5cb49500218de48a21]),
(0xb0310e0186181683141c0110d345a9,[0x8e6a588018e2,0x8e3360941c4c,0xe64258d011d0,0xe64388d83120,0x4798ac6a142,0x2052d8519df0,0x101adc909c4a,0x74053062dc5,0x6141ae52123,0x2040254239968,0x12e041a8118e3],[0x1ccf5b60e43140290620a4a5c0aa8]),
(0xb0610e018c583284905c030185b286,[0x4533541601e8,0x615a93078085,0x10d3b12e28806,0x563ce652da3,0x162090cf80149,0x181798022a14d,0x352d8581de4,0xa27980c0a14d,0x53316a38de8,0x61590af48150],[0x1dcf6b20332d420a4a0410ad402a3,0x106a49d6f821c2095a061888c410b,0x1da23014c0c12458dee2a0c24500b,0x1da23014c0c12458dee2a0c185023,0x41e74b100139a628d64504e985103,0x4ca131c768de05a0b049106080a3,0x8077310f825a628d64504ebc8283])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_48 : OK 16 L17.flatten (d16_2_48.map (fun x => x.1)) := bat_ok (by decide) d16_2_48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_49 : List (ℕ × List ℕ × List ℕ) := [
(0x930181211609652af0a204a71008a5,[0xea0c1e4008a3,0x2551070798e0,0xe42be0a58820,0x1414a0af71c03,0x1307194169583],[0x41871a1cb784ca100ad225128a209]),
(0x9319818112c91d29f2828434701200,[0x1e51a88809d22,0x6a281090bdc2,0x4708d6f50085,0x4138d6f2808a,0x53412e0a9a2],[]),
(0x930180291609612a708204b7100ce4,[0x470a96443e00,0x268348b73003],[0x380a40cc92bd903b4820acfeca203]),
(0x4630543a21e3e20063060e00039df8,[0x62821a10296c,0x430a1ab6020a,0x430b1a940150,0x438040d62568,0x625040d62d28,0x62531a144120],[]),
(0x4cc030f807c7e33c30180070e39c00,[0x620ae056808a,0x625040d23165,0xc021d4b4b8a8,0x438040d22d85,0x620b4ab8014c,0x612896a83480],[]),
(0xb0070e0181d8628a141c00331c1cf8,[0x1830b54f41847,0x1830b54f38048,0x10d61cce12401,0x2238d8d03d0b,0xa48196a73c09,0x14b1be0509002,0x4169de042d83,0x83b60e61922,0xa4341ea72c09,0x1c9818e823405,0x6c08907501af,0x416354f38c08,0xa0311307adca,0x312d077c02a,0x853020952dcf],[0x39464ac2c80864014ef434a900195,0x10ec5bdc21a90d49a010142c40287,0x39464ac2c80864014ef434a881115,0x41047b9ac3284329d2102c4bc1194,0x35cc82ca2198e82254103cbc85114,0xcc553dac8002412dc74a0f1c8095,0x4ca4bdc0620eb696021907f88285,0x300910d4f4060b31c8d2b906c8445]),
(0xb0070e0181d8628a141c00331a0cf8,[0x642a9265820f,0x16650c900a4af,0xc77258d80104,0x6a5be0511801,0x832c1ea4acc0,0x1831354f01828,0xb02254b70c06,0x10d3b12e09802,0x416354f40c07,0x18d4002233cee,0x14b03e0508c82,0x833153052dcf],[0x3125341e86b8645a84101cad01134,0x25075b9e21a8b0235810186904134,0x2d474b868131a42c1e1018fe85034,0x30ca8244321d056adc103cc205124,0x360a3a466609e42adc1020a4482a4]),
(0xbc21031987063087b010360a667000,[0xa2584833a40d,0x413ae0028ccd,0x16069422610ef,0xcd3adc15004c],[]),
(0xb0070e0181d8528a141c00331c1cf8,[0x1a861cce12401,0x16a1be0511001,0x55a93079864,0xce2258d82005,0xb04906b72806,0xcb1a930790a1,0x13898d1bd0b,0x16a78c850c002,0xa4341ea72c09,0x1c0498e82320d,0x12e818e82b404,0x1043b60e61921,0x12a7acc50c083,0x1b0620860a5c7,0x1a83b12e09802,0x104718b06a92c,0x20d724a43acc8,0x413818d1bd0b,0x22181ea43167,0x417806b69d4c,0x22600e878daa,0x207896369d4c,0x206090778daa,0x11894f43167,0xa74a1637060d,0xb50c4129df0,0x12a2c1c61a08b,0x1c382d072852a,0x1e0229ac588c5,0x1803354f70888,0xe04a16368a0e,0x2054906b328ee,0x1405bc2223065,0x18b0b54f3904e,0x6082d072892a,0x64299707254f,0x20f2152e50ccb,0x189341a829dc4],[0x4473320353d09038ab234f1c0195,0x14811b5eb539303200c11cf141509,0x20e42a9e64b84363561040bc81548,0x2500814cf70c413a98b234f1c2a09,0x41e7299021a969235810386904134,0x38a77a0704998a0044b234f1c5031,0xc4c7acae698e822541040bc85508,0x20017256f80daa3148c11cf1482a1,0x254c31dc543d6d20c41040bc882a4,0x3564708cf19549620e1040bc88aa0,0x2980189e60c0ae3a50b234f1ca441,0x2564430aa689f038cc1038690a848]),
(0xb0610e098c181686105c030185328d,[0xe2438cc481b0,0xa13986b4280c,0x1c9820820b407,0x1a143127301c5,0x1405be0428866,0x18833427138a0,0xa6605a752d00,0x10c399cd08805,0xc6a1e671447],[0x41ee215090358b508e618482001e1,0x34a3321207102a79d9012ce340561,0x1da23014c0c12458dee414c242845,0x34a67a87061d2102c48710f1c80e1,0x28266886429c105a5ee430df88461]),
(0x930381211609652a70a204a71008a5,[0x14179d2828c04,0x1462806183924,0x3050c85718e0,0x1c940d8d0980a,0x872be0b0880a,0x12e1a0cd0b00a,0x877944b54001,0x2042869395cf,0x140784e548c88,0x1ee504444b0e8,0x1040bdcc50927],[0x39671a4cc43db029020508aa00255,0x2d4d10085719e708d884c0fa402c5,0x41e43006a6ad0e09ca9608aa00315,0x38c0128875bd106b12328527c2209,0xa71c0cc405a9591ee508aa042c1,0x18322c49785c8335472c0fa44311,0x24243386a6950079d70608aa04381]),
(0xbc00038193063087b010370661b300,[0x2223e095b860,0x41801c6234a3,0x20f08dc04a044,0x1701006429c26],[0x41e65a5483b5c5204031308545403])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_49 : OK 16 L17.flatten (d16_2_49.map (fun x => x.1)) := bat_ok (by decide) d16_2_49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_50 : List (ℕ × List ℕ × List ℕ) := [
(0x930381211449612a708214a71008ad,[0x61b4a172d30,0x407910a5b8ec,0xe435431412c,0x372606415aa,0x1602902f830e6,0x1e059d820a085,0x1006244e0a9af,0xa11dd078c88,0xc0b5e83092b,0xa059cd078c81,0x102906a5b8e6,0x203256c1bda5,0x87244c1bdaa,0x60b4a36412b,0x25110f830ee,0x603260e2a9a1,0xc435e172d22,0xa081ccb50483,0x14081dc22a083,0x16079025118ec,0x1051065718e2,0x1c01b54830930,0x2062566415af,0x1e011d8b4048a,0x14b21cc578602,0x4808ab53cee,0xe013e0451568,0x453a968239f0,0xa2390707994b,0xd605c858d26,0x90990c2b9a3,0x1f03906b138aa,0xa2391107b14b,0x14b390307b0a2],[0x41ee6b16a4a0e6290620812b80055,0x41ee6b16a4a0e6290620812bc00c5,0x254d419f06104702dc119527c00c7,0x509618036ac8e828ef114fbc00d5,0x41ee6b16a4a0e6290620812c00138,0x283002de26992341dc46151040155,0x3562404c32bc0e4a99021c28c0195,0x41e668ce54b004509cb40514c01c5,0x110e615f068469128e0598e680255,0x41e66b045484ee5106b4012b802c4,0x50e619f0688891a8e0594fbc02c5,0x54c308a80386b3bda981112802c6,0x1109614026ac6e828ef098e6802d4,0x190b209c13bd301b4ac5012b80314,0x242f501cb1a1a43b045818e680315,0x32017944d19c097190b5111280334,0x380a290c879da1624625c11000338,0xcca3916e489af601100951040354,0x356e40609290021a98679c28c0385,0x2424500a71c1af5b04e418e680394,0x3c43040886b92b09d8a31510403c4,0x54b309270406c43da57111280455,0x3e07434206384652c6921527c04c5,0x2c4f0a4c742a0c680647151000938,0x3e0848ca26b88159d8a3012b80c28,0x208169c406394b78cb0498e680c2a,0x28300350532dee48c476111280c38,0x2909641ae39883289e05850941087,0x2963485f06988811dc56012c010c2,0x1cc34384b0b00a241ed49510010c3,0x41e6680e14b062515cb4110f810c5,0x96e40ce60b00a2412d79510010c6,0x41ee6b16a4a0e6290620812c81148,0x382222cc83bd301b54c2812c01441,0x1c778d822a92b334880c11001443,0x96a40da40bc0e341276151001445,0x35c3624053bc904096a3050941485,0x1cca439a40a4035c1e261510014c1,0x3dcb0192383504504ec11510014c2,0x20ca3942e241af624435812b81c02,0x41871a1cb784ca100ad4911281c03,0x18614a1cb3bc028348c5151041c0a,0x528188e553d907340b218e681c22,0x9e66b10402cee526011951041c28,0x418a1a1a27a4c7580ae0911281c82,0x18e90bd6242a0c681c41951002138,0x41e66b045484ee5106b4012c02308,0x32097956e1a801699023911282314,0x39ed81d4c02c224a0c32151002318,0xc8c680e1498a853dcb1411002328,0x2963485f06988811dc56012b8280a,0x3e0848ca26b88159d8a3012bc2828,0xc07689016394b79130314fbc282a,0x41ee60d4941d64089a031527c2838,0x296e4b1f0698a838c410110f82928,0x214b3bdcd60c46012054850942930,0x282e034e9331f028c485911282a0a,0x41e460c014196e489aa39527c2a28,0x2d4c6a0e14b8a023cc31411002b08,0x39a63aca06404f511281850942b20,0x208b69e0f6254100ca2718e682c0a,0x202b69e0f62542010c3714fbc2c28,0x9ee6b02a00ce622608595104380a,0xccc2916d4394f8004909c28c3822,0x3e0c4b94b698483806520514c3828,0x5301896e511882b407798e683c02,0x2daf2b130409443002371c28c3c20,0x3e05638886846912960398e684055,0x8ae6996a48cec791100812b840c1,0x15023302a0386b3be0969112840c3,0x3e096380369c8642961114fbc40c5,0x45624886ac6e8282f398e6840d1,0x382222cc83bd301b54c2812b84111,0x396053d211a1a43b205118e684115,0x9a57859019c097194b4111284131,0x19042a9c079da1625621c11004138,0x41843bc66485aa7004b4151044151,0x4122438c32b0015a9ed21c28c4185,0x14e0511211c1af5b10e118e684191,0x111000de26b92b09cca61510441c1,0x256a1360f214e0331c34050944238,0x890519cf02cad6206149c28c4251,0x39e65404402cad6212119c28c4254,0x4e625f069c6542824598e6842c1,0x3e096380269c6542964098e6842c4,0x58653444024b07a16e19c28c42d0,0x382222cc83bd301b54c2812bc4310,0x244f501cb221a13b066814fbc4311,0x396053d22221a13b206194fbc4314,0x9872acc81bd30735400910f84318,0x34695bcce101812220751527c4330,0xdcb1408c01527435e650514c4350,0x306b241c139522435e65012b84380,0x14ef511cb189a00b109818e684381,0x396453ca7189a00b209418e684384,0x18e050522241af5b10e194fbc4390,0x418a3bd6e4a1a43004309510443c0,0x150b331270346253e0171112844c1,0x8ae6996a48cec791100812c04908,0x2dc57a5901a801698e24111284911,0x2987835cf02c224a0833151004918,0x1c206b064498a853c4b7411004928,0xcca1020f238ed5b0a94050944a18,0x298283469018277a08e5951004b08,0x1c89584ce1418f1a00d51527c4b10,0x2dc17a44d1a005818ec5111284b80,0x1d3003905309ed08d6a6111284c28,0x41e012866238ed5b1092850946218,0xd2d8094c018277a16e2151006308,0x34615bce4129897220601527c6310,0x9a97856e1a0058194c3911286380,0x1d2d03941331f028d68111128680a,0x2e6114943563788f031527c6828,0x1c286b16a4b8a023c433411006908,0x140b399cd6404f510684850946920,0x24e232c2a0406c43dc56911288055,0x40d41df06384652c8919527c80c5,0x24ec32ca80346253dc181112882c4,0x302302c8254109715af31c28c842a,0x3e05220c31358e49d4b0050948443,0x1868215f01358e49c0b5050948446,0x2d28239f01018519da650509484c2,0x3dc3024825350b0960c31c28c8c0a,0x41e16ac406154720dc8498e688c28,0x190b209c13bd301b4ac5012c09044,0x34834284b0bc0e341874951009045,0x304379c0e2a92b334282411009046,0xa960dae3bc90408ca5850949085,0x246602dee835045044c39510090c2,0x348e428e60a4035c18279510090c4,0xd853bd0622daa726011012bc9402,0x38c0128875bd106b12309527c9403,0x10ea101c65bd106b02349527c9406,0x386503d0612daa2260c38514c940a,0xd8a3bc2e209a5326085812b89420,0x34471a9cb794c8600304911289421,0x1cc32204953d907342b014fbc9422,0x396a19da2794c8601300911289424,0x3201489cb390081b5e65151049428,0x20c77ad8229123735400c11009441,0x38011bd062adaa1260c3910f89442,0x314b0112381d06705af1151009444,0xdaa141c6585003b1e449527c9482,0x2dc32404950588335e7014fbc9c02,0x2dc81c0e5501824b5e1218e689c20,0x14434a1f06b88159cca6012b8a028,0x807685046394b78d30298e68a02a,0x20ad0414132dee48d87111128a038,0x20ae040e9309ed08d8a591128a228,0x302902dee51903115a481c28ca40a,0x80b6860f6154720d28718e68a428,0x41e76ad046254100dc2298e68a80a,0x41e76ad0162542011c3314fbca828,0xd853bd0622daa726011012b8b002,0x396819e0c784ca1012d291128b006,0x3968484c33bc028354c215104b00a,0x1ca21a02953d907348b018e68b022,0x208e6982a040ec7a462595104b028,0x34481aa0c7a4c75802e291128b082,0x1cd02216e501834b422794fbcb402,0x1cb01a16e501824b481798e68b420,0x2dc21c029511882b5e7018e68b802,0x260c2bd6d40944301c309c28cb820]),
(0x930381210649612a708214a71088a5,[0x61b4a172d30,0x86244e0a9af,0x8b03e0761441,0xea008a4741e8,0x1619eb69489,0xe50c504b4e8,0x33260e2a9a1,0xc3348b70829,0x147041e4708a3,0x8b0144733e01,0xc435e172d22,0x1001a4ea0bdcd,0xe20296473e08,0x1047ad47088ac,0x1064b54e0886c,0x1315844bd63,0x1834b5e172d06,0x1836a60e0a8c8,0x1c01220a60ced,0xe435431412c,0xa022d4733e01,0x1e0391025b145,0x2070296471443,0x120185c82b1a6,0x1805844f6a086,0x8139ea624ed,0x8539e21b0e9,0x8012d476160f,0xe0508b042c8f,0x642c02b508c7,0xc0095a35c124,0x65860568c8c,0x523cc152567,0xe1c10768946,0xd1990173130,0x374126515a7,0xc7844b43489,0x207b0ab49888,0x1e402d47088ac],[0x1d245802233c705390c2b4d8c0195,0x248f501cb321813b4a280cf500315,0x320179c4d194c87012b5111240338,0x1d30428a4189a1619607b8d7c0385,0x3420491d07acec120662a828c0929,0x41ee6b16a4a0e6290620812c40b28,0x1d2b43c41315a470e00530d201087,0x35c363c013a44b4120a3150941485,0x418a1a5a27a005598ee09112414c2,0x3e0148d4b6988811d857012c414c4,0x24ea3402241065035ee5b0d202930,0x39a63c02062c89509e81950942b20,0x8c57ae0e4910369d8102828c30c4,0x24e5320415c1cf60c0a234d8c3822,0x11303156e505a81300778cf503c02,0x300f18885428cb3b429838d7c3c20,0x31445c022320604b9e72b4d8c4185,0x296e331f069d0910c01214d7c4219,0x41ee6b16a4a0e6290620812cc4310,0x244f501cb221813b466814f9c4311,0x1d04499a37aa0c584402b8eac4314,0x9872acc81bd30735410111044318,0x8ef505cb315802350980cf504381,0x1644b1a378a06405472b8eac4390,0x2dc17a04d1a4c7800ac5111244b08,0x380a3142243c703b4895b0d206920,0x1cb41041341af48ca7530d209085,0x3e0148d4b6988811d857012cc9402,0x2c057a86d498223c188238eac9422,0x38201bd062adaa1260c3911049442,0x396a195a279c09619100911249444,0x20e57886d4b02a040cb238eac9c02,0x2d446820f324670a182714d7ca442,0x1cd02216e501a34b022794f9cb402,0x1c503216e501a54b02478cf50b420,0x298533c41581c838e09234d8cb820]),
(0x930381211649652a708204a71008a5,[0xef0a964408a0,0xa40ad47341e0,0x2279d8450168,0x875be022a801,0x872ad4f80820,0x3029cc022c6a],[0x190d2a9f060464125c03ac82c0255,0x5256adf02186c3a1c0128a7402c5,0x4d291f06386a424263ac82c42c1,0x2865681f0338eb4a081130aa84311])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_50 : OK 16 L17.flatten (d16_2_50.map (fun x => x.1)) := bat_ok (by decide) d16_2_50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_51 : List (ℕ × List ℕ × List ℕ) := [
(0xb807078103c5314650070b3001b300,[0x4d3056c03ca8,0xa60b10d0384b,0x415bc046a86c],[]),
(0xb0070e2180d8528c141c00331c1cf8,[0x1a34312e098e2,0x6d41c4c4802e,0x10e49ccd1b010,0x12e820861b4a7,0x6683940430a9,0xe870da148990,0x1a341c2270189,0xa4341ea72c09,0xc1354f39828,0x2261de042da3,0x1302b96031c64,0x12e441a639003,0xa7acc50c082,0x1071b12e13601,0x107634610244e,0xc0734a463d28,0x6d3b12e0bd02,0x85302097adca],[0x2d474b868131a4814c103cfe82854,0x30ca4bdc41a0eb2b44104083c2a14,0x3dc80b0c44a80710d6d2c08048285,0x31af522095b8c22906101d12c8544]),
(0xb0190e8183184281941c00c071f0de,[0x12e820463b405,0x1072b88c4b410,0x12e441a1288c7,0x20d72422380c8,0x41341ea72c09,0xe82b88c4b470,0x6461de042da5,0x64615ea3ac08,0x200724e50ad02,0x1c9018e8141a1,0x1b0718e810121,0xa041d3022dc3,0x41041ea71969,0x832b16a43c07,0x83015ea3b168],[0x3887641ea5a4082b4221991a81145,0x41ee21509135861a96101c82411a4,0xded21909638458040a59c8243841,0x39f06b06b525073040520915c38a0]),
(0xb0290e0186180e81941c0180f1d0f8,[0x7012dc951c20,0xc74388c481b0,0x1c03258d08d02,0xcb141ea49020,0x221adc95400f,0x6463ce552da0,0xc0611c87c1aa,0x70588e953801],[]),
(0xb18108c1b0181a8304311a00d2e1a9,[0x8f51ccc5b502,0x18d414c13b804,0x1072316a6bc05,0xe4845069865,0xad2312e40407,0x18869ccf22805,0xc053e034044c,0x21a92b31e0f,0x8f3a9ac58102,0x2001b96909446,0xa02250d804eb,0x242b90c481b0,0x1892b8e4809a1,0x43041ea4acce,0x206b9e648d85,0x487a9ac390cb,0xa5be0341847,0xe022da813ca9,0x1e04282638d8b,0x2001882e5a4ca],[0x148c12d43341013812f6b8de40a4a,0x29626003048da54388679d118114a,0x296e69de84919010ca1018d74284a,0xce23002e7c0ad4298922ce742a0a,0x19f0181220b1056b88a59d1188498,0x40821d2e7b45060caa598d748a18,0x3da382ccc508e140125238de4a818,0x248e801e20990d2a9833ace74aa08]),
(0xb0290e0186180e81949c018073e0f8,[0x203119c952020,0x6c698af72808,0x224c0665a9c0,0x1c33258d10101,0x1c83258d09c70,0x10d70ce061526,0x1a873123394c0,0x10d61c6e024a4,0x667344163d28,0x413254f82c6e],[0x300910d4f4060b695c639106c2825]),
(0xb0610e018c1832861078211185b684,[0x1e72a9ac584c3,0xe1432006a9c5,0xc163d02501a5,0x4742586701b0,0x18d088af71808,0x1a8399c92880c],[]),
(0xb1810819b018528c04103a431a0cf8,[0x832c1eb3014e,0x18b1a04179c0a,0x10c69ccf0a802,0x87b16368547,0x802992e5360f,0x67b0a34394d,0xe05a08f0b542,0x832c1ea72cc9,0xd11dc94102c,0x1c0824c4134a1],[0x29a85892e1b027280c47c0dfc0495,0x1584404037893069dca598ba00685,0x10a760d4673d2b80901034d6c8684]),
(0xa0290e0186180e83941c418071d0f8,[0xe6620107248d,0x2034b96240027,0x20d418ec491c0,0xe64312d201d0,0x8c2b54f41807,0xe040c854adae,0x1c86a5863c003,0x1c44c1a80b0e6,0x1076b12e24005,0x4102dc97c06a],[0xcce029686a4222bce4640f2480a9,0x18e2611301b56e515e1020c2081a8,0x296461a083a5cf69423100fa08a28,0xcac5bc2a69002320ee4c0ee4a821,0x2988595c921a0f38861034e30a8a0,0x1cab3244f70c88831a102841caa20]),
(0x5806e6243100e180440d8b407180f8,[0xa860c8704166,0x642b208598e0,0x1606348712501,0x18542cc41b807],[]),
(0xbc00036188c28ca9b01502cb80401e,[0x643adcd330a0,0x646adc5500ec,0x645b4ca38185,0x17029c4119924,0x833b96d030b0],[0x2d40489c1320a3231a783cf0c0455,0x28ac135e75b90648403240b4c1451]),
(0xb0610e01885832861058230185b2c6,[0x10d61c412a4ce,0x1e72a9ac180cb,0xe1400cc829a9,0x2e1258d82004,0xcc6a1e228027,0x10d619c5100e1,0x1ac321e138045,0xcc6a1e13a845],[]),
(0xb301118160d03d07c61400c999b300,[0x2242546780ab,0x4b0be0448068,0x227ad444c068,0xa6521cd13001,0x2280cc55a544,0x41829632a086,0xc82a5426002d,0x18d480a67b907],[]),
(0xb0610e018c5832849058230185b286,[0xef5142663563,0xe1580a64b550,0x1e73140c50dab,0x1812980f68948,0x1853986a6bc08,0xcf0944d5b00a,0x615a93078085],[]),
(0xb0610e010c5832869058330185b284,[0x2a58cc583ce4,0x27400a64adb0,0xef2a9a658183,0xc53b16a6bc08,0x163090af82809,0x2e825021b404,0x14158cc5201f0,0x10d3b12e30805],[]),
(0x78066260c30a318050070b0801bfc0,[0x222250a03c6b,0x830a12a64040],[]),
(0xbc0803c188c28ca1b014038a8010f8,[0x1471ac222980d,0x646b0e553960,0x642b40752dcc],[]),
(0xb1810839b018528c04103a031a0cf8,[0x411ad8881c09,0x224b8ed83003,0x16e1a41029041,0x6082c4152125,0x1880354f11cc1,0x85041ea4acce,0x1c0824c40b4a2,0x832c1ea4996e,0x18d400227b8e6],[0x38c75a12a6bca418440640d4c0495,0x1cc85840e789b02906a624b8c0685]),
(0xb0190e018318c291981830c611b3c0,[0x414a16068e0e,0x41235601a5e8,0x416a1e470069,0x1a440c0c0bce2,0x41436091adc4,0x224b9666be08,0x80b48371c49,0x226a0ce24123,0xe04312e195a4,0x224c1a830dcb],[]),
(0xb0070e0181d8528618188036141ec0,[0xeb1a930080a2,0x6d080e87a444,0x71a9022b030],[]),
(0xa881058103cc316660033f0061b300,[0xab6982240187,0xc54396d830e0,0x22619ed80165],[]),
(0xb0070e2180d8529418188036141ee0,[0xe3021424b030,0x1a341d8270029,0x874360e08122,0x12e441a019887,0x2203d0d5308b,0xb53e06090a2,0x1a0221e273029],[0x1020820aa3092d5b9e71b07c801c5,0x4ca5a5d063d05034e2190a8880c5,0x14642c6f3b8906a4a11306008245]),
(0xb809070106cc614c60063e006c5026,[0x415bced28184,0x4132dac23ce0,0x412a56f03090,0xe06984174188],[0x250b539a583cc760c41010d00042b,0x314b338e583d28189a10108880453])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_51 : OK 16 L17.flatten (d16_2_51.map (fun x => x.1)) := bat_ok (by decide) d16_2_51 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_52 : List (ℕ × List ℕ × List ℕ) := [
(0xb0610e018c583281981c030185328e,[0x1a64058513ce0,0x62241ea4816e,0x1ea2ad8309006,0xcf5144163560,0x107005c933605,0x13096a6c1e8,0x403056a6c1e8,0x3810ee5b12a,0x1cb510221a5f0,0xa66b0287a8e0,0x180695c778d06],[0x11cf6b2001a0ea4984558491402a3,0x41e853520198e42b0225b85b44503,0x140313c8b704e943586828c245103]),
(0xbc1103a182c21ca1b014034d000ee0,[0x1665148d01d83,0x6d59805538ec,0x18550da643960],[]),
(0x5818847c20cc0089d0650e0207fc00,[0x83135482b020,0x64128a943820],[]),
(0x81e13800330acfe00660c0f001b300,[0x413298e440a0,0xc513d4801c2c,0x227a186028a4,0x14f2a1c13ac46,0x227a18334085],[0x360b3218f524e3138810149700287,0x41ee69d8b5250520c41018b540683]),
(0x818f3800360a8fe0046143801010f8,[0x2238d497b900,0x107780622a424,0x220192a621cf,0x18033e040b4a2,0x4142869038e6],[0x148282069731af598e1028d9840d4]),
(0x80b9380030cab3e00581323210401e,[0x222bd676200d,0xc50306413dc1,0x1404a083818eb],[]),
(0xb0611c010cd13107f00300f999b300,[0xcd2a1e24802c,0x2041a96270027,0x415bd051b4c4,0x225be042a866,0x9050c070adc2,0x1a64140c0bd22,0xc54340c0bd22,0x835400712dc1,0x20450c223ac0e,0x643c1eb5080e,0xc56356f48408],[]),
(0xb0230e018c183285103c030185b684,[0x301394440c09,0x2b78c4402545,0xa233d0d5840a,0x683b8ac48410,0xe2024d07216d,0xe2041a85a5c6,0xc32814b641e7,0x207098d4bd04],[]),
(0xb0430e018c183285083c0301a532c4,[0x20148c44029c7,0x2785643254d,0xe0438ac80da9,0x1a301dec4942e],[]),
(0xb0190b01830a0e899c15080381cc1e,[0x8d19d6560126,0x8d38c0c2bcc9,0x2282d0a4bc05,0x836a5e530167,0x833b40c2bcc9,0x646354f32c07],[0x39e75a12a684506100530ce100155,0x965325c753e0c68c8102041c8154]),
(0xb1810819b108b29201703886140fc0,[0x6552c07325f0,0x683814f09162,0x76354f0a0a2,0x532dc97b60a,0x6c3a022511af,0xe41a8414320f,0x7634412a50f],[0x41ee6b1283296520c4101cb5c0147,0x158f426032082d381ca598ba402c5,0x41267806e4304151dab214f1404c5,0x41ee41d4b214c31002d62525c0545,0x408d13d636212e2994101cb4c05c4]),
(0xb1810839b008328a01703886141ec0,[0x221a5078340e,0xe65b54f030a9,0x221812e23608],[]),
(0xb1800839b108a29801703886141ee0,[0xe3134080ad89,0xf0480650a962,0x1ac09dc043c43,0xeb6950f1a809],[0x148c68d4b7410913ce101822014c4,0x41e2225ab520672b1c10188841854]),
(0xb1800839b108a29a01703886140ee0,[0xed121230ac0c,0x1c7034412b12f,0xab1a550680c7,0xe8181a25b02a,0xeb6950f4a803,0x6f5950d31c0a],[0x250d5c1ea6148730c4103903c14c4]),
(0xb1030831b008a29801d05886149b81,[0x276ad8f28109,0x623b6094380c,0x1a4430011b9e2],[]),
(0xb0830831b008a29801b06886341b81,[0x1612bd27501a6,0xee684432a580,0x62432003b88d,0xb3a0aa6c1e2,0x62c1ea4916e],[0x41ee6b1283296520c4101cb741145,0x5c222cd07a86d3b128280b4c5841]),
(0xb0610e018c083e86107c033187b300,[0x4153ca618184,0x14278586200a3,0x1ea0948362c46,0xa67b16d09c0a,0x2253083339e5,0x64829c203c2b,0xcc4140d0bce2],[0x250c5b4ae7c14310407310c8c2883,0x408b33147434a970c4103cfa08093]),
(0xb06106198c0c3207b80c3331863300,[0x10d30587038a2,0x228396343487,0xa66a1623802c,0x1a831c22038ac,0x2280d07595c4],[]),
(0xb0310b01860a1a831036098c0315a9,[0x1cb4c1a711823,0x812bced50188,0x16c23545301e7,0xc13b8ac801a9,0x10b508a4181f0,0x10a0be032880c,0xc75b60923805,0x16e498623820d],[]),
(0xb007086180cb42b01210c93187fc00,[0xad611e270023,0x416150a181e4,0x16c089a45006f,0x16c0b54f18044,0x41234ac5bc60],[]),
(0xb0070e2180c8d28a141c02331c00f8,[0x16653c6220025,0x41430603a8cd,0x382d0750525,0x838140b72926],[]),
(0xb0180b81930a0ea196130809800cde,[0x64699672812c,0xc51a58d3b880,0x646b16f32805,0x642b40c3bcc9,0x1a428c0c3bcc9],[0x613a1622b08e699497c05b40155,0x8a3521643b0ce684097c05a01151]),
(0xb0290b01860a0e819c144803019cf8,[0xed2a58603883,0xc429d404c18d,0x836940f3b169,0xed3312570c80,0x1a52312778cc0,0xad2258758cc0,0x410216f80d4e,0x8741860a8e2,0x1407ad022c024],[0x208b6240a089a5718e383ce640155]),
(0xb00708e180cb42b01210c83187fc00,[0xab1813011c81,0xad190224b16e,0x1cb4c1a430067,0x4c095e820143,0x16c089a45006f,0xa0838643b128,0x64134ac0382b],[]),
(0xb0190b81830b0281981308c6018cde,[0xa6234ec5b860,0x8c19de830145,0xeb300644a8b0,0xa63b12e23403,0x64628c57ace8,0xc5691cc19c0b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_52 : OK 16 L17.flatten (d16_2_52.map (fun x => x.1)) := bat_ok (by decide) d16_2_52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_53 : List (ℕ × List ℕ × List ℕ) := [
(0xb0c10839980a528c10903e006c50f8,[0x416b12e38c06,0x6b8002251d25,0x221b8ec83409,0xc763c4d42c0a,0x1cb8240223425,0x14f418a462c07,0x1c38002243125,0x18b31c4150daf,0xcb01c8f129a1,0x16853e0538086],[0x30f05b9ed285461a500208d041509,0x148b11de3341a9431c10286c45450,0x3ce87192252dac29061040fe88423,0x144c020c169d301b94b23cc248429,0x28e8619207c1ae2906112d0088621,0x34c2028f06202522c6973cf188641]),
(0xb0190381830b0e8198130cc6000cde,[0x8361dea32d05,0x8361da6500a8,0x18b191a6500af,0x1e75208c08062,0x418292b43c07,0x642b16d3bcc0],[]),
(0x41b9416440f8406021f2cd00704c00,[0x4121d2d03c65,0x18d4920218026,0x641040c69527],[]),
(0xb007086188d942d00190c133f7c000,[0xa650a0078d61,0x41234ac33c60,0x1a5130647b820,0x51b20e09c82,0xc01b6090a082],[]),
(0x823930181b1e33078c05063a604000,[0x41228ab03866,0x41194c70348b],[]),
(0xb00708e188d942d00190c033f7c000,[0xa6181300ac82,0x64689cc31401,0x2233c8d5b00a,0x41230cd2bc60,0x830b4ac33849,0xcc10483515af],[]),
(0x8077380036045f8c046c4a00719020,[0x412a4ca03883,0xc079022428ad,0x5490615bc47,0x1603920d2a909],[]),
(0x805f380030c47f8185850a03964000,[0x41228a902c66,0x412bd671a004],[]),
(0xb0070861a4d942c80190c03c07fc00,[0x412218d2bc60,0x83134a80242c,0xac081ea19c44,0x14f588e1030a8,0x450a14f18164,0x1a5220224bc60,0x41234a863c60],[]),
(0x805f380034cc3f81838d0a01964000,[0x41214cf02069,0x413110f51403,0xc9509c458061,0xa62058f02062],[]),
(0x805f380034c47f81858d0a01964000,[0x412a50718164,0x222bd6720103,0x64124ca03825,0xa60910f1b040],[]),
(0xb00b08c1899b02d002318063df0409,[0x1861b54f28824,0x6d2b0c20bc80,0x1861b542201e5,0x1e35082c3340b,0x432198d03cab,0x16a33e0819c02,0x20332ca44244a,0xa06b8440c189,0x623354f23165,0xc21914b2c1ed,0x4930e047acad,0x62691e02ad86,0x1048244673565,0x481994b6c1e5,0xc0240625a8a9,0xad20d20104cc,0x21996a2c1e4,0x65c0624148a,0x17b1071b94d],[0x340c13d41424b0199677105340236,0x300910d4f418e40c1a572d06c042e,0x392153cc22c0646356041ca98052c,0x2c261c14c034af124e8710abc5026,0x216d788e60b925501841c106850a2,0x2ca2181240c0c8628ef734b8c50a4,0x5072314f818a06b8435a4f5051a0,0xcc11354523d285c0e0638df880b2,0x182b43dc0215b0488e3530a6c8232]),
(0x811f38000f0f3386180302361180c0,[0x6412d0a02426,0x83520014bc47,0x830a9e831c4b],[]),
(0x930581211608692a70820497110465,[0x14c40820491cf,0x14b2be04004e2,0x1404a0af71c43,0x14d1b8f048028,0xc07344c1ad30,0x2330a44bd6e,0xc16c18b1900e,0x14d1b8e14a200,0xa7950920c47,0x16403e07604a2,0x4063ccb49488,0xc489a67adc8],[0x304379c0e2a92b33430411100a209]),
(0x930581211608692a7080151711042d,[0x16a2900678a07,0x4a024a4419ee,0x1006852c1bdc7,0x1e62080c52565,0xb3848f830ad,0x203c10d5b865,0x26801ae2b06b,0xc87240a68c4c,0x189009ae2190f,0x1e2011095a985],[0x1c2a300437a5a882ca4730e002232]),
(0x930581211608692a70801497110465,[0x159d8f6a090,0x146015c312604,0x1006852c3bdc3,0x266c18b1900e,0x27a9882b924,0x1404950f31c43,0xc0515c980c44,0x18013dc82052b],[0x1c2a300437a5a85c0a4730df0222a,0x11c378190428cb3b441494daca224,0x947601f00b8cb411a3494ed8a228]),
(0x930581211248692a70820587110465,[0x14c4882f71106,0xa43c6749422,0x14d405c33c120,0xc489a642dcf,0x1640158283cc7,0xc07344c82d23,0x40619e471569,0xe1a8c548a08,0x17b0eb4b488],[0x3466490e853d6e0c0a0130e644309]),
(0x930581211248692a70801587110465,[0x20435ec3ad23,0x1460388518a09,0x2e6990982983,0x2059d8f6a090,0xcf2098052565,0x253dc92b104,0x6728b049062,0xa71a0511069],[0x1c2a300437a5a882ca4638e00032a]),
(0x41788b84c0020cb9d664c8c800001e,[0x2231d49040ae,0x147489a6080b0,0x1002b94618444,0xe1a0a66088f],[]),
(0xb0070861a0da42b00190c90c07f0c0,[0x412350c4bc60,0x64621c514001,0x22401eb21943,0x83635010244e,0x1ea0816641c4c,0x2004b967214c3],[0x40467154343d896916101c6380487,0x184371de8490aa5b581040d940507]),
(0xb00b0e018398c294103c0066149b81,[0x8c78443521a0,0x161510a6025e3,0x1840b543709e8,0xe16b12e01503,0x14b23e0619402,0x1e3129ac2040b,0x2268c0c7a904,0x74c1a8589c5,0x1e85044c23466,0x417b08d52060,0xb2c1ea488c7,0x14b03e06190a2,0x40190e85c1af],[0x19891b94d3a20f22c41014adc028d,0x34a9788304018371c8b51911c1129,0x56a2200c695c383cc71248644129,0x39e222d25040e662861434f88500d,0x1dab13d0133089741401950685029,0x2d474b900131a383cc5204e705109]),
(0x41b9017cc0304d86458d0a0071c000,[0x83124ca03425,0xa67118118048,0xe0996c22043],[]),
(0xb0c10861b81a02c00390c50261cc1e,[0x1ac2b9e220023,0xa26040a741ed,0xe2c1a412461,0x18d19dc533c80],[0x19cf5a9ac4c107204031151085850]),
(0xb0070b01a0da02c20c1440330c50f8,[0x227a1a359c0a,0xd61c8e124c1,0x221bced4300b,0x1c0698a43c189],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_53 : OK 16 L17.flatten (d16_2_53.map (fun x => x.1)) := bat_ok (by decide) d16_2_53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_54 : List (ℕ × List ℕ × List ℕ) := [
(0xb0c10861b80a42c00390c50061cc1e,[0xad60022239e7,0x20d024411b964,0x20c0142223943,0x1a07258411861],[]),
(0xb0190381a31a02c00e1304c8600cde,[0x18d3806511881,0x1aa63ce220023],[0x1c4a7116f830610212d2988781845]),
(0xb0190e018718c298181c00c47830de,[0x226b9e049987,0xc20c1ea4816e,0x414c1a7581c6,0x2271cd06292d,0x4132dc95360f,0x166541e22a420,0xc20adc97820a,0x41598e97ba0a,0x1a76386102448,0x22818ee5312b,0xd05a54203825,0x12e3c1a241820,0x414b9663be0d,0x2260dc7541af,0x1c76a58204028],[0x10ae3a5466b1107840312d24c4a03,0x35303150723d4e6040312d24c5803]),
(0xb0070e0182d8a294109c0036160ec6,[0x6b8148603d2a,0x10548cee6b200,0x163510b07a4c1,0x6b514867a600,0xc32c1ea71009,0x16a23e0609402,0x10d3b12e08c02,0xd01a54472c05],[0x30e42c1e66b8484a86102c8bc2834,0x30ca4bc4419d0d5b8a10408242a14,0x885325683b9837c14103419c4134,0x106769948131c583d61024fb84a14,0xded219096384a59ca10408245034,0x9a5611461bd277410102c2505114,0x8c540dcd23d4783161024fb85814,0x360831c45629e44b86102c8bc6034,0xc873352c1414573d0102c2508a14,0x1d2341186141657b94103419ca814]),
(0xb00d0e018398a294103c0066149b41,[0x2b22930780c3,0x1053b609101cc,0x221bd0d2018a,0x651316a3bc0d,0xa0598e953a0f,0x1219107b92a,0x6513ced5818a,0xe14386c481b0],[]),
(0xb0390b01a31a02c00c1500c261cc1e,[0x1ac2bce408062,0x647818d59ca8,0x16c281e40a862,0x64618a7021aa],[0x2d2a316072358e78c410202383850]),
(0x930381811309350e722204a5980885,[0x413a988239e0,0x612014f2a4e6,0x4703e044296c,0xa7844719109,0x6e2860449cca,0x20022ca613467],[0x39672a4cc43db018820510b70021d,0x10b03b520584c21a9ee430e702219,0x39f03892058d4d098a4430e7022c1,0x272c0cc40c497b56e510b7042c1,0x1cc32204953d900b5c02acf904305]),
(0x930381810349310e720234a5988084,[0x2e330ad12120,0x1e60804b4b083,0xe682dc023043],[0x1d4c1bc4e2988b6c001424e58042b]),
(0xa0390b01a31a02c80c1500c061cc1e,[0x1a07958409c62,0x1aa0306413cc1,0x8343ce55340b],[]),
(0xb00708e188da82d80191c031ff8000,[0x641158d33820,0x83134c50242c,0x64299d008122,0x22019a578c8b,0x65219d012121,0x8369409141c1,0x6021581489ae],[]),
(0x930381811349350e720204a5980885,[0x207a883494e8,0xe47ad4304022,0x20120c063956a,0x223bc085a984,0x14c7a0024b8e1,0xe41ad4f80820,0xa184ef4a085],[0x190d2a9f060d24708203ac808021d,0x2d291f06384a1a5063ac80842c1,0x2865681f0338eb22121130ab04305]),
(0xb0070e0103d8a296181c4036140fc0,[0x6a590a60be02,0x4140d8d23ce0,0x22791805a143,0x221bced5b004,0x16a790a614001,0x1a0620ae0a4e2,0x1641be0612921,0xd04adc01a8a4,0x113d0d53064,0x411bced58184,0xed4312e09402,0x2203ced50d8b],[0x30ca4bc4419d0d5ba010148240447,0x94c2a0ed4920f199610385a011a4,0x3e0c734ab1212401d4119913c808d,0x28e86101078c453052d72cf248445]),
(0xb00708e188cac2d00390c031ff8000,[0x64115ac33820,0x41230c56a860,0x64634a172440,0x836b12e11401,0xcd080647a44b,0x226114569803,0x65219c912201],[]),
(0xb00708e188dac2d80190c031ff8000,[0xc2095eb18144,0xb0499c44006b,0x41315ea23163,0x64299c913601,0x205419c35112b,0xa68254b20503,0x22328835b0af,0x2093396819ca4],[]),
(0xa02708618cda82d80190c031ff8000,[0x22234c563c60,0x412158d33c60,0xa1309235b48f,0x14f12d8031c25,0xc11154b221e3,0xa2099a45006b,0x1a01b12e11c81],[]),
(0xb00708e1a0da42a80190c83c07fc00,[0x22230a86a860,0x22221ac2bc60,0x1820a1a45006f,0x480b16a181e4,0x22415eb20143,0x485040c591e5,0x10750a0578d61,0x646350172440,0x414316a181e4],[0x3da881944494ec7040312d0c40513]),
(0xb0190b81a31b02a0061308c0618cde,[0x8341deb28146,0x18440c057b4ca,0x8850c077996c,0xa0399c943604,0x1870194470d05,0xa0399c923603,0x2460dea6ad05,0x642b0e86a8c0],[0x1d306bdcb5310100c452186e8580c]),
(0xb0070e2182d8a296181c4036140fc0,[0x1071b609081c2,0x1033a441711b0,0x6838130111c1,0x1641be0612921,0xa34b9663c00d,0xee4a0a06b203,0x22434803bc6c,0xb510a613e01,0x654b9663be0d,0x416a1e019187,0x1c74258d19410,0xd3b0412bd0e,0x10038c22811a9,0x81348362427,0x16a790a614001],[0x10ae3a5466b1101bd6100924c008f,0x106769948131c583d2102cfb80447,0x41897a88d31d0b10ca10385dc3124,0x30cb73e0d1a0e90904a0151b4808d,0x40ec72d4f2250d11461018cb8818c,0x29a4588ae18101825ec31cfd08445]),
(0xb00608e104da82e80191c231f7c000,[0x22234cc03c65,0x1a6609c478061,0x413316a201e3,0x16e42930300ef,0x1a62302203c6e,0x14b03e08098e2,0x20859cca2b809],[]),
(0xb007096180ca82a80591c033f7c000,[0xa619130101c1,0x83130ad03826,0x1a558022491e7,0x41230ad33c60,0x61b20e12081],[]),
(0xa06716034c283061d87300f1863300,[0x226a1e6700a7,0x107334414b8a0,0xc511ded42420,0xcd7940912161,0xc53b4090ad02,0xad119070242f,0x222b5473390f],[]),
(0xb0300f01a6181ac00c160110c315a9,[0x1ac29de123806,0x221be0a6016e,0x42b16f68946,0x24021eb3954d,0x16a004432be08,0xc0bced195ca],[]),
(0xb0c00c61b8180ec00390c50261cc1e,[0x1a419dcc300a8,0x646b106280ee,0x8d30c093b90c,0x20c2b94218024,0x8d19d28600c5,0x837360962005,0x643340963907,0x106381a35248b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_54 : OK 16 L17.flatten (d16_2_54.map (fun x => x.1)) := bat_ok (by decide) d16_2_54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_55 : List (ℕ × List ℕ × List ℕ) := [
(0x9219860148c84d71d990090008701e,[0x4a418a103e07,0x1c8229a704065,0x41814ca03d0b],[]),
(0x81e0e0040f0c018641ef0c31860cc0,[0x41439ac7c0e0,0x1ac3a0a610161,0x647a44a34005],[]),
(0xb0c00c19b81852c0007034430c50f8,[0x416b10770cc0,0x18811c036a826,0x1a6600e27a024],[]),
(0xb0060f01a1d862c20c1600330c50f8,[0x223a1806a8c3,0x411a1eb3814d,0x1a71186862420,0x6c03ced50445,0x10f184aa6b162,0x4153d0363560,0x6b520b012401,0x2818927519ab,0x4168cc8028ef,0x411a9a75b10f,0x80814ce5b12a,0x2810cc75c1aa],[]),
(0xb0510e018c181a83111c0110c71789,[0xc12bd0d5818a,0x107615c1041a6,0x18d404c573ce0,0xc12b16a681e7,0x1800b54f410ae,0x1a83b006090ae],[]),
(0xb0180781a3090ec00e1304c0600cde,[0xa66a18401c69,0x64615476a006,0x83434e6030ab,0x8333107028ad,0xc519dac03888],[0x10a0484cb508e3731a883cd640855]),
(0xb0410e0186181a82941c0180d2e1a9,[0x1012dc921c6a,0x2067044342920,0x1f05a80120ca2,0x45590077b20a,0x1ea008a41ad86],[]),
(0xb0410e0186181a82941c0180b361a9,[0xa2510107a16c,0x14c0c33a9cb,0x2c0354f394ce,0x25a92321a0f],[]),
(0xb0410e0183180e89941500c271f01e,[0x1b0395044806e,0xa059c491ba04,0x1b041c6471589,0x833b56543c0c,0xab8002223d27,0x559de383489,0x1233b96568608,0x1a83b120199c4,0xc6a1e472866],[0x39045aa07315af10d81024824a054,0x2d90299e44a0ee50c41034994a150]),
(0x83c180c161c81c4fcf180180039c00,[0xa05120238c26,0x6220408524b0],[]),
(0xb0410e0186181683141c0110d361a9,[0x8129d4b4020c,0x20c40485028ee,0x4588e95360f,0x860354f4b048],[]),
(0xb0180f81b3190ee0061300c0600cde,[0x643a1855b4ca,0xa6234e80246c,0xc829da480069,0x1675203022403,0x533609621c4,0x646b1057a8c0,0x10181ca658d2a,0x7041d25584ca,0x1603a8221be04,0x1203c0a613901,0x93c0222b966,0x14b38c4143e04,0x83400a6531ab],[]),
(0xb0410e0183084e81961c01c079b01e,[0x2061152e52020,0x836b16f42807,0x20d41c0472c69,0x83621453c00d,0x83641ea42ca7,0x1a83b120219c3,0x1658288313c01,0x1651c1e120947,0x602316f429a7],[0x3dcb63420514d04a0e41892748095,0x4168399ea2b92d204031311b0809c,0x39045aa07315af10d8102483ca094]),
(0xb0220f01a6181ac00c160180c315a9,[0x242bd0a6816c,0x1a523107784c0,0x1800bced195ca],[]),
(0x931181810389150b72028464dc0449,[0x13b9e88258a,0x189020cd791c1,0x4058da63920f,0x53412e1a9a2,0x77ad4364041,0x14038dd079422,0x4699091158b,0x1e00b06b490e8,0x100724e12a98d,0xa06a60e228c8,0x66956248e04,0x608082732965,0x180424e1239ed,0x21aca4834c7,0x358827241e6,0x160141e3684e6,0x1004b9ec29c2a,0x151d28839e3,0x14101d28839e3,0xe07a96244061,0x1019caa0b84b,0x750443741e8,0xa79d211b902,0x43098b2bda3,0xb1c0820b4c7,0x1a50190913890,0x1e70044362d48,0x1c0624e83282d,0x5000da63956a,0x10e024e12a98d,0xc720cd39121,0xd311c56212b,0xd2190c13925,0x2030082732965,0xa0219091b9a2,0x8d019095b0a2,0x179d281b14b,0xd21909130ab,0x42990d1b122,0x1e00a963488e8],[0x3e0848ca26b8e1619640292c40125,0x8c37ac2d480e5611c854028c013c,0x24e1208c05c1cf1a0aa6b0dfc029a,0x4e979840515a41a20b730dfc031c,0xcc22856d4394f610093c028c109a,0x8ac69a0f4856e40ce02292c410c2,0x356c410c32bc0e105474c028c2921,0x1d2858c0623cb0105cd530dfc2c21,0x18444b1a1795c058cea44028c38c0,0x1c2850c0279205325ae5b0dfc3c40,0x1802205275c1cf40caa6b0dfc409a,0x8067a427515a440e0b730dfc411c,0x866724282a88d381707b0dfc428a,0x509718432a88d01d707b0dfc4292,0x88352c2c024a76990e7c028c42c2,0xc823856c721ea699202c028c4305,0x18626852882dee38145230dfc430c,0x2501688c382dee01d45230dfc4314,0x10460358151d0958caf74028c8425,0x2027280627356a3248f830dfc8c21,0x316d718833a928105e504028c9442,0x2127800666b94b105e42b0dfc9c40,0xc4029d017356a4988f830dfca421,0xc35a0e923cb0089cd530dfca821,0xcc081d096b94b089e42b0dfcb440,0x43520e179205499ae5b0dfcb840]),
(0xb0410e0181d8628a141c00331a0cf8,[0x1f052c6220025,0x416354f40c07,0x411a9007b20b,0x20059ca913881,0x6c0b54f4184e,0x183688cf0a808,0xd4302233cee,0x642a92e7c0cb,0x70580222a149,0x1681c04129d49,0x1a861cce0a402],[0x24c540d8d229f0389c102cfe88087,0x4c853dac800623adc9290d588095,0x8a90a1841b60e599e051d0688185]),
(0xb0410e0105180e83941c418071e0f8,[0x206138690202a,0x2035a4a70a002,0xc2354f418ae,0x107695c41c180,0x1f052c0508c82,0x1c5390106a90c],[]),
(0xb0410e0184581683141c0180d361a9,[0x20f5a804188a1,0x2481d4543160,0x2000ad071952a,0x190221453840e,0xa5844379a05],[]),
(0xa0661e034c303061d80330f1863300,[0x41699c8280ef,0xad4182203ce9,0x41321ed3b8a0,0x1a732022038a9,0x41695c730d0f,0x10733409128a1],[]),
(0xb0410c2180d8628a141c00331a0cf8,[0x14712d8f01030,0xd070c8542920,0x223b16f6a808,0x101adc909ca2,0x190380222290e,0xd048c85429c0],[]),
(0x9311818003c90d0bf28284347e0000,[0xa32342644009,0x530dc9829a2,0x8032c6163c4d],[]),
(0xb0410e2180d8528c141c00331c1cf8,[0x223c1830290b,0x19010ce853820,0x223b2036a900,0xe8132036b820,0x413a1706806c,0x2001adc911caa,0x4143203028ed],[]),
(0xa0220f01a6181ac08c160180c315a9,[0x10c390106a8c5,0x244140d5bcea,0x1c4030e67c1a2,0x2002204b32547,0x16050443425e5,0xc76a184040a9],[0x18e81418d7a54570c8b080d98882a,0x1d003044b2258e2b4707a8e648a48])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_55 : OK 16 L17.flatten (d16_2_55.map (fun x => x.1)) := bat_ok (by decide) d16_2_55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_56 : List (ℕ × List ℕ × List ℕ) := [
(0x8706618303e83ca0700300c999b300,[0x2242586780aa,0x2262d06200a3,0xa6425816ac4e,0xa6409a162d20,0x22435864acaf,0x412b1285a8c3,0x82a5ae0bcc2,0x18012c832c026,0x417a8a81b124],[0x3cc84c0ed72d8100c452291d40a83]),
(0xb0430e0186181a83141c0180b361a9,[0x1016b8a74c186,0x3002dc928cea,0x242bced5818a,0x1852354f38408,0x871c506912c,0x10488e8191cb,0x230d0e5412f,0x4514507a16c,0xa43818d83d0b,0x160808a44bd43,0x1a861cce2a404,0x2c0354f718a7,0xd430a473ce6,0x803a170608ad,0x12c6850e79cc5],[0x214920da713d8b014d07051cc0551,0x3e0520d660352a430e2704bb81151,0x3dcb63420514d041c831252741541,0x1d2823dc582c4333001534d582845,0x256a11c20219c86b06f814dec5121,0x8cd5c1ea61c01411232b8d485411,0x256a11c20219c86b06f814df45501]),
(0xb0430e0186181a8314141180b361a9,[0x2869cc9281cc,0x8541d506ac0c,0x1cf3258d1a022,0x52316f3854d,0x1e052cc320445,0x2d0312e298ef,0x10f230402994d,0xc0704436bd2c,0x8e4258d81cc2,0x60488265bdd0,0xb810622bd47,0x12e0206269a07,0x53902c83dab,0xd0b12e79cc5,0x6012dc97860a],[0x28e51ac90321ed089c0624e5c0a8a,0x41ee6b16a4a0e6290620812d00aa0,0x44d3a543600ae7ac9041925c0aa2,0x25cf6360642d402906209caac0aa8,0x48c33e0369409428ee12cea010aa,0x3e0c704884940d1a8463aced8118a,0x3e0520d660352a43047704bc011c8,0x3e0520d660352a43047704bc411d0,0x1d093160b231cf0b44050ce84288a,0x112653dac82005188eb0b8f5028a2,0x342b191022c12a038cc79d2742aa0,0x1d093160b231cf03461508e44308a,0xce92b9707a8060a082634dac818a,0x3dcb80123320a40a9823b4f4081c8,0x24a2501c71c1ac0a16679106881d0,0x148d188c80812753e0b730d208294,0x242f22dcd50047330682c111ca08a,0x39045aa07315af1b04102480ca0c8,0x212b6b14f810e0188a60b8d8ca282,0x142a13809418e46b06f82cdf4aa80]),
(0x9319818101c92d09f30244347a2000,[0x1c341589019a4,0x1854a0c3701a4,0x47a98713901,0x140214ee0c102,0xe303c4162c88],[0x39672a4cc43db01a841010b5c001f,0x1cc32204953d900940d72cf9c011d,0x254342c823b5f0730c10149d4019c]),
(0xa0380f01a3180ec80c1500c061cc1e,[0x646b106028ef,0x643a1862a9a0,0x60229ac599e8,0xaa5bd0410c01,0x10c392066a803],[]),
(0xb0610e0183180e81961c01c079b01e,[0x83614e8541af,0x1841b54f400a7,0x83621403c0ad,0x1856a1e43286e,0xad621e470066,0xac1b54f71888,0x833818d83d0b,0x83432006a8e5,0x100736073112c,0x185305a850dcf,0x1a54302623dc3],[0x1ccb24125635cf50c4102124c4a30,0x8ce381e84b5818116a28cef45015,0x15e6426076b96c504031111d45830]),
(0xa0430e0186181a82941c0180d2e1a9,[0xec241a8138a0,0xa222d8a041e7,0x20f52d8401443,0x18b141ea21467,0x20f2280258d85,0xf5048533563],[0x18a4488ed1a18e7ad50080874884a,0x41e2680a90b9061b1643a85a88a0a,0x48831c0b515c2634707a4d78aa02]),
(0xa0430e0186181a82941c0180b361a9,[0x188241a7138a0,0x452291058d8f,0xc309a8791ca,0x23306a441ee,0x45229105b00f,0x1ea02cc320825],[0x404471d43599054b1ed080638888a,0x148e041eb4854d4198710cf008a0a,0x48831c0b538a2634707a4d88aa02]),
(0xb0470e018c183286107c030187b3c0,[0x416a1e670189,0x416b128301cf,0x22619cd5010f,0x41331287b9aa,0x10c33407138a1,0x22435464bd8e,0x3111c95402f,0xcd4300513ce1,0x226a1e648d8e,0x41038c81b584],[]),
(0xa0490e0180d8628a141440329c0cf8,[0x10c141a753820,0x20302dc909ca2,0x2269de362c08,0xc53d0223426,0xf52cc508c82],[]),
(0xb1010b0183180e899c15080381cc1e,[0x83341a751520,0x127214d06b860,0x1b021c054b866],[]),
(0xb0510e018c181a83113c0280c69781,[0x10d3b12e30405,0xae484e8831a0,0xc12bd0c011aa,0x1c5484e81b1b0,0xe1495c85b1b0,0x18d2a1e139006,0xa46182d53d00,0x1a1021ec71489,0xe14360e60125,0x4058cca811e9,0xc07944b61d4d,0xe9041a8115cb,0xcf029ac59482],[0x250b81d8e028626848533c2900a91,0x41ee6b1283148a5806209ca481191,0x144a2418d78c27580c9438e805111,0x20c0695307b1445b86209ca485811,0x20022158349c2b7c1cd5191048291,0x38018298941c436ac8533c2908891,0xd3021d8801561789cd5191048a11]),
(0xb0510e018c180e81919c0280679fc0,[0xae1a58d09d10,0x3712014284c,0x20141ea70d69,0xe82b6093380c,0xcc6948f3a808,0x36b9e440989,0x11894f4ac90,0x22500645b9f0,0x1862b54f41007,0xe8695c964006,0x411820922dcf,0x10f510a61b581,0x38090e51121,0x604b84169208,0x1189ea72c90,0x1140835a9c9,0x30b9e44b450,0xcc281a8510ef,0x18d410a61bc0e,0x107281ac4b8d0,0x3790226394d,0x600912e7b44a,0x12c741a719501],[0x39e35992a6c0e512081030e300a8c,0x1409609ea08d68392066b91b4300d,0x398a6c168798a910c8101d1703184,0x100a79cce5a123105856c0ab05105,0x21e36996e641251288101d170580c,0x41ee6b16a4a0e62904100d2d48294,0x29246a1707b0c72b84100d2d48a14,0x2c8f408d01958e6a8e10251148a84,0x29a85c12e798a710c81030e30a884]),
(0xb0510e018c181a82911c0280a71b41,[0x221add07812a,0xc25148c5a1e0,0x67942b69d4c,0xa47b0023214d,0x1a203128215cf,0x158ccf49150],[]),
(0xa0430e0184581a82941c0180d361a9,[0x184838a8134e0,0xe42c1a80398b,0x16c241ea388a0,0x10d71cc960404,0x184815c8534e0,0x8c695c77c100,0x20d438a4030e9,0x1c043126389a4,0xe82b60c0b880],[]),
(0xa0490e0105180e83941c418071e0f8,[0x1842b6070390f,0x20d39128281cc,0x107695cc1c080,0x1c5610e8801aa,0x1c0829212184c,0x12c438b0328ed],[0xe09034817b0453b90652cd4ca049,0x25063b86a0b1a2015647c0d24a089,0x547338605b1a24948883cd58a841,0x2503388af0b9a40320652cd4ca881]),
(0xb0510e018c181683111c0290c71b41,[0xa152d8681de0,0x1a1610ee78106,0xa46b04f42806,0x14f0916360806,0x2d231c879c06,0x5588cf4b550,0x2d619c778104,0x10c31c802b82d,0xae69c494400c],[]),
(0xb180098073083e86167f003001b300,[0x2223e0a03868,0x2080806432445,0xa241e25b823],[0x1d4d5bd9072503114810186284883]),
(0xb1310b0186181a829016098c0315a9,[0xaf229a858580,0x411ad0f80149,0x1cb8240131c62,0x1e8229a510580,0x2c03545721e7,0x817940d51d0b,0x1cb8240208cc7],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_56 : OK 16 L17.flatten (d16_2_56.map (fun x => x.1)) := bat_ok (by decide) d16_2_56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_57 : List (ℕ × List ℕ × List ℕ) := [
(0x9261801963093147c670040e01b300,[0x1420820329106,0x223354e040a9,0x753dc5230c3,0x22540ce43403],[]),
(0xb0510e018c581683111c0280c71b89,[0x2582d0751920,0x2d614e87a4c0,0x5305075c18a,0x1864342503ce4,0x253c1804a90b,0xa13316a3c1e8,0x663ce522daa,0xe0424c582dae,0x25328e87c18b],[0x1409609ea08d68390cd7411b40471,0x3ced831cb518a81a4022051a40885]),
(0x63061c61132830b876043008003fc0,[0x22230eb43c60,0x2248da722c08],[]),
(0xb0590e018c180e8191144280e58fc0,[0xcc23d0a1940d,0xe82b6093380c,0x1ac399c329008,0x6a791623002c,0x686b127238a6,0xa369de602d89,0x1866bd05228e3,0x4102c8f80d49,0xa03a1703292c,0x4100d4f72c89,0x1ac41c8e28c06,0xcc4148a6bc07,0x1c668d070b124,0x2004ad05128e1,0x20d41ccc48cae],[0x41ee6b16a4a0e6290610092d40464,0x20022158349c2b7c0ce6a91040465,0x198243dcd824a72286102cb5c0564,0x298223da582d23438e10185041164,0x2d474b9e81b586290410410341464,0x10a27306f800e9099a85a8fb42845,0x250d82d4f71c6629041030eb45424]),
(0x8171880031c91c93eb0a08001001f8,[0x430bd0b380ca,0x671052a7c008],[]),
(0xb0190e018c180e81919c4280659fc0,[0xed43123281c6,0x18869c8e30065,0x10d7312701464,0x1a819c8c019c9,0x1862b54f41007,0x1077258d81460,0x1ac3a1e6710a3,0xe86b12e2c066,0xe86b8a64c183,0xa7321706240d,0x10d38ccc710a9,0x18d190e8019cf,0xe04c1a8599c5,0x1007360721923,0x1c918107141a1,0x1a01b128215cf,0x83701ac0bd02,0xc23d0d51466,0x1003b605724c3,0xa4619077adaa,0x1883b546190ae,0x20d3a4c572d01,0xc9395ac5a910,0xcc2b54f41167],[0x41ed480c83b86a289840acec410a9,0x3e0c70d061240551da40acec41191,0x41ee6b1283106a588a101cc4011d0,0x21862bdcd81d221a88102c9e41544,0x3e0520d091358b519c101cc4018a8,0x5237a9ae5810629047830ed42845,0x31043a5ae515e3140c102c9e42a88]),
(0x90f18c0111c89d43d71403880001f8,[0x221ad403be09,0x430c0ca58109,0x62384cf5a809,0x430a1e681d49],[]),
(0x81708a0031c81c93eb0a08001001f8,[0x75247028444,0x833c6220565,0x206025626846e,0x14b041e37044c],[]),
(0xc2187084343800861c063631e670c0,[0x1ac3c022280c8,0x416be07180c4,0x41239af59860,0x645b5c22bc29,0x1c458c0913d41],[]),
(0xc20c70442a38008312270708c41789,[0xe82c1ed600c1,0x18d8148608107,0xc129d107b1a0,0x8052d0c49a02,0x1aa490201c102,0x624adee21c0a,0x70ba0c7aca3],[0x144d304e323e09638085a90909045]),
(0xb26116010cd03d07d8130c31863300,[0x225be0430065,0x415be032a886,0xa63818d13d01,0x500a96440067,0xcc2b569381e8,0xa67adac09d22,0xa66356f40527,0x2000a8e823843,0xa67b04149d6d],[0x2969439f060c4d3148101c9bc8413]),
(0xb10708e180d942b01010c83387fc00,[0x83115ac5b820,0x22231656a860,0x41611451ac0d,0x832a4418356e,0x646b12e11401,0x16c115ea19c24,0x51ae0911c81,0x832b12e13601,0xa3590e90ba02],[]),
(0xc20670040d380091930c4c447c00f8,[0x69698412ade0,0x4168d2602de7,0x415b8c903d47,0x227a46672da0],[]),
(0xc218700424f8008e046c060589c01e,[0x2243e0d018a9,0x1e468ce62b809,0x412c1ed0190a,0x48684104b0af,0x6433d4e6a407],[]),
(0xc260700423380098118c3c3606168c,[0x18d1049000d07,0x2d3be0800c45,0xa27982772da0],[]),
(0xb1c100e198184e819010cd0181cc1e,[0x1a0619c34248f,0xa982dc220023,0xcc3b54f20103,0xa63b1644006a,0x16053e013a446,0xa0429c13c04c,0x1687a9a7094c2,0x1ac380647b8c8],[0x41e432563409853b9a10290380654]),
(0xc260700c21780098118c2c2606328d,[0x2f2b4074a0c3,0x100241ed61c62,0xe00b566808a8,0x18d8200111c64,0xc54adee09c0a],[0x40331d8a589cd2a5f02207d41071,0xc077c1ae2888c3214b484dc810d1,0x20865a9c560e0d3bc020a4dbc9051,0x8077c1ae28c8c3214b484db49061]),
(0xc250700420f8209800ec0446858ee0,[0xce5148903d63,0x1e06a42829046,0x12023d023342e,0xc02bd69691c7,0x519a077adae,0x10a209600c12c],[]),
(0x409f416464388009b394c238780000,[0x41194ed33c80,0xd19d0913c81],[]),
(0xc250702401f82098106c0c06858ee0,[0x1265148e1bd60,0x1c62ade0490ea],[0x20865a8ae6880c3a42383cdc80315,0x140752dac12023711267c0dd00325]),
(0xa1a1086198180e899011ce0181cc1e,[0xcc3b548201e3,0x2054adc218024,0x6469d2532c0c,0x16c39864541af,0x18b01e037988a,0x2055a4640b802],[]),
(0xa1390b0183180e89901508cc01cc1e,[0x837958d59d00,0x8c1b548381e6,0x10b7954218024,0x64430ad51de0,0xc76360e22403,0x8363cca42c0d,0x6d6110f31407],[0x3947636044aca878c410191b0045c]),
(0x98190b04243030b01a15c80061cc1e,[0x12f2802222da3,0x1c05a4c409c62,0x832a1276180f,0x1cf62d4218024,0x2253200595cf],[]),
(0x98c1082ca031808310d668030c45a9,[0x245b9454c180,0x1ae8240409443,0x60488e6821cd,0x12c5b820314e4],[]),
(0xc20670442a38008196054948059ee0,[0xc32c1ed3810c,0x10728cd07b1a0,0x834004162db0,0x224adee20c0a,0xc32a0ed041ec,0x1ac320e500e04,0x1602284163930],[0x2967201c56be034244c304d589085])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_57 : OK 16 L17.flatten (d16_2_57.map (fun x => x.1)) := bat_ok (by decide) d16_2_57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_58 : List (ℕ × List ℕ × List ℕ) := [
(0xc20c70442a38008312270b08071789,[0x266a0f0030af,0xe80b59079805,0x107298307b580,0x18d8182521d00,0x262b59079107,0x16a200698384c,0x411bd404b90d,0x69129ee58404],[0x20265a8ae641e3200ed124d249085]),
(0x9819081c94303089b210f60c667000,[0xa63b4415020f,0x1c510e095a024,0x41238a95c060,0x412a4ed18204],[0x2cea231267b5c828c410406380057]),
(0xc20670442a38008192870948059ee0,[0x666a0e5031f0,0x22729e04a06b,0x1072c1ed600c3,0xa22c2263930,0x41029ee20d2b],[0x41e9405cd12d4431cac00cd4c9085]),
(0x9861081c1330c0a1b81730c1e03300,[0x41338e9040ab,0x4101c83341a5],[0xc4722dec541cd2a1210188740057]),
(0x9981005c4c3301182610bc0163ade0,[0x416106e04169,0x2281069031ae,0xc553e0d42407,0x1077a98b2b806,0x20d1a54609402,0x65518107a5a8,0x1c158c8254188,0xe853dcb2b006,0xc503e0d42927,0xc02a92d3c1e8,0xc57a92d3c008,0x1b00254620ca2,0x12168c823320f,0x1cb0314810ce4,0x1007a98b2b8e6,0x10703dcb2a986],[0x41ee6b16a4a0e6290620812d800a5,0x20a43a60a58cce7802c1351c801a5,0x10a882cea4b9e33002c1351c808a5,0x41ac43dcb51cc520c41024c3c1407,0x29703a12c798a4184026b91781605,0x254b820e5239e33002c1351c820a5,0x25864386b395a450a0103ca5828a4,0x396a6bd1061062094063a4eec4605,0x1d897c10b514c32002d1390804905,0x3e0c439ab50824194063a4eec5205,0x3d883c12b518a4184026b91785405,0x2d493920540cce7802c1351c880a5,0x39671a50c3114568a0103ca5881a4,0x29707a50c394c32002d139080a205]),
(0x9981005c4c33011826107c0163ade0,[0x8348830639a0,0x2270c8c02570,0x416106e04169,0x640b9b06004b,0x69680227b206,0x20d2254509802,0x2260c8e4c160,0x227106c82560],[]),
(0x9981005c4c3301182610cc01662f06,[0x18a3ac41401cf,0x140395c134048,0x415416e69005,0x41010ec4b96d,0x201288e3c165],[0x2d89518a72360e43c610091080253,0x29707a50e398a41b44103117c1603,0x29707906c12507334a1039064a203]),
(0x980708a4a0300d305091883c0c50f8,[0x413b9eb1b0c0,0x1ee0ac06110ec,0x6671c024a830],[]),
(0x98190a84a0303109d21608c067fc00,[0x418140e5112d,0x4123caa5b460,0x64104055a9cf],[]),
(0x98c108a480f1108c30178033619c20,[0x837140b484f0,0xb3118f284ee,0x52256681dcd,0x17008c8553840],[]),
(0x9861021ca030c12658103f01800cde,[0x6431dea734a0,0x8333cea5b4a0],[0x21cf534eb3312101483140b38a04c]),
(0x98190a84a03070b01c16c80261cc1e,[0x415b94504189,0xa20b94c48170,0x1892b88309962,0x6449c062a1cb,0x22629c57c160],[]),
(0x98190284a03070b01c16c90061cc1e,[0x415b94504189,0x1e5030830ad02,0xa95b8011c044,0x834b9e05b0c7,0x41629c57c160,0x10e194c70408c],[]),
(0x98190a84a02070b01a16c80061cc1e,[0x83714c762120,0x83498a7021cb,0x1c02a4640ace2],[]),
(0x98c1089ca02140819276380186701e,[0x1c5024411c0e4,0x41498a7021cd,0x1c8114c783020,0x8352e0d6240f,0x835a92d7c00c],[]),
(0xb18110190f08cc99d87000c79e001e,[0xc5241eb52460,0xc54c1eb10c01,0xc58292218024,0x414b8d03a808,0xa60248b0c1e2,0xd02a96410061,0xc58296410061,0x2002a822238c3],[0x41cf4a96860c4521cc1035230a500]),
(0x88e1081ca030c0a19077380980331e,[0x12e29c0b110c1,0xee5a4c518824,0x1e9580e333485],[0x212e634e45bd410404530c6b02145]),
(0x9861021c8331c081b01334c9e03300,[0x2b388c5181c4,0x20b11c640a80e],[]),
(0x83c1103d060782c3cc180183039df8,[0x430b9698010a,0x438040b725aa,0x430b9aa48208,0x857b16d34007,0x221ad4d49208,0x2258d286b810,0x628040e6a54b,0x411b9aa41a09,0xa4530066bcf0],[0x298d5bd0918820290e67408f4aa01]),
(0x86c1043d060d8233d000787c0c61f8,[0x438040e69d0b,0x620b9a838206,0x628040b41dae,0x620adc7800cd,0x430ad0d38206,0x2258c903a1a6,0x411b966424f0,0x43584c78380d,0x23708e682c08],[0x310669e0b7b8a408123128c905403,0x28a44a1ac32c203bc627408f89409]),
(0x98190a8480f070b01c16c80261cc1e,[0x8371d69400a6,0x64339e84b007,0x8e28c0c4a167,0x643b8082b0c9,0x1c321d804a0a6,0xc83806483dcd,0x83730c85bce5],[0x296e40404288c74b5837c0de80155,0x1ca8799cb5260c68403110414a150]),
(0x81e1081d0307c361a613c001860cde,[0x4a0adc8800ed,0x12f2988338188,0x225a9278390d,0x414396a040e9,0x224292e040eb,0x12f2998440067,0x837b16d2c006,0xe80b96a28049,0x607b164341a5],[0x120b6b14f7040940c47314cd42911,0x1d8d4a14f3040522dc314078c8107,0x416c4b94730403114886bd0b0a901]),
(0x986106044330c106299c0307818cde,[0x1ee5b14230025,0x41439b05a80c,0x80b20971c4b,0x414a1ec6ac10,0x1496c1e218024,0x100808e9731a1,0x1f0534411a404,0x830292d341e5,0x1069c4823923],[0x396a6bd106192320447014eec4215,0x39b052d884bc2730c45200e284603,0x18e5189e8241a10396c4a842c4605,0x2e066212753dc1014831352b45203,0x3e0c439ab51041018e32a4f085205,0x390582d47134cf4840c1908245211])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_58 : OK 16 L17.flatten (d16_2_58.map (fun x => x.1)) := bat_ok (by decide) d16_2_58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_59 : List (ℕ × List ℕ × List ℕ) := [
(0x98c1043c4631814c23107e00039df8,[0x437040c42570,0x6280409431ae,0x8a4156783ccd,0xca41da573c8b,0x430b9b06010b,0x2240c905a5ae,0x221b9a80416c,0x857a92d3c006,0xe67a98b23805],[0x416a4bcec41862290206b91841681,0x41ee6b16a4a0c520c4101d2dca280,0x3dd052d87498a418820435240a281,0x41ee6b16a4a083398410152e0a288,0x39f05a5aa620e620c410152e0a2a0]),
(0x9831013c7030615038107380f381f8,[0x430c16e480cd,0x4380409331ae,0x437040c82566,0x430b9205b206,0x430992d5820e,0x8553dcb430c7,0x4130c8e6b170,0xa452cef73106,0xd825481bce2,0x4309930581ae,0x1e7400856b149,0x857a98b3b808],[0x40c4439e92b5870806252c4d01621,0x254c6b96f81cc520c410212e0a220,0x31692154f718e8080626c087ca221,0x41ee6b16a4a0e62904100d2e4a228,0x41874154e4b56620c4103cb00a2a0]),
(0x8c6142044338c0419064373980331e,[0xc5139e802827,0xe8104c56bdd0,0x1cf2a16a124c1,0x834ada051dec,0x18f5a88928066,0x18b500a649dc4,0x41320ee7c0a0],[]),
(0x8f0140c401de60c380e0760c0ffc00,[0x89414625802a,0x624840f23505,0x661d6a83dcd,0xa44a16a1b1c2,0x105490225c06e],[]),
(0x83e1600480d3c099a19cc00061b31e,[0x107339e958ca0,0x1e62a54240027,0x1ee3a48830065,0x1eb2984a40027,0x12b0190511dc1,0xa67850712d2a],[]),
(0x2166847fc00100598e68f4f8003300,[0x1ae4088328026,0x107104832b5c6,0xe8088c5181c4,0x1020b9a520cc0,0x1a7080a622843,0x1cd0a0c520043,0xe8089c430065,0x1a01a18b0a482,0xe01b9900bc82],[]),
(0x80f9380420d0f2478808f4fe000cc0,[0xc5239e75b060,0xa621d6e7a860,0x16f1904830025,0x833bdc6080a2,0xeb20cce11401],[]),
(0xa18101c7c0001c7c1f0c7c70001df8,[0xc5235c8500e9,0x430bdc8600eb,0x23788e86380b,0xc5690e853809,0x610096c43e0e,0xa4019494360e],[0x2e0f71ccd6250520c4102810050c0,0x296d60403114873412873ce18a009,0x29ac5948100c47341c943cc94a00b,0x296c6840520c4e4a0e683cc94a019]),
(0x81e148050327c101b873c001860cde,[0xac4990e200e3,0x12f380a610d01,0xe84b986080a2,0x1e9300e8208a3,0x413a92e7c100,0xc21a095b865],[]),
(0x83e1206440d3c319a01cc00061b31e,[0x169380a618504,0x12e3a0642ad86,0x16f2984a38028,0x1e62a54240027,0xc55a9070bdc2,0xb3384a3c0a8,0x93bc8c2b506],[]),
(0x83e12064c013c319a00cc03061b31e,[0x10e3ad8428066,0x169400a6228e3,0x93bc8c33505,0xa65850753dc2,0x10770cc52256c,0xc572c2242807,0xa67a90712d21,0x1e02a44a434c7],[]),
(0x1f8107c7c0031c1c07007070001df8,[0x625840f44187,0x1493918b33505,0xe8500a9610cb],[0x260f71ccd62d4520c410201000fc0]),
(0x83193006180e33c00b81360a01cc1e,[0xf61483124e1,0xc53b1e468070,0x563c41225a3,0x1e061464124ed,0x412b5d062c0f,0x20f6b041380a6,0x83520e673c09,0x415b9b041409,0x84ac8a119c1,0x563c223a5a4],[0x39f0494e222ccc501011b4f844115,0x3e0c41c896b8ca5844500cef84815,0x3a063b4a95bd444040313020c5150]),
(0xf0000fc007de03c00f078070e39c00,[0x430b6057808c,0x436040f2ada4,0x204280c91a0e2,0x4120d8d83c05],[]),
(0xb18110194c10f298407c00c679801e,[0x2062a96408062,0xb00182222923,0xc58292218024,0x8303dcc31d05,0x2062a92220023,0x1245be06400a7,0xc54c1eb08c02,0x835be053a8c8],[0x24e67b1d0504086948312cc800a1c,0x250b729f06840311cc52310f0a20c]),
(0x43180f199807b0ae3071300200401e,[0xc5480e312c81,0x1c60204122583,0x105038e122443,0x1c72a46412001,0xec341025802a],[]),
(0x8319300404ce330e3066060a01cc1e,[0x18513e0d01c29,0x14f4950218024,0x64719285bc07,0xe672d901b404,0xb395c38288d,0x1ea2a4640a002,0xa601c836adf0,0xe0339b01b164,0x1ea2848312169,0x835b8aa32407],[0x106e2a8ec08a005b4cf4250084055,0x21e62b1c452d27804031351b0405c,0xa0a325a33a08b730a103cc4c5054]),
(0x98078181f03c007801833331e7b300,[0x1c20b58430065,0x416b9e433065,0x8c1bdc24802a,0x1207a8833c188,0x56984142dc7,0x97a9071c164,0xe1348334025,0x1801bd4912c81,0x6463dc250029,0x75a12a2c1e6,0x1075812a341e5,0x227358428066,0x7820a652da9,0x5698e812e0e,0x97a8e82416c,0x107800a64adaa,0x56990712e01,0xd2c04e410c7,0x1e052c8c38528],[0x212e6a9e10148b60c47340aec0c13,0x3e0e6b1473040520c4942cc942c03,0x3a0f5212c39483104066ac2a42d01,0x192e3ad8850c4d8148103cb382d10,0x3a0f5250311ccb604052352a84413,0x320f425652394100c473350f04443,0x260f7358522d43104073201084c03,0x2d0983d810394521cc31350f0904c,0x214983dcb61cc3114810352a8910c,0x3daa4b90b6148101cc3140aeca10c,0x29ac839e5204073250312cc94a80c,0x254883dc31148c399a102c2a4a814,0x30eb4b8cd80c485040523cb38a910,0x31cd83d2312d4521cc1020108b00c]),
(0x83191086180e33c00b80360a01cc1e,[0xa84b88310141,0x1ee4a16220023,0x412c12e6ac0c,0x1057248a10061,0x647992862807,0x1ee4244b18024],[]),
(0x83071026180e0fc008e186088c50f8,[0x20f690ec580c5,0x1c04a8ab1c102,0x22799283a80c,0x12e4014228c24,0xce0288b0a202,0x600a9874c04e,0x20d03164198a7,0xc52350f81d6c],[0x41ee2902d49d680284c30cf1c40a9,0xc87641ea32d05125c10345a048a8]),
(0x40d8c31860c6308e0de5f60a004000,[0x41214c703469,0x22220a934060,0x22215093c060],[]),
(0x73000f6018d8320e3c15003260401e,[0xe0341a119444,0x147800c223023,0xc501c411c1a4,0x1470186414101,0x2055802219de4,0x2283cca5b005],[]),
(0x70c0037860d8320e0c6536cb804000,[0x22214c703470,0x41301ac1a504,0x6403a0b39546,0x226b0a0324e8,0xc5205c703462],[0x29266b165438f078c410108541053,0x29a42b96661d3078c41020a208113])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_59 : OK 16 L17.flatten (d16_2_59.map (fun x => x.1)) := bat_ok (by decide) d16_2_59 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_60 : List (ℕ × List ℕ × List ℕ) := [
(0x73000d9813d8c238307430c9803300,[0x4121d8d82460,0x71408332c25,0x416346449c08,0x22399a982005,0x1388c56c124,0xe00c0832bc46,0x224a0e6680ac],[0x3dd05a9216b103114873009501143]),
(0x807912066009f3182980333e60001e,[0x1ee2982220163,0x16770946080b0,0x1ee2984b18024,0x1c629c6408142,0xef6008311921,0xc512cee0282f],[]),
(0x8f0140c019e61c300ce6778f0001f8,[0x620be07480c8,0x1ec424435002b,0xa46c16e3b006,0x43784e64c008,0x14e62ca443409,0x4100d283bd90,0x18f4a0625182b,0x411bd8832927,0x4178d093b006,0x16a038854b1a8],[0x41ee6b0a45a8624a0e10192e8088b,0x2dac4a020398a453c62838cac8809,0x3dd062862398a46a12102cc78880b,0x41cf5a8e608062291286b0c9c8819,0x3dd0398622912a42c20634ca48829,0x1a077b8206b0a45a8624a0c908889,0x41ee6b128398a4188205a9300a801,0x41ee6b128398a418961029304a803,0x358e83c20290624a8e642d1f8a809,0x296f4a0a4634e608062838c78a881]),
(0x8f01c00019c61c3c0ce6778f0001f8,[0x1f031c6220025,0x620bd8938106,0x43785283b006,0x411be07490c8,0x4100d283bd90,0xe530ad44169,0x4178d493b106,0x1a02416e330a7,0x23008e663e09,0x61788c744009],[0x3dae811073154962c4100ce204078,0x41ee4b0a452c62698203a12e84089,0x41ee6b0835a928398410152ec40a8,0x3e0d310627254b29c20430bd840a9,0x41ee6b0c55a92820c4101d2f040b8,0x41ee6b16a290624a0203992f44209,0x31e9741a61894b290203a12e84221,0x21ee834e91894b2982023126c4229,0x35f0720a652c623a42023126c4289,0x31ed740e64a16a20c410152ec42a0,0x258b41d4f299c4080626c0bd842a1,0xe057ac8a7192d3a0410312e442a8,0x31ed740834a16a3144101d2f046a0,0x11b073d8b524c541c4100ce204780,0x3dd05a8624a0e629020634cb09801,0x29cb83ca43992818820634cb0a801]),
(0xb18118010f08cd987800c0379e001e,[0x1f02996220023,0xc51c1eb00489,0x1788a642967,0xd02ad2410061,0x16f200a66886c,0x207890732985],[]),
(0xb18118010f10f09e600cc03679801e,[0xa6241eb48460,0x166794221c004,0x41500b062cce,0x20f32c6411ca1,0x60791072a566,0x1f02ac22180c4,0x8359507325f0,0x415018d33dc5],[0x41ee6b16a49483120e10192f8a404]),
(0xb18108398e18e29c181c0000e39df8,[0xa623e0a38168,0xa65900f4a150,0x430b9706012d,0x411c1804a9cb,0x437040c4a9b0,0x857994b44007],[0x2daf425875106e314410412f0a118]),
(0x5818987c0cf001e078030301e7b300,[0x821854d5812c,0x12a6c08238028,0x641258b5382d],[0x312d4148100c4b7414733c6e81017]),
(0x606661e3c03c00601803c3c679801e,[0xa071883131a1,0x8130dae59cac,0x1ac32c221a4a4,0xa05988313981,0xa02196c7086d,0xa01196c6902e,0x432858b6a4ce,0x16e3346409ca2,0x64301ae5a0ac,0x223016c6a8ae,0x1cd200e833c65,0x18b1012a34025,0x83700a642da7,0x18b300221a8a4,0x16c080a64904a,0x22600a64b96a,0x1cd28064120c1,0x1ae200a638868],[0x41e5239a31316a484083992fc0451,0x25873350312dd05148103c6e4045c,0x3163115cd3a8c98040443ca1c0551,0x3543115cc3acc98110103ca200554,0x25810148b70c505350733c6e40d14,0x312d41ccb70c505040523c6e41113,0x41e83840c58c4a4b9a52192fc1114,0x29a570c4b330e98040443ca201151,0x2d8570c4a334e98110103ca1c1154,0x31252040312dd051ccd43c6e43051,0x39eb5040730c4d614894409a47003,0x3dc52250730c4d62d410409a48c0c,0x3dc73358520c4102d4944064cc030]),
(0x80f930066008f3182984333e60001e,[0x833bdc6480ac,0xc571d6218024,0x8331d407a5c5,0x70bca66904c,0xa6139e758c20,0x837a4c5628e8,0x1ee31c83124a1],[]),
(0xbc0102386e06e0bc30f47008001df8,[0xc52216a481f0,0x4309d8d481d0,0xc523e095810a,0x2238dcd83009,0xc522548801e7,0x411b9003c18d,0xf0025c228466,0x8533ce042d2a],[]),
(0x9e0180383e33001c070c7c70001df8,[0x6243201038eb,0xa623daa38128,0x438040e431a7],[0x39f04ad4d61cc520c410204444cc0]),
(0x80f930065008f3183184333e60001e,[0xe033c41230a3,0xc72bd6220023,0x837a4c5628e8,0xee2984118164,0x1e061c831192d,0x222ade7734c0,0xa6384835b9e2],[]),
(0x7878199f03c007981e30301863300,[0x4809da6480aa,0x416b906200a3,0x1070954932c4d,0x168864429c7,0x221b1ae51489,0x223340e410a7],[0x297063d21038e5219a31206401047]),
(0x80f930045008f3383180333e60001e,[0x1cf280640b0c2,0x837a4c762808,0x64329e7724a0,0xc53916a7b803],[]),
(0x8781203e0e0f026060038380e39df8,[0xc523e0c401a7,0x430b9ab4820a,0xa66900f5a190,0x2280c0e6a96c,0x43605498380d],[]),
(0x818e19c0fe0fe1e3f8e00000001df8,[0xa62410a6012b,0x620bd48700ed,0xa6510103b128,0x434040f538e9,0x1493a04330024,0x1474a0c518082,0x12a21e06400a1,0xa6510e802d30,0x234092a7b4e0],[0x41e311ccb51481039286b00bc03c9,0x41aa4b164198ae41c4103ce2040d8,0x360c5a92629062081c83bce208303]),
(0xf80603d0e23018000038380e39df8,[0x435040e5c12d,0x1ec399c024105,0x6158949639a0],[]),
(0x9f01003a1e381c000f07867ce001f8,[0xad23e07400c9,0xa43b58f024d0,0xe6604a41c1e2,0x43504e67418b,0x8563d093b546,0xf430855992a],[0x2dac4a02039862540a47b8c980869,0x41cf5b4624a8a4398204312300899,0x41ee5a928398a4080626b13004861,0x29cb634a4399280820313ccb04863,0x3e0a7358b3150720c410240f84878,0x3a0b315e820d8d3a441028c884a28]),
(0x9f01003e18181c0c0f07867ce001f8,[0xa46be07480c8,0x620b207500cb,0x2200d4b3b1d0,0x16a605281b9e2,0x23508c77418b,0xa4034c743e09,0x4100d4b3b1c6,0xf430ad59d2a,0x4100cc75418b],[0x2dac828204a0a4188e67b8c9c1861,0x41ee5a928398a4080626b13044861,0x2daf7410920d87314410292f04a20,0x34c84a9eb2918e188203c0c904a21,0x2daf7410931d8520c410292ec4aa0,0x3e0a7358b3150720c410240fc5860,0x3a096b1e73154b20c41020c6c5a20]),
(0x8e0700e608cc338005850a03f7c000,[0x222154962c60,0x22218ac0346a],[0x1a0f4b0e473505584031291d01813])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_60 : OK 16 L17.flatten (d16_2_60.map (fun x => x.1)) := bat_ok (by decide) d16_2_60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_61 : List (ℕ × List ℕ × List ℕ) := [
(0x8e31011e060c0f8004644a02fd9020,[0x222a4ca1b880,0x412992a0388c,0xf1ad8d490a7],[]),
(0x91d1888103ca1d0bda108e0003de00,[0x23141e04ad45,0x8a7a04330027,0x62584107a924,0x10b23c623002c,0x61114808212a,0x430957050128],[]),
(0x83e1c0004f1832879e1c3001860cc0,[0x1e24848338168,0xa0799072312a,0x10d01c2263925],[]),
(0xa861101e03020e60600cc8f619b300,[0x41241680386c,0x223398a040ab,0x837ad80389a8],[]),
(0xc04eb80330031d83870d8b801001f8,[0x430b906501e9,0x430bd68700e6,0x221b8e053d26,0x430b9693014f,0xe67a06220025],[]),
(0xc0865c8484260021a662c0c59e001e,[0x22494ea03506,0x16620c0d741ec,0x64331b072ca0,0x4141ca073549],[]),
(0xc01e56048c230c8679803336183300,[0x644092e0bce0,0xee2202203069,0x644244e53ce0,0x2270d8779504],[]),
(0x6e01181a0700bc519a6d0a01964000,[0x64124ca2ac20,0xc5140040bc68],[]),
(0xc530430441e3828c50f60800039df8,[0xf6a9651b882,0x430bd8a68109,0x8572166524ef,0x12d03e0258465],[]),
(0x609921e220d283880808fec2098c00,[0x8312d8801825,0x222350c03c65,0x412ada448070],[]),
(0x60b9216220d20f88080ac4fa104c00,[0x83115870342b,0x222316804067],[]),
(0x6057209a301303880504ba73124120,[0xc208c8d031c8,0x41698a41b80c,0x411b1cd31008],[]),
(0x83e1c0184f183286167f0031878000,[0x4c684a68010e,0x412990d18184,0xa641c4d4818f,0x1820b8c8501b0,0x41829ac215c3],[]),
(0x6057209a3013038404857a32944220,[0x2d13983200a6,0x683b00279830,0x411b4e53018e,0x41718a3031a4],[]),
(0x218e87c7c000006398ef8f80001df8,[0x1ae41c2231065,0xa4698285b8ec,0x1cd41c04198a1,0x853360c42567,0x221b5e93ad48,0xa601107635d0,0x2238d4973da8,0x4100ce8535cf,0x853998b441ae,0x43685493bc08],[0x316a68c41014873412873ce0810c9,0x41ee69ccc59483128204a13081109,0x41ee698ac5a9241a04101d30c1148,0x1d664040a63523140a473d2e81149,0x3e0e6b16731481024625213081409,0x3e0e6b1662a9220808341d30c1441,0x2ce642981035252386283d2e81449,0x2147325ab70403140a463d2f41509,0x41ee6b16a4a0e520c410193101540,0x20ca2a6076ad820808373d2ec1541,0x190a29da982d841b84103d2ec1548,0x41e77358b52502080a4198e1c1f00]),
(0x218f07c7000c006398ef8f80001df8,[0x1cd3a0a618081,0x61709493bc08,0xa62360c40167,0x430b9ea38128,0xa66918b44007,0xc401507835cc,0x23008e8539af],[]),
(0x600f07c3c00f006398e38380001df8,[0xa6241c8580ec,0x16c800867b4aa,0x14903d038044c,0x4148ce87b80a,0x61509070392f],[0x41ee3b58b5250520c4101931483c0]),
(0x2618e41f0c0101864988343e003fc0,[0x10710464635d0,0x64139a802427,0x22220ee6c060,0x1020b5c46006b,0x414308359db0,0x414399019d64,0x2040a0c21d6e,0x64721490b5e2],[0x38f0331a84a96520c4103d2f8a180]),
(0x2780e03f060081e0540072731c01f8,[0x430a167301ae,0x620b990400c7,0x231216d71d86,0x23131005b4d0,0x20d62c4320025],[]),
(0x101e58623c2f020006633331e7b300,[0x64705496b162,0x14959c83831c8,0x4168064331cf,0x12a58064831c8,0x107824c55b1ea,0xa6785071320d,0x1078012a7b166,0xc579c41831a8,0x1205a883431c7,0x7820c54b1ea,0x371041531a9,0xa0798223b1a8,0xe88012a33165,0xe8815497b166,0x1688832b1c6,0x1688c51b1e4,0x1042ccf534e9,0x1604b9101bd44,0x1c02354b14061,0x1e02c04d438c7,0xd0bc8e32c45,0xe8800a6531e9,0x12a58064431c7,0x149580e81b204,0x12a58d072320e,0xa6780e80b202,0x22680642b1c6,0x8372441531ab,0x20742cc5535e9,0x2269483331cf,0xa678022431a7,0x4168cc5231ee,0x8370022531a9,0x2d7896e29066,0x12b539071be04,0x647012a13161,0x22680a6231e3,0x6e2354b0c122,0x1a1138c5241e3],[0x41ee6b16102928398a41893180455,0x29cb6c1e10308311d053252b00845,0x2daa741e101d05330831252b00854,0x39e7141010186b635242a912c0855,0x3d6e6c14c2040740c453252b00911,0x3d4d741674040c214c31252b00914,0x20ef141c61840d4ad842a912c0915,0x35cf54167414c31040c2252b00941,0x1d0f740442b52102d861a912c0945,0x9e8740ed490ab604061a912c0951,0x8ee441eb610ad4986102912c0954,0x35d05b1e8390662a9210093181154,0x3dab7320a4a0e4184062893182151,0x416d731e83a921010662893184145,0x31d06bcc10148a58c4849d2f45411,0x2dc66c1e3131452250101d2b45444,0x19ee5c1a1025031148c51d2b46441,0x30cd83dca594810212311d2f46504,0x21ae52de521cc3104104b11f87401,0x21ea72da311cc5241210311f87404,0x2dcf6b20a484062a0e41893188115,0x39667c1a10148c5250311d2b49414,0x360c33dca5a1231148101d2f49540,0x1a0e6bd85204031296849d2f4b005,0x3cce6c16c50c494148101d2b4b110,0x3d0a6adc101487341231311f8b404,0x350e7ad5048c47304052311f8b500,0x39486ade52041049cc31311f8d410,0x29c87ada31412101cc52311f8d440,0x39a683d85229684840311d2f4e050,0x39af3416c5148100c4941d2b4e101,0x29af42dc104123114873311f8e440,0x39ed42d504840520c473311f8e500,0x3dcd52d073148100c504b11f8f001,0x354f72d0730c50494810311f8f010,0x41ee6858b525073148310131cf400]),
(0x830f03c580061f0fbc1e0183039c00,[0xa452c4368030,0x62584857b940,0x435040f22165,0x4128c0e5248b],[0x356f731493148341c41040110201f])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_61 : OK 16 L17.flatten (d16_2_61.map (fun x => x.1)) := bat_ok (by decide) d16_2_61 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_62 : List (ℕ × List ℕ × List ℕ) := [
(0x10f0431be0380c020f054638e010f8,[0x854358679c09,0x12f6a0702ac04,0x1287a8a45b1b0,0x1a52392f38d06,0xad23cee48cc8,0x1097916a6b205,0x10953d848140b,0xad7106f32407,0x1e04408d5b92a,0xf4c0ad1b90b,0x1a02b92f24067,0x1a523cee48c08,0x100531e931564,0x802992c3a90d,0x5235867a0ee,0xc92154c68507,0x1078d4b6892e,0x20b5012f08d02,0xa0234ee40ccf,0x1c968c87804af,0xd7160f32067,0xb078d0b7052d,0x1c7300ad08c82,0xa4320b30924,0x6231c7508a8,0x1207a14b23205,0xa0690e64b1c8,0x1af4960343804,0x1e0825cd5906a,0xe68cc7788b0,0x1c7301a510c81,0x16a801090b1e2,0x16a80128131e1,0x1044954c7980d,0x8b424c57b1aa,0xe82912f629a6,0xc770085131a1,0xc7700a4131a1,0x1ab7a5c3440a4,0x20b501e908d02,0xef6a5c540c90],[0x116f3386d81d4928901030ea40554,0x41ee6b14941cc520c4102d3180914,0x20f04bc4372da1280c45311a80915,0x50e1b609231e012d4531d1880945,0x386283d2c29d0432d41034eb40954,0x39e7140c35b1a92154102112c0998,0x3861435e012e092314531d1880c15,0x3c824b56819d8e2c1410187b00c54,0xa0e1bd0432d2c29d41034eb40d14,0x92f2358e2c16819d410187b00d44,0x34e91206482d4f299c1030ea40d50,0xd892a8ce5bda720a0102112c5114,0x194f5b982440a9190e10352786208,0x31b073cc541c830244a5852746209,0x3d66538a919182440e103527890a0,0x41cc6bc83024c541c4a58527490a1]),
(0x2630e03f1802018c50060e03039df8,[0x620b12b401b0,0x620c148581cc,0x1a80314330447,0x2312a086b1c9,0x2240d4e62410],[]),
(0xa330403e01d9830c30180070effc00,[0xaa22c627802e,0x12f439a538086],[0x3a0d7a98b41cc520c41024c686618]),
(0x2618859f0c01004789eb3738003300,[0x41220ee6c060,0x83139a802427,0x1a71008332825,0x1020b606180a4,0x22419d029c0d,0x221a0ee6c085],[]),
(0x21b0983fc000806394ed8b801001f8,[0x430a127301ae,0x1a64002222865,0x62805c652009,0x20d524625802c],[]),
(0x21e0983fc000201b85ef0a80e78200,[0x620992d700a4,0x430a9c468209,0x43096003392d,0xa47184378028,0x430b60930145,0x620c0c4501c9],[]),
(0x43c130380601fc3fbf1f8070e00000,[0x4309e0570086,0x623040e2ace4,0x62204103aca6,0xa73112f10101],[]),
(0x10c64363e03070000c6536cb80401e,[0xa63b98408062,0x1096bd500ac02,0x1e86a4100ad42,0x416bcee49408,0xa84bd828002b,0x226992873007,0x18e29c2221803,0xa661c2223803],[0x18eb7ba04495ac404021a89e40d11]),
(0x10c6701a633070003c15003266701e,[0x20c20c0a2ad09,0x1ec42407194c4,0x4171d656b006,0xea0980c6a04e,0x14f040cd221c3,0x10523d8981c60,0x203398252ced],[]),
(0xc278161f0007c107a1f30001860cc0,[0xc54256c73ce0,0x127020c50b982,0x22401504b4ee,0xa6431c95bce0],[]),
(0x13064b838331c000307430c9803fc0,[0x19059d4428066,0x8f68e0a0ac02,0x2d7890e1a404,0xe00b1c919844,0x14762c642c006,0x18e49d0128046,0x1e41b56a10201,0x3390225bd90,0x1608834b4e8],[]),
(0x4c0f423c6021e3003014038f001df8,[0x16c71ca608083,0xa6239eb60147,0x411a0ec6812a,0x430a92d7010b,0x4160d2873407],[]),
(0x580f063cc003e1e078038380001df8,[0x430b5cc50169,0x61508e86b809,0x435040d42d27,0xc5010e85ba0c],[]),
(0x198ee03f0e030180600f8f80001df8,[0x620b1c8680eb,0x4160ce86b960,0x2268d2a6380b],[]),
(0x283610d89e0981c1f000478a819c20,[0x416b8a340169,0x2d138804a163,0x16d70c0c115e1,0x4d0b8a302568,0xe1b60f0a58b,0x41734081912b],[]),
(0x121e70627c37000006733001e7b300,[0xcf2a608080e2,0x18d100642a826,0xc513d8901c2d,0x12c0806432c45,0x14888333585,0x22494833358f,0xc92b1e238028,0x1ec3250712ca1],[]),
(0x7e6198f0fc0c661983c3c6180000,[0x414012a1b0e4,0x71206453c29,0x12042822830ef,0x5118836382b,0x1601312a34025,0x91296c3c028,0x4d184e82a486,0x83680a6409c7,0x60690c5409c7,0x1a2184a642c87,0xe00a12a1c044],[0x41ee6ad4941cc520c4103131c00cf,0x212a58c4d7148f61cc10404a40117,0x296848c4f61ccd714810404a40153,0x1e0c4bd65229c1020c313515c0447,0x350f72d83140c95040521d1dc0453,0x3dcd42d8950403140c521d1dc0507]),
(0x28c6131886c861f0608001b2ec5020,[0x163134ac03c27,0xb699814104e,0x1ae3a56803cc3,0x832b1428002f],[]),
(0x260e383b09f0818c180c0a031c01f8,[0x430a98b680c9,0x430a127601a6,0x620a8ed3250b,0x1a65002222065],[]),
(0x238f70387e38e0e0381c0000001df8,[0x14b030850c0c2,0xa60110f61d2b,0x2200dcb6a989,0x127021a378446,0x14c02cb0110c3],[0x2d4d61cd0291e1024624382640249,0x358b51cd0291e31250103822c024b,0x2d4d61cd0291e8080624b822c0259,0x356c50c4940407340a47b822c02c9,0x2daa6202018927340a47b822c0649]),
(0x209e48e390f840103192c436780000,[0x64119850242d,0x221b0c53ac80,0x22198ed2bc80],[]),
(0x260e313b09f0818c180c0a031c01f8,[0x430a98b680c9,0x430a50d500eb,0x43098ec5810a,0x430ada93014c,0xcd0290320445],[]),
(0x281e10f898c941c66200063a667000,[0x4b0b4ec180c4,0x1a41ad28081c2,0x7618a17a850,0x642a9c912001,0x9720a37a890,0x41514c723003,0x2b689ec19cc4,0x3690224956e,0x22598833a9ac,0x3290414b54e,0x16d40064789c6,0x646b84149568],[0x41ee2b48c5a92838c410193205540]),
(0xfe433a78381c0c3f1f8070e00000,[0x430b1cb30147,0x8531c6268028,0x623840c22cc5,0x61388a4638c0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_62 : OK 16 L17.flatten (d16_2_62.map (fun x => x.1)) := bat_ok (by decide) d16_2_62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_63 : List (ℕ × List ℕ × List ℕ) := [
(0x7e981f0300c0a1d064c8c6180000,[0x2311107281a6,0x65219ec12c01,0x61154e1a424],[]),
(0xcc00411a68380c0c28938032fd9020,[0x412c1661b080,0x1f04b40419507],[]),
(0xcc004162683830099a1231c1f7c000,[0x415b92f23403,0x41241662a460],[0x41ee434aa5b0e648c410110c49013]),
(0xcc00416254387001b41230c3f7c000,[0x222913059803,0x22238ab03c66,0x1115a923e03,0x835b98011941],[]),
(0xc300405b11260d084278028a85de20,[0x60540223b0ad,0xed541e302ca6],[]),
(0xc300405b19241d084278028a85ce20,[0x1a3541e732ca0,0x36412239426,0x8231c23242b],[0x1867201090ad4f708ad640ea08225,0x1c494296e791a61c181014b248264]),
(0xc300407b11260d084278028a85de00,[0x22810aa63860,0xa0829a713c61],[0x2510389ee594ca68d81010f98920c]),
(0xc302407318261908c2d8028a06da01,[0x8550dae10030,0x302346a59406,0x27781a62ad49],[0x20b053043599e93b9a1011144022d,0x1103138012b55079d89598e5c1229,0x35e21b92b510ac41e00098e5c220d,0x35460b1307806e41d64288f143209]),
(0xc30240731826150842d8128a075a09,[0x1aa041e7118a4,0x16601c907b581,0x430398852485,0x29020ae58dec,0xe02be0d4ad41,0x100231c358446,0x200610e612963,0xe795095082d,0x1a02296673e02,0xc07ad4d410e1,0x328829831ca,0x1206044359507,0x4129907186d,0x1e00aca743526,0x1636192121d10,0x80ac6c3112f,0xa0509ee825a3,0x1a313a0a490a8,0xc220daa441cc,0xc1a2040ac49,0x12a2b4627c1c7,0x803410c5096d,0xa694823c1cf,0x73342f8156a,0xe0794ca4c1a1,0x27148d1c149,0xe509e5225a3,0x2190aa73608,0x54b8ef1a822,0x160331e181d04,0xc702d4d0be0c,0x16079d016b126,0x179d062b169,0x100611235b846,0x10231a611d63,0x128004437b1cb,0xe2bc695202d],[0x142449daf8080c1990a5b8df40255,0x1d207214d190a6089707b0dd40d82,0x10e54056a6005030d2f6b8df4148a,0x1444305aa580ee4246f830dd42215,0xe8825cb129a1215e61b0d8c308a,0xe8825cb129a1215e61b0dc430a8,0x1075a5f031483105cd530dd44261,0x34aa0916e7a01049c43330d8c60a1,0x39643a90d7883060126194da460a8,0x8608194b4948809d8d7b8df46221,0x402831a8491c752de3314da47088,0x34aa0916e7a01049c43330dc470a0,0x212079c660b5422920b730dc48154,0x212079c660b5422920b730d8c8254,0x981780c33b8895aa08694da48854,0x288d114c38010f3a42e5b0dc48944,0x114e4ac668044f030ed414da48950,0xc260ded410a93860b538df48d02,0x288d114c38010f3a42e5b0d8c8d40,0x102518a0f71c0b4a0ca6b0dd4940a]),
(0xc300406b10a631084398261a066845,[0x2013980c68d6a,0x1aa31dcf09410,0x258280d1b8e4,0xf69562524ee],[0x2c032a1cf624826c14609c63c8225]),
(0xc108405b18260d08437802cb03cd00,[0x14413a051b420,0x22241c562540,0x1d02a9222002d],[]),
(0xc108405b18221d08437806cb01cd00,[0x2253a051a480,0x22510101b0ae,0x200215823a42d],[]),
(0xc300405b1a242d0840f8064b01cd20,[0xa3538ed081e2,0xc71c1ed02d4c,0x14b2c1ed218e0,0x1633b5867a200],[]),
(0x9a000660cf373118066c303618001e,[0x83024e832d85,0x20f68946700a1,0x22038cd43e07,0xc58284d1bc04,0x18042c4e23ce9,0x91acca63c88,0x22038cd641e8,0xc50284d241e9],[0xcac31dcf2216d484500290cc8055,0x28ae635f059cc100c49410cd880cc]),
(0x8c8045825339c001b180f338603300,[0x41338eb83ca0,0x6413e0d3a420,0x834c0e068988],[]),
(0xd840061886f28d0c231c00729c1020,[0x4151a04020ab,0x411c18752005,0xe6430224816e],[]),
(0xd81004388cf30d18249c00b6160300,[0x2251203020cb,0x2240d6402990,0xe45b0417010f,0x413ae0562808],[]),
(0xd840069883f28d06239d0231964000,[0x41414c039190,0x500954438c08,0x224320530ceb,0x2243207300ab,0x200205a551c62],[]),
(0xd908031886f18d0c2316087c0c5020,[0x225156880064,0x6452022780ad,0x2250e0041cab,0x1620b14838066],[]),
(0x9816918711040d18261c0082f59220,[0x4160c8b4a9e0,0x225106b73006,0x89709007b0c1,0x16c790e80b402],[]),
(0xcc1042224c390c40260b4c41180e1e,[0x4159dee6010a,0x2261cb05200b,0x18f0a56a29040,0x417a90b49dc0],[]),
(0xcc00430a45391041035806232c5023,[0xa680444629a0,0x1463b98111160,0xce0a9a43880b,0x1f06892500c88],[]),
(0xcc00431245391040033826132c50a5,[0xe40b1c680940,0x806b8a1329e2,0x640b1e082545,0x1500b00720cc5],[0x2c8e3a0ca0b0a01c1ed124e448829]),
(0xcc00431245391040833826130c50a5,[0x22334f070104,0x1d030828234e0,0x104684467c1c0,0xa090e62b1cf,0x88034c24c1cf],[]),
(0xcc02431245391040231826032cd0a6,[0x201208a9031a6,0x8b0a8467300f,0x1ac240222a4c0],[0x8a96846f640803214e3ad274082b]),
(0xcc4046824732c001a181fc31960c00,[0x222c168180e4,0x41015c821d63,0x200215a149c4c],[0x250478ceb2b59072841018d980417])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_63 : OK 16 L17.flatten (d16_2_63.map (fun x => x.1)) := bat_ok (by decide) d16_2_63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_64 : List (ℕ × List ℕ × List ℕ) := [
(0xcc02431245391040235826132c5026,[0x201118a43b580,0x24009462b1cd],[0x41ee2b04369907080895a91a8082b]),
(0x8c40426248f8b048286939c810401e,[0x418152d43ce0,0x1c428c0742a0b],[]),
(0xcc00426244f870500c7806c868401e,[0xc550041241e3,0x2003b1a222423,0xa61d6413861,0x643a0469c6f,0xa01ae085248c],[]),
(0xcc00426244f870100c7806cc68401e,[0x832a14b03990,0x8351cac3400e,0x836214b038b0],[]),
(0x8c06438243f8cc402988cb0801b300,[0x1236104183c07,0x221bd8942880,0xab119005382c,0x14c1192059c25],[]),
(0xc420426240f830580e6a07c860001e,[0xca39483101c1,0x107218102b46e,0x6471d06040aa],[]),
(0xcc00425a4d381c400d18843e020ee0,[0x41641633a004,0x20a01c6133045,0x2003b1a611481,0x226214b83864],[0x3dc661c904256510d410351148807,0x1eb138ac520e44c0c168ceb08815,0x184b7ba07521892140168ceb08825,0x1c83715414080d624cb7c125c8905]),
(0x1a06998770003d18078cc0c6798000,[0x8330a0e0bca0,0x1c2099e450065],[]),
(0xcc0040ba4a382c402a19007c85ce20,[0x20a1b02239006,0x415906c44140,0x18e0a8a059c43,0x2002a18269029,0x18110c8b29950],[]),
(0xcc00427a45380c400d18c43e001ec0,[0x9008c0713588,0x17060c224a005,0x22390700218e],[]),
(0xc41040b2583818442b19006c02f849,[0x2258c107218a,0x20e1a0202b562,0x401a8a459dcc],[0x2427689e470ccc0414542d1448185,0x29ab292073212e78c41030e5c8485,0x298b00ce1491c8118b07b51309085,0x200c5a9e9810253b443338dc49481]),
(0xcc0240b2543818440d1900ec035609,[0x2042da91bcae,0x10a1b8040bc4b,0x1882ae001a441,0x4518627c1c7,0x10398ac2092d,0x221ac0c428ae,0x29015ed61d0b,0x9406055b1af,0x669dc4829e9,0x4050cc45c1cc],[0x1872290e7ad261b601114d9c1095,0x38233950f6c1890104a598e443085,0x1e551d6c120898182d1b8eb04581,0x9034ac276380f32a0569111c7081]),
(0xcc0240b2543814440d1900ec235a09,[0x803354e389f0,0xa01416c6a468,0x1a049d10790a6,0x1401b98111964,0x679dca69029,0x1c0209e81adaa,0x149d6c328af,0xc1954111d70,0x605882c4154e,0x1403048e60de7,0x7498b07b581,0x240da42c1cb,0x2003b58520926,0x8013a0d1990a,0xa08244862da7,0x1a0220cf125d0,0x56246b82027,0xc3860530d2a,0xe53c6b32024,0x2001148d61d03,0xb08d255218e,0x2033d8972cea,0x1647044379548,0x1c023c4852da6,0x10200db0590ae,0x8689ee2ac90,0x127018b07b1a1,0x4800da45c1c5,0x1e601dca69029,0xcf01dc44a9a1,0xa058d2c14028,0x10a12c8d1bdc5,0xe9018ac7c02d,0x18f7254169d66,0x6b0082c728a8,0x6b0082a431c5,0x17040d21730a2],[0x25650b8f063da64006a111134005d,0x1943130e8240095b82d7951300a2a,0x148b62a0331d2f70101134dbc0a2c,0x41e83992c28d64005cd1291440a4a,0x18ef5b948811a1131201951300a4c,0x3965125e061da6441430911341252,0x4188101e959ccd2b9430911343822,0x41ee6b16a4a0e6290620813284580,0x1c8a40061709ac4996f81525c4581,0x448501c71916f819ac49525c4590,0x5c98184720d8d501eb41525c5580,0x187051dc0111eb405ac49525c6580,0x288b114e03412f70c28634dbc822a,0x314379a0e21c095a1a1115130822c,0x38ef1988c829a112009595130824a,0x522440a61bdae3b164029144824c,0x22021b0863a82d7b809595130882a,0x3067418b04bdcd10564029144882c,0xcce100e5241e95a828634dbc884a,0x208b7ba0651d201b1a1115130884c,0x4a03b12678c8b441cd1291448a22,0x32025a14e3902d799201951308a24,0x388b120ec541201982d7951308a42,0xce60e0a21de959501134dbc8a44,0x1880c0ee5bccd2a46a111134a025]),
(0xd80006608f333019e00c33c618001e,[0x224256e03cf0,0x4143a09034eb,0x12b71de24002c,0x3810c542d47],[]),
(0x4267f0002304ccd829f8c008783300,[0x223b1245006e,0x1c20a926600a7,0x643b1e28002d,0x6461c1013da1,0x227a5451b8c4],[]),
(0xcc0240b2543814400d1900ed035a09,[0x18e1a80111964,0x2062ce953ca3,0x4040db0710ab,0xd33e09720e4,0x803354e809e7,0x813298078cee],[0x10ad48d617814613a07430e840855,0x28ed0a1842a4d0780435b8f700951,0x380f2c0833b0286a849598db40a25,0x1854c10113ced2386a598e940a45,0x39643a9e20b110281261b4da40e41]),
(0x60c73062601070363c15003260401e,[0xc76bdc148048,0xe328221ada4,0x83018a74392a],[0x3e0e6b0e652d0908c45200c8412a0]),
(0x430fb0c218061c0f8ce6778f000000,[0x620b8e540089,0x623840f224c5,0x620bdc838126,0xe43144368030],[]),
(0x60d9288200de03300181c63a60401e,[0x2233d6a040ed,0x223adea040c5,0xf6b0c412061],[]),
(0x42d9f00024c170c62c78310c00401e,[0xc501c8363d41,0xf2a0e11a444,0x126780e40b862,0x223bd804c0a6,0x1072bc2222603],[]),
(0x421ff00034007cc62c7e0100667000,[0x412152f01c6a,0xae511821802b,0x22239e90186a,0xc77a6000b502],[0x21c56992c21dea58c410411d00853,0x35243b16a820ae78c41018a644053]),
(0x42c7f00027014cf021f8c100667000,[0x222152f01c6c,0x837a6080b402,0x410254e21cc3,0x223812f290ca,0x1c00998a3ac49],[0x3e0e1a5683b586504052086284053]),
(0xd800039893f0cc46680b00f8603300,[0xe20c06430145,0x41332075a8a0,0xc50b2077244b,0x147005a460e02,0x20b080c522043,0xe1809a32a886,0x640290d141e1,0x2780926530a3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_64 : OK 16 L17.flatten (d16_2_64.map (fun x => x.1)) := bat_ok (by decide) d16_2_64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_65 : List (ℕ × List ℕ × List ℕ) := [
(0x42a1f00023058cf021f9c0006670c0,[0x222412f0186c,0x410254e198e4,0x642a18d4c00f,0x1e0140e61a024,0x9414c7239e3],[]),
(0x42a9f02020c5e0f023783003019c20,[0x1c52292760cc0,0xa84bc6238406,0x2050104133d8a,0x1c72986a4ac04,0x36b1ca11561,0xe214e960cca],[]),
(0xc11870021c383040286f09c0663cc0,[0x1a913e070182e,0x4a0046483989],[]),
(0x8618849f070c0091c862040d88401e,[0x833bda652c0c,0x1012892a6b810,0xeb6120d79803,0x18922d450206f,0xc50352410d70],[]),
(0xc160704241b8c04028286a88271b41,[0x870a9a033a0c,0x2b20146831c3,0xc8256251467,0x18e5180509d64],[0x148b7b9a15086783126020ed8082d,0x24eb628c57106883c41034db80a29,0x120372d4f00449415ac31c7e4880d,0x14e30916603e024b58a720a888a09]),
(0xc130702248f0e040280a39481190f8,[0x225c10363406,0x228186b4a180,0x413250f63410,0xe395a37a144],[0x3203098af100875212d72cdfc0c15]),
(0xc260620083f0cd402197083981b300,[0x83141ea0342c,0x222a18b7c0c0,0xc56384b3a009,0x18859a022802e],[]),
(0xc218630284f170802076c90c60401e,[0x833b1cb2a0c0,0x167218ac0406e,0xa8050513d8d,0x833b1c05a0c5],[]),
(0x826690670c050141a1f7080981b300,[0x222a12f6b8c0,0x1e62a56710181,0x64139aa04029,0xaf4984160107,0x6400a0a4b9a1],[]),
(0x86e084651c0c01e641e0003661b300,[0xc50bdac52c40,0x640c14e6a040,0x41239b053060,0x64139b052020,0x1ed299415b047],[]),
(0xc138310240f830582a093ac811801e,[0x1e64148e68061,0x8371568380cf,0x8e1a0e5301eb],[]),
(0x8658841d0b0c41d1ca60040b90401e,[0x415150e3c120,0x1ca124e543c20,0xaf51d236008e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_65 : OK 16 L17.flatten (d16_2_65.map (fun x => x.1)) := bat_ok (by decide) d16_2_65 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_2_66 : List (ℕ × List ℕ × List ℕ) := [
(0xc1c0700a4639804122898c108554ad,[0x34954c69e0f,0x1401b1c781829,0x2419af5a5c4,0xe1214b684cf,0xd13e0970c88,0x106a423128a4,0x42a50f619b0,0xc2c0e14ac64,0x180d6a6b985,0xb0a90e808ec,0x7604cb1a145,0xc03ade8611ca,0xe51c461bd61,0x1e04b4c21b885,0xa02359078528,0x10023d6669c45,0x1201c1ed508ac,0xb41827131c4,0xc0788ee4a904,0x605053073587,0x40719af5250b,0x2691c882de9,0x14072c61340e2,0x4408ad341eb,0x1a0814441a121,0x979065131a6,0x560c893be01,0x2059e0c71548,0x100b1a55106b,0x85b8820b4c7,0x73398a78d68,0xc3a8a33242b,0x1e0321243944e,0x60605303b4aa,0x568c890b1f0,0x14859c4e08ccc,0xc0408ee5a9e4,0x1e06a124718a2,0x806a50f818a2,0xd23e0540d22,0x138d6a2c1cc,0x18d80c8551d21,0x109690ef598a2,0x92359010caf,0x101b1a551029,0x1cc59d2a28cc1,0xc540e149563,0x7504cb72183,0x1487182b110ef,0x457902d4c10c,0x1400b1c719970,0x16051c46621c1,0x1a6788684c1c4,0x10073d66690e2,0xe3214778562,0x4523e064392d],[0x41ee6b16a4a0e62906208132400d1,0x2428691ea72c603b205118ebc00d5,0x25107b8e660d4d1040559122000d9,0x358b83dc82a8c748c811013240322,0x3dc74a203119aa6002b2912200326,0x348f4850b3a80374182298ebc032a,0x3964394ca089e86341048ced80499,0x140d83d212390c508e61ad12804d1,0x3200399e50894820dcb4b4e4c04d8,0x1a00115e952c233a1c4634dd4052a,0x144b3a46f34004729880b4dd4062a,0x5e4036075a9222a183718ebc0722,0x2dca089e4394c96b20040ced80878,0x20ee83cc55912c10c01534e4c0899,0x1d055912e83cca18820634e4c08b8,0x3207025e132865709a442d12808d1,0x20e0598aa8312e1348178ced808d8,0x52070d0b6284f218e5834e4c08f0,0x3989521af3c085584c31013240928,0x208e52da11a58778810298ebc092a,0x35e40ba004144a48d8732d1280938,0x41cc30de8524223ada02912200968,0xc1288f0530647a50e5b4e4c0970,0x389011c614258533d6d5013240b20,0x1ccf64064115487340b0a4fb40b22,0x3445320e3711ea601300ad1280b24,0xcce290f0430027ad4d0a4fb40b28,0x1c4c20da85192e2c1e00ad1280b60,0x3e0a4a0ee6b161214433013240c28,0x52a72c68691e261cb0018ebc0c2a,0x212660d507b8eb088a06912200c38,0x418508940399e91916e434e4c0c58,0xa12390d83d23128c762d1280c68,0x242b6284070d10310a77b4e4c0c89,0x3e0142580235c73094b28ced80c98,0x418132867025e81388d2ad1280ca8,0x1d450896d83cc8011c3624fb40d28,0x24f073c83289686182a034dd40e22,0x340a29c500bc8362dc8498ebc0e28,0x218928e025b887005ed518ebc0f20,0x40c952c20115ec41c8e1b4dd41055,0x31cf3c089521a20ac662813241091,0x11011a58e52da513e00398ebc1095,0x3da0414440ba061a4ec52d1281099,0x3da75a80128a0e4186c224fb410d1,0x181053061288eb4bdc8234e4c1489,0x3a085242c30de559c0d1112201491,0x8af3400b3a4615390c234dd42055,0x4c82820b628824b9e71b4dd420c5,0x1b00bc8a29c495b10e198ebc20d1,0x3dcd2916248607500cc40ced82306,0x41e9281ae5058821c4332d1282322,0x1ccf640022150a0b8695b4e4c2324,0x2de542a0c33469708e40813243005,0x39e3119a74a205031615112203007,0x11ab3a80f485058384c198ebc3015,0x3c275a9240360e4146c118ebc3045,0x11c14259011c6a799ab2813243081,0x9a3711e5320e10320952d1283083,0x1a8105ea72c653b206224fb43085,0x18704300e290e15bdaa124fb43091,0x31025b88928e0a081af398ebc30c1,0x18e22150f6400b70523534e4c3203,0x3e0e50589281a63906242d1283205,0x39e24860d291680298638ced83206,0x25037b8e452c30280c2634e4c3302,0x212452c237b8ec01446834e4c3304,0x8e85192c20da18140f72d1283481,0x290d731305bca4398221813244054,0x296d411c9784ec18045818ebc4055,0x186f839893a041535650112204074,0x242e190c281d0b2b1aa78132440d0,0x3203399e57110a101a15a4fb440d1,0x1487199cc7c040429616a4fb440d4,0x1907688a460d4f7240182d12840d8,0x106d389862a1c953e0102d12840f0,0x5d06bc8548142430663ad1284154,0x44f5b945691263c18800ced84164,0x14470182c7c0835212b734e4c4170,0x41e641dc4115895806a0b4e4c4306,0x12f640ea704a33344822d1284322,0x2cc541c0c129c9811af08ced84324,0x2c893a0af1b9468044c034e4c4344,0x38680a40a22de261cd02b4e4c4360,0x5403a4cc7c1c2195046ad1284854,0x2d4e00d814248613e053b4e4c4858,0x149073d6831c434b141034e4c4864,0x39eb292074a062329800b4e4c4868,0x298b01a0829c4d4b9e120ced84870,0x3170005a54a867139e641122048d0,0x6c5a9c9104c4441e72b4e4c4924,0x1d260a8101b04e7a0ad22d1284928,0xd0531674a1a22bdc408ced84960,0x40292a80b1b1c26a0ef3112204b20,0x41e5189c75a4cc20101534dd45015,0x28e183ca02356c1246e418ebc5054,0x3e0d1018551c2e19109598ebc5091,0x86921d8e83ca142d40334dd45094,0x38488300548d6f391aa098ebc50d0,0x25077c14c2382b688a61813246044,0x39630a5446204f694e0818ebc6045,0x44b3a8af035068388c1a4fb46054,0x11c80142f134698194c3ad1286064,0x39e449e0260d0b284c0534dd460c1,0x14e26814f640640b969418ebc60c4,0x14704312e008e45bc2a698ebc60d0,0x44a830a61812f3ac88734e4c6124,0x306a424ce0c1677944d0112206144,0x314248563302087148f3b4e4c6206,0x19438302911d0f011c56ad1286244,0x212c7c02d300ee2284558ced86304,0x40e80a444639e61a8ab6813247004,0x3e022158651dae185005a4fb47005,0x150e190c27b40c3854982d1287006,0x246b138ac22020828ef698ebc7014,0x3888830a600d6f3844a6a4fb47044,0x3203395e07090a6a424598ebc7081,0x47195cc7c1a942964098ebc7084,0x1c8f4382c10d20540cb2b4dd47090,0x30687b84709150480ab334dd470c0,0x306a4188249e05685cf02d1287104,0x25435b0a17410d018477912207204,0x3e075a4c5189ca01028634dd4812a,0x1e04639e80a44d50d653013248302,0x20a27b40e190d009d2a62d1288306,0xd2c2202b138ad541e7018ebc830a,0x2d407b4e2405d028cc4624fb48322,0x21505bcad7312331c41201324840a,0xcc93a04f839806a8ab091220840b,0x2d49784ed411d000ca2618ebc842a,0x10a831c5073d606242a1b4e4c8483,0x243073c440350b2b14730ced88489,0x282c7c1c03a4cd28c8812d128848a,0x3dc74a06b292015180c134e4c8491,0x29614248e00d87788b0334e4c8498,0x1d402356183ca8489c3618ebc850a,0x212c238277c143134c55813248602,0x388f13468014273418a4ad1288603,0x8aa31c906bc2362dc8024fb4860a,0x2dc4620430a5502b407798ebc8622,0x218030e045b8272b5e2524fb48702,0xc4e83ca921d865a00a0b4dd4890a,0x41e551c2d1018b20d28718ebc8928,0x80c7c1a7195c15208b498ebc8b02,0x10ec10d2f4382582966034dd48b08,0x418070903395eb4b481518ebc8b20,0x52281d0e190cf6154d5813248c08,0xc862a1cd389807a8304ad1288c09,0x10ac7c047199cd5202b024fb48c0a,0x20c460d47688b04b8207ad1288c18,0x418571103399eb0082d524fb48c28,0x2d854a870005a8708cf3912208c88,0x9c548d688300121d4d798ebc8d08,0x1caf64062681487052b218ebc8e02,0xcae008f04312d7ad41218ebc8e08,0x3dc260d0449e0a094065b4dd48e20,0x21c1391e35300911a055b4dd48f00,0xc09104cc5a9c5820ef234e4c9083,0x24f01b0460a80443da572d1289091,0x8261812a830ae59d047b4e4c9203,0xd8249e0a418800b5ee2ad1289302,0x8256912f5b94081d0c30ced89403,0x8ac7c0870182e429691b4e4c9409,0x3825481506bc87620c312d128940a,0x340f640c80a48a3b96510ced89481,0xd8e0c16a424c02bda23912209602,0x298330202485672b9e4434e4ca206,0x2921741035b0af300e2691220a302,0x28c911d038302d200ae7ad128a602,0x196c129c541c01241ed48ced8b003,0x240a704af640e4699021ad128b005,0x3e041158641dc102d434b4e4cb006,0x60b1b1c92a806435e7111220b081,0x3206681e93a1440adc228ced8b202,0xdca22de80a4053b206134e4cb401,0x116f1b9493a0a00c182334e4cb402])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_2_66 : OK 16 L17.flatten (d16_2_66.map (fun x => x.1)) := bat_ok (by decide) d16_2_66 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c16_2 : OK 16 L17.flatten (d16_2_0.map (fun x => x.1) ++ (d16_2_1.map (fun x => x.1) ++ (d16_2_2.map (fun x => x.1) ++ (d16_2_3.map (fun x => x.1) ++ (d16_2_4.map (fun x => x.1) ++ (d16_2_5.map (fun x => x.1) ++ (d16_2_6.map (fun x => x.1) ++ (d16_2_7.map (fun x => x.1) ++ (d16_2_8.map (fun x => x.1) ++ (d16_2_9.map (fun x => x.1) ++ (d16_2_10.map (fun x => x.1) ++ (d16_2_11.map (fun x => x.1) ++ (d16_2_12.map (fun x => x.1) ++ (d16_2_13.map (fun x => x.1) ++ (d16_2_14.map (fun x => x.1) ++ (d16_2_15.map (fun x => x.1) ++ (d16_2_16.map (fun x => x.1) ++ (d16_2_17.map (fun x => x.1) ++ (d16_2_18.map (fun x => x.1) ++ (d16_2_19.map (fun x => x.1) ++ (d16_2_20.map (fun x => x.1) ++ (d16_2_21.map (fun x => x.1) ++ (d16_2_22.map (fun x => x.1) ++ (d16_2_23.map (fun x => x.1) ++ (d16_2_24.map (fun x => x.1) ++ (d16_2_25.map (fun x => x.1) ++ (d16_2_26.map (fun x => x.1) ++ (d16_2_27.map (fun x => x.1) ++ (d16_2_28.map (fun x => x.1) ++ (d16_2_29.map (fun x => x.1) ++ (d16_2_30.map (fun x => x.1) ++ (d16_2_31.map (fun x => x.1) ++ (d16_2_32.map (fun x => x.1) ++ (d16_2_33.map (fun x => x.1) ++ (d16_2_34.map (fun x => x.1) ++ (d16_2_35.map (fun x => x.1) ++ (d16_2_36.map (fun x => x.1) ++ (d16_2_37.map (fun x => x.1) ++ (d16_2_38.map (fun x => x.1) ++ (d16_2_39.map (fun x => x.1) ++ (d16_2_40.map (fun x => x.1) ++ (d16_2_41.map (fun x => x.1) ++ (d16_2_42.map (fun x => x.1) ++ (d16_2_43.map (fun x => x.1) ++ (d16_2_44.map (fun x => x.1) ++ (d16_2_45.map (fun x => x.1) ++ (d16_2_46.map (fun x => x.1) ++ (d16_2_47.map (fun x => x.1) ++ (d16_2_48.map (fun x => x.1) ++ (d16_2_49.map (fun x => x.1) ++ (d16_2_50.map (fun x => x.1) ++ (d16_2_51.map (fun x => x.1) ++ (d16_2_52.map (fun x => x.1) ++ (d16_2_53.map (fun x => x.1) ++ (d16_2_54.map (fun x => x.1) ++ (d16_2_55.map (fun x => x.1) ++ (d16_2_56.map (fun x => x.1) ++ (d16_2_57.map (fun x => x.1) ++ (d16_2_58.map (fun x => x.1) ++ (d16_2_59.map (fun x => x.1) ++ (d16_2_60.map (fun x => x.1) ++ (d16_2_61.map (fun x => x.1) ++ (d16_2_62.map (fun x => x.1) ++ (d16_2_63.map (fun x => x.1) ++ (d16_2_64.map (fun x => x.1) ++ (d16_2_65.map (fun x => x.1) ++ (d16_2_66.map (fun x => x.1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (ok_append b16_2_0 (ok_append b16_2_1 (ok_append b16_2_2 (ok_append b16_2_3 (ok_append b16_2_4 (ok_append b16_2_5 (ok_append b16_2_6 (ok_append b16_2_7 (ok_append b16_2_8 (ok_append b16_2_9 (ok_append b16_2_10 (ok_append b16_2_11 (ok_append b16_2_12 (ok_append b16_2_13 (ok_append b16_2_14 (ok_append b16_2_15 (ok_append b16_2_16 (ok_append b16_2_17 (ok_append b16_2_18 (ok_append b16_2_19 (ok_append b16_2_20 (ok_append b16_2_21 (ok_append b16_2_22 (ok_append b16_2_23 (ok_append b16_2_24 (ok_append b16_2_25 (ok_append b16_2_26 (ok_append b16_2_27 (ok_append b16_2_28 (ok_append b16_2_29 (ok_append b16_2_30 (ok_append b16_2_31 (ok_append b16_2_32 (ok_append b16_2_33 (ok_append b16_2_34 (ok_append b16_2_35 (ok_append b16_2_36 (ok_append b16_2_37 (ok_append b16_2_38 (ok_append b16_2_39 (ok_append b16_2_40 (ok_append b16_2_41 (ok_append b16_2_42 (ok_append b16_2_43 (ok_append b16_2_44 (ok_append b16_2_45 (ok_append b16_2_46 (ok_append b16_2_47 (ok_append b16_2_48 (ok_append b16_2_49 (ok_append b16_2_50 (ok_append b16_2_51 (ok_append b16_2_52 (ok_append b16_2_53 (ok_append b16_2_54 (ok_append b16_2_55 (ok_append b16_2_56 (ok_append b16_2_57 (ok_append b16_2_58 (ok_append b16_2_59 (ok_append b16_2_60 (ok_append b16_2_61 (ok_append b16_2_62 (ok_append b16_2_63 (ok_append b16_2_64 (ok_append b16_2_65 b16_2_66))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H3 :=
  c16_2

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3.leaf
