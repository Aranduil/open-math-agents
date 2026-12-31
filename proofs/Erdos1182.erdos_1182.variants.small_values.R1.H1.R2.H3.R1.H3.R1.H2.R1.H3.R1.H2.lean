import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H2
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
private def d16_1_0 : List (ℕ × List ℕ × List ℕ) := [
(0x5499a38020c83c59b19b0438003300,[0xc512d1003427,0x8a19de17004c,0xe8100a623423,0xd04140d0ad22,0x830bcea03102],[0x41ee6b16a1a507314810082400643]),
(0xa407046258158301918e08f207f0c0,[0x1c3690222810a,0x8d08c085304e,0x64708aa401a1,0x4e505a35a080,0x64138086c02a,0x8e5342202065,0x8e10c080c1aa,0x8e08c085404d,0x1a25046e7a080],[0x41ee6b16a49cc520403120168031c,0x3e0d72d8329904128e10241583054]),
(0xa419058240d40f0616083bc8078cc0,[0xa66b86450107,0xc53b60c5200e,0xc57348350107,0xc53b9905200d,0xa690ee1accf,0xcd7290500c87,0xc5690ea181c8],[0x3e0d72d8329847504044a0158021d]),
(0x270f803ae010620ff00601830ffc00,[0x14208d2d28104,0x432b9410348b,0x2250d28201a5,0x109335ec128e1,0x430a9c54008d,0x620a96548088,0x6f504a242c89],[0x320e7a56a69c83314410202e00487,0x394f831ab20cc541c41024ce43007,0x41ee6b16a398a4188204a0cf44219]),
(0xa4c1041a461463301071883c0c50e6,[0x1ca11d0d30c20,0x22434805198e,0x648316903ca8,0x224388051a0d,0x1cd11d0a30c20,0x1aa11d0e30c20,0x1ae3a8221a0c0,0x665bdc04b547,0x80831650bd22,0x416990071147,0x1ee1ada9398aa],[0x144a741ed4a0e66106102c5a01294,0x41ee5144d4a0e66106102c5a02294,0x41e928c465b9ac220e10282a82684,0x10663944a62dae4c1e10205a43094,0x41ee6b16a41cc520c4102415c3144,0xc454c1e65b9ac220e10282a85284]),
(0xa407046258158301838e08f207f0c0,[0x8e688aa40061,0x1a408c085304e,0x222290e1ada0,0x64538050c1a2,0x2d5088e7a060,0x8d70c0513148,0x1ae188aa08088,0xa8831c303487,0x224116e6a803,0x832b9905200d,0x22538835a1a0,0x83708aa401a1,0x8d708aa40061],[0x3e0a7212329964134e103015830c4]),
(0xa4c1041a461463301071884c0c50e6,[0x22699003914e,0x1aa3b8411a0c0,0x223b9206c0ca,0xea7186b6bc01,0xc009c896bc4a,0x52316f40d30,0x80c14e20c4c,0xea3356008dee,0x1cc436021a425],[0x358e5250b79cc520c410406b00163,0x358e5250b79ca620a0100c6c4022b,0x250a3107062da22bce1038230028b,0x41ee2096362928398a10348840943,0x41e930965539ac220e100c2cc1843,0x964741e362928398a10348848143,0x9664c1e5539ac220e100c2cca043]),
(0xa431070241941b0c1c105e030315a9,[0xed3150e00544,0x221c1eb60128,0xee320ad80540,0xca69100389c5,0x1076b98154006,0x8a29960389cd,0xed320ae60540,0x2a6b9e542c07,0x407ad8954064,0x144299e0709a7,0x1c72b5460a080,0x141015077b9ab,0x41831691bc08,0x42a92f38966,0x1ee4ada50a883],[0x1cc85c1e96154e20c410347a41151,0x41e3680ac338895a9023842f81851,0x41eb41cc96154e20c410347a42151,0x41ee6b16a41c41314830241643111,0xad1c1ec338895a9023842f8a051]),
(0xa4c1041a461463301071483c0c50e6,[0x417190a391a0,0x1ae11d0008d46,0x8d1298033d01,0x642c1e960168,0x1c412a000ad06,0x4a305cd220e0,0x1e048cc72b56c,0x100831c12b443],[0x358e5250b79ca6208610406c4012b,0x39aa5a50c83cc7290231000c0022b,0x41e9608ad3394b41c8100c2fc082b,0x8ac4c1ed3394b41c8100c2fc802b]),
(0x5499a38020c23e59a19b0438003300,[0x16629d026802e,0x8a38c0273c2c,0x7728cb209ac,0x4101de332885,0x10a08d672304f,0x323c414a90c],[0x41e2524e520dc86998102c2200057,0x41e85a9ac0a5c7314831002400643]),
(0xa4070702461463019c114e00ec50f8,[0x413a86d03dc6,0x1ae3890a180c1,0x4168d4e02cef,0x225bdca4b403,0x1c7698614004a,0x226a86e02ce6,0xed7050613143,0xee6986154048,0x6a1356f3802e,0x1c26840332cea,0xcd51c080b1c2,0x16903e0508c82,0xe66b80814141,0xe653408131c1],[0x3e0c7296d214c938c410201b83054]),
(0xa419058240d40f060e140b09818cde,[0x6429d4d03dc6,0xad7110618147,0x1a321d46038af,0xa63b86d82880,0x8d71d4303ca6,0xce69464500e8,0xc570d0a205a7,0xce214075406d,0xc53b5c30288c,0x1a530d0a205c7,0xae68d0a204c7,0x1ae28d0a204c7],[0x212e53e03208c76840562c158021d]),
(0x3f813e060e001c0380e073871c1df8,[0x16c53509200e6,0x12851c0e60d6d,0x14d62cc538089,0x12871c435002b,0xa66900f5418b,0x1283b9ab18141,0x16a3b5c960104,0x617090783d20],[]),
(0xa4c1041a461463221071883c0c50e6,[0x22720cd83140,0x227190d03147,0x1ca0b56710cc8,0x414348c5180e,0x667adaa4b807,0x1c2684083c146,0x6679cab6b92a,0x4d305ca020ec,0x1476b9e312c01,0x1601be0551127],[0x41e9608ad3394b41c610102fc022b,0x1cca4b58b794831040e4407a01161,0x360f0944872ce03106a624b081921,0x358951ccb794831040e4407982161,0x41ee5250d59cc520c4103015c3160]),
(0x270f903a78106303bc0181830ffc00,[0x6250509581ae,0x620a8ae4016d,0x620b92d28144,0x12d42987180c2,0x14208d09581ae,0x1095344133067,0x6e088856816a,0x128335ec080ea,0x231288e4b568,0x6a0b56e40049,0x1286a98713cc1],[0x310d3ba0f1896629020524cc43221]),
(0xa219118220da0f860e04083e060cde,[0x1c6290ed50123,0x1267146468147,0x8e1996a68125,0x123691c57a8c0,0xc57354348087,0x1c9698653a880,0xc9710ed500a3,0x1c9290ed500c3,0x644996e68145,0x642a40d73cca,0x1c92156a3046d],[0x41ee525076948100c4662c1680331]),
(0xa0470862b01702918392f105fe00c0,[0xc20916e68123,0x837352230025,0x460b52e00c8f,0x83338222812d,0x866b82202465,0x4131169681c3,0x1c3490c103450,0x1c6488615b480,0xc4708a3481a1,0x8e188ad480c1,0x1c6208ad08069,0xce0916968043,0x417180b23d23,0x4e09169180cd,0xc2711691802d,0x6433805141a9,0x86708ad08069,0x1603bd214184a,0x411980d4bc8e,0x1c608d696a044,0xce184ad12889],[0x3e0d3948652d2e40c4103016801ac,0x41ee5250b398ad204031301683203]),
(0xa43107024194170c1c106e030315a9,[0x1c73150a205a0,0x411b16f40130,0x10669c4c5400e,0xcd51100289c7,0x1a4299e03894e,0x1c72a9a60a080,0x221c1eb60128,0x815940e49d4f,0x2641e932c68,0xf488a463563],[0x41eb41cc96154e20c410347a02151,0x41ee50c0d4a0e6291820ac5b42285,0x41e9620ed5b883314410282f02681,0xa81c1e7339646b142484284a051]),
(0xa43107024190170c1c106c130315a9,[0x1e66a5451008c,0x20d3212270187,0xee2a9a602081,0x1a13a98073d05,0xaa239eb38406,0x1c73150a205a0,0xc13a0aa601d0,0x14414e1acec],[0x1cc85c1e9615ca190406847a0122a,0x10664c1e7629c8088a06ac88c12a2,0x41e36012d438875a8462843181870,0x41ee6b16a4a0e629062080cf81930,0x1cc85c1e9615ca190406847a4302a,0x1d0e4be0d215861046a02c1a430a2])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_0 : OK 16 L17.flatten (d16_1_0.map (fun x => x.1)) := bat_ok (by decide) d16_1_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_1 : List (ℕ × List ℕ × List ℕ) := [
(0xa407046258154301919508c267fc00,[0x1c41890a081a5,0x640b8056c04a,0x41228ae02c6d,0x837090a081a5,0x1c41b4a24002a,0x417adaa2b809,0x1a470c080b142,0x64734a14304a,0x83538080c1a2],[0x144a741ed4a08c5840730c5a0005d,0xc0a741ed4a04c59cc52045b42055]),
(0xa419058240d5030616140b09818cde,[0x64328ee02cad,0xc51b8075408d,0xa63b99022003,0x1c6215aa3a060,0x833b9eb32805],[0xc0a741ed4a166390ac0885b41215,0x144a741ed4a161018ec1905a03205]),
(0xa4310702419417089c106e030315a9,[0x1043360c71c4a,0xee698082c144,0x242acee78149,0x1063b60c5080e,0x1a751804430ae,0xc77208d03150,0x1c669c0824145,0xcd7110703145,0x60488307a16c,0x14e31d6568488,0x1cf594440b52a,0x1c72a8cd0a080,0x1607844954065],[0x358e5250b79c833144104068c0178,0x41ee3956662883424410348980968,0x1cca4b58b7950e20c410407a41158,0x41e3400a73388b63549088284122a,0x41ee6b16a4a0e629062080cfc1948,0x41eb41cc9615ca20c410347902138,0x41eb41cc96154e20c410347982158,0x41e3680ac3392452d070882f8302a,0x41ee5250d59c41314830301643118]),
(0xa4070702461453039c118e00ec50f8,[0x413b46a33dc0,0x4a0b9eb3806d,0x620acea781c9,0x14e31d6268c28,0x225bdca03469,0x1ca09d6368046,0xee518624002d,0x4151d63325cd,0x1477090d180c1,0x41539e36a566,0x1063b60c7100a,0x1c7505061c1a2,0x430acee78149,0xce51c080c1a2],[0x5c86148d83ceb519231000d05203]),
(0xa419070240d04f0e1c103d0181cc1e,[0x1477110d280c3,0x1c351d64300ad,0x835bdca034a9,0x1255be0218024,0xce69c081c144,0xcd19d207308a,0x1c7518a36c088,0x6a71d6568486,0x1c0514c72406b,0x6e21d6568546],[]),
(0xa4070702461053039c118c406c50f8,[0xea7090d080c3,0x1420b9eb3806d,0x2251d63301cd,0x1b0331c720109,0x1b03212c3808e,0xee1aa0809802,0x4e09d6368146,0x14209d63301cd],[]),
(0xa431070240d01f0a1c103c43019cf8,[0x1ca29da602083,0xc7235ca020ac,0x1141eb4246c,0x14e31d6568c88,0x1a6711074b145,0xee320aa00db0,0xa46a92032de7,0xed518082b1c4,0xea6b80828cc4,0xee3280540c8d,0x1a6511003b1c5,0x1a4299e053127,0x802b56a339e9,0xb1be012a44a,0x883b990504cd,0x55bdca4b464,0xc069d2c2c08e,0xa43a98d73cc3,0xa05a924199ee,0x41041eb4246c,0xe65110d031c5,0xa023cea48dab,0x22041eb40d2c,0xc441a60a4e2],[0x41e75012d5a0ce21583104cfc0255,0x3e096848e594cc009433a019002e1,0x360f0944872d4c3812620cb080869,0x41ee6b16a4a0e621403104cf81131,0x358448568028ae31c4383c86412a1,0x41e9208055a9c8398236b086c12c1,0x41ee6b16a4a0c729003104cfc1849,0x360c425c112d4f01ca620cb082055,0x1d0668089595cc089437c01a422a1,0x41e65012d5a0ee29183104cf82609,0x1d0c4a96d215c6104037c01a430a1,0x3e0c7296d214c9100233a019030c1,0x358e408095a8a43982383c8643281,0xd2533964831a7121e10289288868,0xd2723e065b1a5409c1028928a054,0x246a5b1a6809c829de10102bca068,0x246833e0b689ca395810102bca070]),
(0xa419058240d10f2616103c01980cde,[0xcd2910a181c9,0x8e50cc5381ab,0x1441b9e768166,0x64539eb6a4e5,0x1275be0218024,0xc57340823143,0x645bdca034e9,0xcd514081b1c4],[]),
(0x4499258000c23c39a99b0038003300,[0x2011c832a9e6,0x400a170218a3,0x1a84958e82c06],[]),
(0x4499258000c33c79a99b0030003300,[0x2232007810ab,0xa88184149d60,0x93b8a61b504,0xc50ace883840],[]),
(0x858609e383e43c783e130001860cc0,[0x8312d2c54020,0x1822054b03c69,0x12a0888340187,0x416292359c8f,0x181508643a56f,0x1426040f1a164,0x225a80f22183,0x835b04182540,0xa6040ee1a5a4],[0x2d4f4b1ae41cc3104052406082903,0x41ec5b9aa4040521cc3124140890c]),
(0x8c0e4cc01fe07c300f07867ce00000,[0x43095e7200cc,0x622040c32ca7,0x623840f228c5,0x61288c723c0c,0x14b638624bc28],[]),
(0x960626620fd03e600603c3c6798000,[0x2263c86500a9,0x4c0bc86500a9,0x41231602a866,0x12a02da809dc2,0x1075c14e1b404,0x6428a000accc,0x107581c923550,0x1850992f1b444,0xc51b20013481,0x12a0356e79d0c,0x4c3040f1a4a4,0x1800bd2a33445,0xac101e623423],[0x41ee0b1a940c473148b500754040f,0x1dc9819e85840523583128b980507,0x39e863561040c31148951c118084d,0x3147839ed2ac41021232188700945,0x414c7a5073148313961034cf49034]),
(0xb00f0cc19801e03c03e1f67ce00000,[0x620bdcd30187,0x4309dc578086,0x620bca7600cd,0x2228d0e33487,0x432840e33487,0x623840f234c5,0x22191e72a8ce,0x23208c7281ee,0x43284c723c0e],[]),
(0xe10603e0c30931c7c9e3070e000cc0,[0x4a205093bc60,0x83124ea44020,0x49429af20023,0x4150de83b524,0x1280a9af22c43,0x833c04a32405,0x1434904101d10,0x414a9af20103,0x22220e04b86a,0x22429af23123,0x41520e37b889,0x1024840d539e3,0x480a9af20123,0x64128a744029,0x414286479d2e,0x4143c6a69d2e,0x29429af23043],[0x41e3539ac5a50731481008140830c]),
(0xa4c1041a4514633010f1483c0c50f8,[0x4171d0d30d40,0x101689837400a,0x4d0a0ea601c3,0x22720ed80d40,0x226a0ee64143,0x2251d0d30dc0,0x19040c8512401,0x54906c5a1f0,0x1011360c7106a,0x416810334187,0x226a0ce1c14c,0x1020b60c5006e,0x101131ca191b0,0xca3b9eb09002,0x414340351d8e,0x679c8b6b92a,0x45be0553126,0x226a0ca601c3,0x4d51d0130dc0,0xf2254b61cc5,0x2271d0d30d49],[0x41ee6b16a4a0e629061008d000147,0x41ee3896662928290610348880923,0x41ee6b16a4a0e629062080d041145,0x41e76890c4b96a218a100c30c1823,0x41e65012d5a0a418827730cf81921,0x3e0c7216d22822480e530c5e02289,0x3e0c7216d32864488e10145dc3288,0x1c43735845a928818a103c8743290]),
(0x960626620fd0fe606003c3c6798000,[0x64118ab0402c,0x41219855bc60,0x2230dec224ab,0xc51904102d90,0x642ad8280026,0xa20986402d8f,0x642860b11ccc,0x22311ec180ab,0x227b16550cc9,0xc5131630c08f,0x266086402caf,0x83598a103050,0x25608647acc9,0x655904683027,0x640940b64046,0xa610dec5b424,0xa62060b63862],[0x2d498390730c4c6840523c5f8181c,0x29704a1c311ccc6948103c5f82413]),
(0xe070183831c31c7f9fef8f80000000,[0xc82146278027,0x10709a0320045,0x23388c580088,0xc523c68700ed,0x6839a0220025,0x1053982279060,0x4340410224e6,0x28192072ac46,0xa419c060bc48],[]),
(0xa407046254154301919608c267fc00,[0x22234aa03c6e,0x1441890d281c1,0x221a8056ac8e,0x8a1890e281a1,0x41281447b469,0x8d70c0813141,0x251292b21de3,0x57ad870c122,0x645050d131c5,0xa20a92f20163,0x4172883015ab,0x835050e141a5],[0x10663944a62e094040d73c5a4005d,0x41ee69c8a4a0cc58c410145bc025c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_1 : OK 16 L17.flatten (d16_1_1.map (fun x => x.1)) := bat_ok (by decide) d16_1_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_2 : List (ℕ × List ℕ × List ℕ) := [
(0xa41905825015030616103b09818cde,[0x832b8ea02ccd,0x6451deb32405,0xa6229cd3a060,0x833280773cad,0x642a8076acce,0x8a30c0d3bdc5,0x8750c0f2a566,0x1ab7a5440b862],[0x41ee69c8a4a1631040c2985bc300d,0x10663944a62d01039a97c05a43205]),
(0xa407046214114301919609c067fc00,[0x8a1890d281c1,0x222280572c6d,0x836890a015c1,0xae22a0012d01],[]),
(0x92618201218a19436604046e049671,[0x20f4296418022,0x1e9510a60b008,0x26231496b9e0,0x1c44b5413400c,0x20f0ad4720868],[]),
(0xa4c1041a051053301071887c0c50f8,[0x2271d0a00da6,0x1cf4ada6228e5,0x4a385cd020c3,0x1cd5190039041,0x1ee3ada60112a,0x16d33dc722920,0x20060c850ad02],[0x41ee6b16a41ca62012110c1643029,0x3e0971d0d214401a82c32c1903089,0x41ee6b16a41ca62092100c15c3228,0x250a3107072c4d29de10302303288]),
(0xa4070702051053019c118c406c50f8,[0x1cd118ea02029,0x12a0b9eb69046],[0x1d4962ca4819c87b4231006503128]),
(0x921982012c0ac1586184070981b0de,[0x1027a96604029,0x415c1e86a8c0,0x20f3200158945],[]),
(0x92618209230a3146660414ce01168d,[0x1c96944602981,0x1866944903dc7,0x1c54982d01d8a,0x1cd6182511d20,0x12c694460bdc0,0x12e614460a9a0,0xce61449029a7,0x1c66944902987,0xac324ee785a0,0x1cc6a4e501822,0x1ac09d2e598a0,0x18e324e5105a0,0x45639e66a927,0x18d7182712ca9,0x18d724e112ca6,0x18a4b9e6410a2,0x1cd384c582580,0x1ae618274c0a2,0x1cd624e1140a6],[0x1cc85b14d83dc520043484728182a,0x1cc85b14d2813023c437047281982,0x29ac5a0e683dc52004348472c282a,0x29ac5a0e62813023c4370472c2982,0x29ac5a0e683dc520043484728302a,0x29ac5a0e62813023c437047283182]),
(0x920d82012c0ac148e0c40708c49631,[0x85504c802e0f,0x14b441e6090a0,0x1f05182402d05,0x20f404ca59c85],[]),
(0x920782012c0ac14a60e40708661e18,[0x14313dc929020,0x1aa4b88314001,0x4e0b5433812c,0x1f0410aa0186b,0x1434bdc221c28],[]),
(0x92618201218a15436604045e041a71,[0x1cf32989090a0,0x14b43e0110c80,0x14d7260028886,0x1ed600a9588c4,0x186714893bda0],[0x29ac5a0e683dc520c4102472c4229]),
(0x9261820120c81d41e604047c840f18,[0x68129700102f,0x1ee3314919480,0x1aa710a9820c0,0x1af600a95a0c4,0xcc714893bda0],[]),
(0x920d82012c08c55860c40718a41a31,[0x14b20510014cf,0x1f03148102968,0x14b3202403e05,0x1af625641a002,0x14c1b9e901041,0x1aa4b9041c002,0x2853e064aca4],[0x358e2a9283bc03105668106644229]),
(0x920782012c08d15860640748e40e38,[0x1cf1298901023,0x14b2be0601068,0x1e71958258026,0xea28c10138c1,0x20f5206502cc4,0x41700674958d],[0x41ee0b58b524e6291031001684234]),
(0x920782012c0ad15a60e40708640e38,[0x6a7952230028,0x221b9e93b140,0x1062be0a0106b,0x1220b9e36014d,0x1f041943580a4],[0x41ee6b16852466288e10105dc4384]),
(0x9c0e0cc01fe07c300f07867ce00000,[0x620bca7580cc,0x43395e1230c0,0x1e30894b38186,0x4128ce603c8c,0x1e208dca33167],[]),
(0x920d8201244ac15860c41708c41631,[0x646240f7282d,0x85441e60a960,0x18d724e300444,0xc1594883be00,0x1f04148b0182a,0x6409d2a639ed,0x43731496bc07],[0x31a84b80250ceb7c0a40988644189,0x25073288383dc56344102c6b44909,0x41ee6b16a4a0e629062080d084c09]),
(0x92078201250ac14a60640708641e38,[0x14b4148603e03,0x1f02a96831060,0x20f42d4601483,0x14048903095ee,0x14c7812223826,0x1075be051a8c4],[0x3e0d5396c194c82092101c1584294,0x2126828645944e61de10342304384]),
(0x920782212c0ac15a60e40708640e38,[0xea28c0183846,0x414b06d01dcf,0x1c20a4ed1818a,0x227240c53da3,0x640412e33548,0xc82c1eb1900a,0x1cd624e200c24],[0x41ee6b16a4a0e629062080d0c0385,0x41ee6b16a4a0e629003104d082225,0x41ee6b16a4a0e629061008d102384,0x90c5948969dca7c0c100c4b8a304]),
(0x92618201230a3146660034ce01968c,[0x1cd088ac81920,0xc14944f6818e,0x18d29829009c7,0x12c708a103da6,0x189704c203da5,0x1ae2982900987,0x26129ae494ef],[]),
(0xf00e0cc19801e03c03e1f67ce00000,[0x430bdcd38186,0x6229dc103c86,0x622840e33487,0x4e1858d2a1e4,0x430bd8d381c6,0x41191e72a8ce],[]),
(0x92618201230a3142e60024ce01968c,[0x1f04048302962,0xa2325ae78580,0x20f4102b50c40,0x1c96982062845,0x2c6a5622bc0e,0x14b20c48805e7],[]),
(0x92618201230a25466600249e0132c6,[0x14b204707a0e0,0x1cf4980a104ac,0x1c66a4e502982,0xcc694493bdc0,0xe25c18d23801],[]),
(0x92618201230a1545660404ce01168d,[0x1cf4a981100a6,0x185324ee785a0,0x20f40c440a960,0x14b1c1e808887,0xce694493a80c],[0x41ee6a5073102c2ac605081bc4215,0x39f0321271102b1b0a05341984311,0x41ee6a50728c2c32c805081a44381]),
(0x9261820123083545660404de213285,[0x1ee3298502422,0x18a2bdc61a420,0x14b80c480bc80,0xef0b08b28066,0xac3002768dc9,0xce694493a80c,0x16480c480bc07],[0x41ee6b16a4a026290603881c44215,0x25052184183dca38d8d02c7004223,0x41ee6b16a4a02530c803881c84229])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_2 : OK 16 L17.flatten (d16_1_2.map (fun x => x.1)) := bat_ok (by decide) d16_1_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_3 : List (ℕ × List ℕ × List ℕ) := [
(0x9261820123083545660404dc2132c4,[0x434296478600,0x1f012d4400d01,0x1aa708a9820c0,0x14c2bdc600523],[0x358e2a9283bc0b30c41810658420b,0x31a73104183dca28d2802c7104223]),
(0x92618201230a3545462404de013285,[0x18a2bdc602423,0x1cf3242503142,0x1f04106a58022,0x1041c1ea0082b,0x88541e312c20,0x881be0a58820],[0x3e0112c0869dcc2a8891984c04215,0x314111008825eb1b4ee3148e44229]),
(0x9261820123083505e60404de213284,[0x14b7a02414060,0x45719414bc0d,0x16a08c500208f,0x14b1120808c0f],[0x358e3a0204bc6b508a48186e0420b,0x31a73104183dca28d2802c70c4223]),
(0x92618201230a3545c62404de013284,[0x2a141e870c80,0x2a78c4804085,0x14b13e0400d09,0x1041c1ea0082b],[]),
(0x92618201214a3145660404ce01b0cc,[0x14b1048878e00,0xa1112f8150e,0x8142962041e3,0x1aa338204c045,0x1f00886859140],[]),
(0x92618201214a3145660414ce0130cc,[0x1f05a0021a824,0x17ad221b50c,0x1e0120c92054b,0x20f4102b11c6a,0x1e70308309566,0xa6731493bc0d],[0x31a73104183dca28d2802c6bc4123,0x3e042a40250cee42d8d09886c4183]),
(0x9219828120c88d49e384063d80401e,[0x6471d2d330a0,0x1c44958301daa,0x83624ed795c0,0x1c41b4cc480e5],[]),
(0x92618209230a3145660414ce0132c6,[0x1cd324ec104a0,0xcc4942e01daf,0x12e6980512981,0x1c66a40512981,0x1ae384ac024d0,0x4c6a56073c26,0x40428307b889,0x1808ed599c4,0x8882d4313c01],[0x41ee6a5073102c2ac601281bc102b,0x41ee6b16a4a0262906011c1c41183,0x3e0112c0869dcc2a88930c4c01503,0x41ee6b16a4a0e629062080d18202b,0x41ee6b16a4a0e629062080d1c2183]),
(0x92618209230a3145660414ce01168d,[0x1ae4982511d80,0x18509d2d199c0,0x1ae384c582580,0xac324ed785c0,0x7605ae5c0a3,0x169d8580dcb,0x64b9e56a982,0x120339ea6144d,0x1c5324ec505a0,0x18d09d25019cb,0x1ae2a4e600981,0xac684c700dc9,0x1ae2982900987,0x18571d2100da6,0x16a1c1e838881,0xc1615674b46e,0x1c56a4e602981,0xe97182d530a2,0xae61829029a7,0xc173549388ac,0x18d284c702dc9,0x18d29d2132dc0,0x1272b46c72c26,0x1c04b5420c0c5,0x1a0639614c0e6,0x16a7886434109,0xc14958e51daf,0x1272982e7b58a,0xc1732074ada5,0x97a985438c2],[0x41ee6b16a4a0e629062080d140078,0x3e0c3394b08d226a00429c1c8007c,0x41ee6b16a310292a062380d140191,0x3e0c3394b120a168c0449c1c80195,0x2984185007b605125c75988e40274,0x1483138c14a0ec6ae0f028d080278,0x2984185002a56f135c78188e40315,0x1483138c162c096a20f3a8d080391,0x86d7154b0a0c7611f0480d140868,0x296e331f00a0a768c04488d18086c,0x3e0c3b94b188c86900548407c0874,0x3105219a3809e93816e504ad40878,0x3e0c3b94b411236880530407c0915,0x86d7154b39121621f0300d140981,0x296e331f038d216a004288d180985,0x396429c6d7820a3090c484ad40991,0x3e021b4260218772c854a8d080c68,0x3e021b4263ad2072085628d080d81,0x3e0c2b94b0a0c769043480d141068,0x41ee6b16a28c493208009c1c8106a,0x3105219a3809e93816e504adc1078,0x3e0c2b94b391216a043300d141181,0x41ee6b16a4a02530c8011c1c81183,0x21863946d7820a209cb484adc1191,0x3141110085b4b01a4ee7988e41462,0x10ae68c260218712df04a8d081468,0x314111008825eb1b4ee2988e41503,0x10ae68c263ad20121f0628d081581,0x21863946d5092f201cb804ad81868,0x21863946d7820a209cb484ad81981,0x29632080971a0c0bce86941301c60,0x29632080963dae098e88141301d01,0xc456356a4a0e67120f080d142068,0x2d4c6ba0f4a0e530c80088d18206a,0x2dc7311a3809e928188504ad82078,0xc456356a310297220f380d142181,0x2d4c6ba0f28c2932080388d182183,0x2dc7311a34815028988784ad82191,0x41ed708c14a0ec1aca4028d082268,0x2d4208d206999023d077141302270,0x2d4208d2083dcd219076141302311,0x41ed708c162c091a0a43a8d082381,0x2dc7311a3809e928188504adc2868,0x396429c6d7820a3090c484adc2981,0x41ee6b16a48906390a018407c3062,0x2dc7311a3809e928188504ad43068,0x41ee6b16a31069388a040407c3103,0x21863946d7820a209cb484ad43181,0x10067360f4a0e560d6a088d184078,0x10067360f28c296216a388d184191,0x10066356a28c497220f09c1c84868,0x14076356a489067120f18407c4870,0x14076356a3106970a0f40407c4911,0x10066356a4a02570e0f11c1c84981,0x1dc3208085b4b00a58a7988e44c60,0x1dc320808825eb0b58a2988e44d01,0x8d619f00a0a770d4b488d189068,0x8d619f038d217214b288d189181,0x8d7194b08d22621f029c1c8a068,0x8d7194b120a160df049c1c8a181,0x38e208d007b6052254c5988e4a260,0x38e208d002a56f2354c8188e4a301,0xad71d4b188c8611f048407cb060,0xad71d4b41123609f030407cb101]),
(0x92618209230a3145e60404ce0132c6,[0x14b141e400d01,0x1e1120c92014b,0x470c0ce201ab,0x1cd324e508182,0x14b4086f08090,0xcd724ec100a1],[0xc057360f52426611683885e00383]),
(0x92618209230a3146660034ce01168c,[0x1cd104cc81520,0x18d09449019c7,0x18d7182901447,0x18d324e5005c2,0x1cc484cd29c40,0x1ae4982c01c45],[]),
(0x9219820104c88d41c585073f80001e,[0x6c215c7799a0,0x1c519cc06c08c,0x6461d2e281a6],[]),
(0x92318201218899136304066f0085a9,[0x1f04296309840,0xac6902903dc7,0xa96048e029af,0x14b43e0301822,0x260296373e05,0x817158953da6],[0x1cc85b14d28121811e21b87284215,0xc05089274394b33c8d8302f84311]),
(0x92618019230931464e0034fe603300,[0x4131dae04185,0xa66b82249d80,0x1862b4e1009c9,0x1c661409129a7,0x41338e06c185,0xce61441680e9],[]),
(0x920782212608e14a4464078c6010f8,[0x2e10d8d01d2a,0x4e0b4cc180e9,0x6c6a4e25b820,0x41724ed1818a],[]),
(0x9219828120c88d49c784073d80001e,[0x6471587019aa,0x83619a7015cf,0x833b9ac2a406],[]),
(0x9261801923093126660034fe603300,[0xae119ac02427,0x22334ee040ac,0xce6940912981,0x833ad4f0a010,0xf00806472962,0xc56b8090a982],[]),
(0x9219828120c88d11c384053d80401e,[0x69710ca6bc0c,0x8361d2e299a0,0x12470c0c33daa,0x64624ae7a9a0,0x14b120c07a601],[]),
(0x9231820921889912e304066f0001a9,[0xea340ae10023,0xc880c0a5bc22,0xcd01dc558490,0x60a9632be0e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_3 : OK 16 L17.flatten (d16_1_3.map (fun x => x.1)) := bat_ok (by decide) d16_1_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_4 : List (ℕ × List ℕ × List ℕ) := [
(0x9219828120c88d19e184073f80001e,[0x1c5219a754060,0xcd39483801cb,0x418296603ca8,0xc20820551d6f],[]),
(0x9239820124c88d41c585063d80401e,[0x183215cd01d2f,0x8c1b4ce280e9,0x83724ec015aa,0x1657a1890b402],[]),
(0x9219820104c88d11e585053f80001e,[0x8333dc92b140,0x64339e903147,0x83615c7019af,0x1271b4ce64085],[]),
(0x9239820124c88d11e184063d88401e,[0x83615c97a9a0,0x1e5520890b002,0x224296f818a0,0x8c1a4ee781a5,0x836b8a93a980],[]),
(0x9239820124c88d11e185063d80401e,[0x184195cd79d20,0x8960c0e2a9af,0x185235e902067,0x418190a3bc0b],[]),
(0x92618201228a3146660424ce00968d,[0xae6982902987,0x2202d2c43db0,0x12c6982503dc2,0x1cf2a98901823,0x1276182d795c2,0xa9704cc53da0,0x1256182e7a9a0,0x75c18d23843],[0xd0c52cae341e06a4243889d84815,0x2405191077c1cb309ac5041344911,0x342410c0a4b11029d6e79896c4c11]),
(0x92078201050ae11a44640788e000f8,[0x104541e502cce,0x411992a3b9e0,0x1267a84143860,0x1c3128e64c020,0x41730c04bced],[]),
(0x9219820104ca8d09c584063b80401e,[0x8361d2d315c0,0x1f05090102cc5,0x18a4910f1980e,0xae235401c127],[]),
(0x9261820122883546660424de203285,[0xea08cc5801c4,0x1c5618093a9a1,0x1f042d4400462,0xe00b97063465,0x20f20c4b51d01,0x1ee2a9861a420,0x835850f3a810,0x18629d2d089c0],[]),
(0x92318201098a19136304066f0085a9,[0x14b7a0c204061,0x1cf4a98101504,0xae61029029a7,0x20f1ad420a0c0,0x16a40c02819e1,0x16a820c30bc40],[0x29ac5a0e628121811e21b872c4215,0x25cb530e668d10200222bcbe44231,0x1ca6404601394b4bc8d8303044311]),
(0x9261820120ca3146660434ce00168c,[0x1ed104c90158b,0xe0689c659190,0x7685c558d90,0x245887079d00,0x1f0508683ac24],[]),
(0x92318209218a9952c704066b0001a9,[0x2065044371d00,0x703082802d47,0x1c02a9a124126,0x2034044659d40,0x85730c04bced],[]),
(0x92078221260ae14a446407886010f8,[0x2271d2d00d86,0x1c21a4ed0302a,0x1276b0620382b,0x1139ea6a4cc,0x1e34a96811401],[]),
(0x9219828120ca8d09c584063b80401e,[0x6461d2e015a6,0x22541e802cc5,0x8c70c0933da7,0xac1a4ed22dc0],[]),
(0x9261820102ca3106e60424de203284,[0x1618086403ced,0x2823e0b0086a,0x1ed6196248405,0x209deb3308d,0x620c1eb02087,0x180da72156a],[]),
(0x9039820124c8cd11e584053d80001e,[0x8353dc92b0c0,0x412990a3c1e0,0x227a968040a6,0x1f04092a0980b,0x225160832c0f,0x5399830bc82],[]),
(0x92618209228a3146660424ce00168d,[0x1ae384c582580,0x416ad203a190,0xea70cc0090b0,0x18d4982501dc2,0x1c54982c51da0,0x262b9e93a98d,0xac4982d79dc0,0x1ac724e6088a0,0xae618293a9a0],[]),
(0x92318209098a19436306066f0005a9,[0xad638c4080e9,0x18d29d2e30024,0x2659c0d19590,0x1846940933dc7,0x185224ee785a0,0xae0a4ec511a0,0xae61029029a7,0x1c54902d01d8a,0x625c1e832807],[0x41ed708c162c0a1a4a8390d080855,0x20e96b16a28c4071a040bc1bc1055,0x2d4d618804a0277160313c1c82055,0x41ed7248162c0a3150311c1a02845]),
(0x92618209228a3146660424de203285,[0x18629d2d009c1,0x1c6685253a980,0x1c6614093a9a1,0xac698093bdc1,0x1a62b009089c7,0x1862a4ed789c0,0x1ac29809389c1,0xae618090a9a7],[0x31a84b80250ce523d613408640079,0x3e042a40250cee4316133486c0859,0x31a94116150cc573c023c08640869,0x41ee6b16a28c464a08101c1901059,0x20e96b16a28c4e340800bc1a41069,0x41ee6b16752446290600a05e01c41,0x41ed7146052426611671205e02055,0x20ed4988028c2e6416a13c1a42069,0x41ed7248128c066216a11c1902849]),
(0x920782010d0a611a6064078ce000f8,[0xd058c85028ed,0x2230dea3a40d,0xea302040b8a2,0x1f02a964020c3,0x226b0c04bcee],[]),
(0x92618211230a3146660424ce00b2c6,[0x1cd31c222c180,0x1ac724e5080c2,0x18e6a4e5080c2,0x276348274166,0x1260b9ea61402,0x18d31c222adc0,0x1867142903da7,0x1262b9ea6840c,0x1864944d01dcf],[]),
(0x92618019130a3126660034fe603300,[0x223b49030165,0x41338ed640a0,0x187119606bc25,0xcc7140913da1,0x83041e80ad42],[]),
(0xa423070241941b089c106e030315a9,[0x14e3848502da8,0x1a77150120146,0x1aa71828280e4,0x812b56f72547,0x883360c508ee,0x16f0254519022,0x20c008e619109,0xaa038ed584c4],[]),
(0x9219828108ca0d11c384053d80401e,[0x646152e029a7,0xc81296f02430,0x6d391cc024a6,0x8c68c092bdc7],[]),
(0x920d82090a0ac11460c41709c01b41,[0x6d61d22011c1,0x1c46844301d30,0x1a311d247040c,0x1846a56013c23],[]),
(0x920782210a0ac11460644709601ee0,[0x2219d2d011cc,0x836802259d30,0x1a30b80764049,0x414b5cc01c64],[]),
(0x92198019140b812861803633e67000,[0x646092d095c0,0x222c08d5b807,0xa6041e70ad42],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_4 : OK 16 L17.flatten (d16_1_4.map (fun x => x.1)) := bat_ok (by decide) d16_1_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_5 : List (ℕ × List ℕ × List ℕ) := [
(0x9239820124ca8d51c584063988401e,[0x83615c97a9a0,0x14b4160278029,0x480be062814b,0x69215cd5018f,0x8c1a4ee281af,0x22341e83ad40],[]),
(0x92618209228a3146642424ce0032c6,[0x18d29d26585c0,0x1a60a4ee11580,0x1c62a4ed50580,0x12c698050bdc2,0x45335ec02d27],[]),
(0x9239820124ca8d51c585063980401e,[0x183215cd79d20,0x64615cd780e9,0x189235e572c60,0x1020be062814b,0x417a0eb340aa],[]),
(0x920782210a0ac11440e40749600ee0,[0x4161d2d191c0,0x1c4135400c127,0x16e0320549d0d,0xe880d65030ce,0x1cf524a813001,0xea00cb0138c1],[]),
(0x92618209228a3144e60424ce0032c6,[0x17011d0468c20,0x142405e981804,0xea0389028466,0xe9334ac101c1,0x4e334203c12c,0x10482d4313c01],[0xd0c52cae341e06a42411c9d8006b]),
(0x92618209228a3142e60424ce0030cc,[0x1c268586024f0,0x4059dec69890,0x14d3b8412a606,0xa13380750da9,0x18111d266b9eb,0x1813344072d27],[0x250a6360f3082758cae0107ac1063]),
(0x9219828108ca0d49e386063d80401e,[0x8e1958d51d20,0x1a41b8cc480e5,0x644b0ad79dc0,0x6469d2e330a0,0x8e1b549380ac,0x6e290ed4b00a],[0x41ee6b16a4a0e218406290d10005d,0x2d4c6a50728c40099c483c1c41055,0x2d4d614604a027119c483c1c42055]),
(0x92618209228a3144e62424ce003286,[0xcd624e5105c0,0x1c53354960027,0xae61d26005a3,0xce2b54960027,0x1a629d21609c0,0x1c5324ed53020],[0x2964801ee69d83125012983c81063]),
(0x92618209228a3146e42424ce0032c4,[0x161808646a0e0,0x18d29d26589c0,0xcd724ec088a0,0x45335ec3ad20,0xcc2a4ed009cf,0x1041c1eb50801],[0x342410c0a4b11029d6e33c96c006b]),
(0x9039820108ca4d11c384073d80001e,[0x1060894f580b0,0x225190f82ca0,0x83730054bced,0x12550d0e2300f,0x20f12d4832420,0x412990f3ad40],[]),
(0x9219828108ca0d49c386073d80001e,[0x222c0e652c08,0x16581d023002d,0x646b0064bcee,0x1a4730a701869,0x642b8c7031aa,0x5009566500e8,0x83638cd494e0],[]),
(0x90638201228a3146660424de203285,[0xcd29d2c089c0,0x1cf2a989080c3,0xcc095ae024ef,0x12773586808a0,0x10023e0252563],[]),
(0x90638201228a3546660424de003285,[0x18629d2d009c1,0x1cf2a9861a420,0x1217a986438a0,0x1ee50525430c3,0xe973586008b0,0xac718090bda7,0xe9638406c0c5],[]),
(0xa429070240d40f0a1c103c43019cf8,[0x14d38c8503dc8,0x1ca19507019ab,0x1043b990680ca,0x1043b990504cd,0xe653404730a8,0x1c74186d01550,0x1cd51867020a4,0x1c769804540a8,0xee52086041a3,0x7320ad60dd0,0x1043b6060b1ca,0xed4186a015cc,0x14d28cc7021cf],[]),
(0x920782412c08d15461640748e00ee0,[0x4171d2d03083,0x182704093bda3,0x41624ed791c0,0x2e1118d01d2a,0x1c2684093a984],[]),
(0x92318301218a19534704166b0005a9,[0x1276848c5b8a0,0xa97102c53da0,0x1a5730c748081,0x1c4694093a986,0x1cd29c0134184,0x185224ed005cf,0xc1040ad41dc3,0x127604856b9eb],[0x1dc320808825e60ad8d2a88e40855,0x2d4c6a50728c4071a040bc1c01055,0x2003089c72a56623d4d8308e42055,0x1d0c7254b08cc0689e42c01c02845]),
(0x92618219230a31664e0034f6603300,[0xce69441600e9,0x2281d647006d,0xce634a149c40,0xa67092d38181],[]),
(0x92318201218a154363040c141361a9,[0x20f5044332d00,0x14f1250419406,0x20f1a0ca0082b,0x14b1990f80820,0x411ad48301f0,0x127714cc53da4],[0x31aa5b90903cf0290620986644225]),
(0x92078201260a514c60640c441c1cf8,[0x16a2c1e618088,0x1e0428412a464,0x6043ce12b04b,0xf4a885120c1,0x12353dc133045,0x708dae44182,0x14b820c51bc80],[0x3e0d1b96c3a548314810081684294]),
(0x9219828120ca0d49e3840c0411f01e,[0x1c3224ed51580,0x6429d2d431c0,0x12053dc313086,0x417990b54009,0x6471407521a9,0x22441eb2980a],[0x3967124cc50464021e56c0a480315,0xccf2910c5392b104076c09d42311]),
(0x92618201218a154366008c15071b41,[0x2923dc61a980,0x2531de05218e,0x221c1eb51100,0xa46a58603dc2,0x1cf618202a889,0x186694893bdc0],[]),
(0x92618201218a150766040c15071b89,[0x16a441e309040,0x297a986038a3,0x16a13e0820460,0x12153dc5230c3,0x207a0cc19cab,0x14c28526401cf,0x1c6694893a80c],[0x358429c225a14e3246f0407184225,0x14016988353d823c1697205684231,0x82471d8d020c5525e382c6f44291]),
(0x92618201218a150766040c15071b41,[0x20f091030096a,0xa44984a701ed,0x20f1844a0208b,0x14b20823821e0,0x14b184507a080],[0x44571909030e4534707ac658420d,0x2dc7311a3831e92a041028adc4229]),
(0x92618201218a1506e6040c15071b81,[0x22229637a200,0x16a404430120f,0x16a10c904040f,0x20728e5820c4,0x1041ad4f80022],[0x31a85380119126394507ac6e0420d,0x2dc7311a3831e92a041028ad84229]),
(0x9261822120ca0d05e6044c05858fc0,[0x1a6724ec21460,0x130190016a84e,0x801a5616bc46,0x60810ee119ab,0x4122d4f1a130,0x1cd30c0724189,0x14349041741e6],[0x358429c225a14e3240f1c06f4012d,0x82471d8d020c55256f1c06f4110d,0x48f488cc538683ac056c0a00210d])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_5 : OK 16 L17.flatten (d16_1_5.map (fun x => x.1)) := bat_ok (by decide) d16_1_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_6 : List (ℕ × List ℕ × List ℕ) := [
(0x92078201250aa14a60640c80781ee0,[0x1f042966190a0,0x14c13dc401829,0x2261d2d00dc4,0x1472004140dd0],[]),
(0x920d82092c0aa15860c41c80d81789,[0x6c71d21201a2,0x1c36082d38124,0x1cc38823225a0,0x1cd3844c82460,0x1834882d79dc0,0x1c260c093a9a4,0x8913dc33018a,0x18d3844e0246b,0x6e60809229a7,0x1cc1882d38124,0xee1b4800c04c,0x807a98233868,0x18e19d2d20820,0x1cf3314448d02],[0x358429c225a143780ce82471808cc,0x31a941801741e221cab50c3b40c4a,0x447291ac5a143780ce82471820cc,0x41ee6b16a2904718526020178282a,0x3e0c4b94b31ca3101a122019428c8,0x264258d741e221cab50c3b4a04a]),
(0x920d82092c0aa15860c41c80b81b89,[0x1c361d2d20022,0x1834882d79dc0,0x8d639671c022,0x1ac3844e5a460,0x1c3608093a9a4,0x1c3608046a8e9,0x6e6082d20127,0x12403dcc50866,0x1cd3844c02470,0x6c7080923da7,0x60111a75398f,0xee1b4800c04c,0x1c0111a754183,0x4651123431cf,0x18e38823425a4,0x1cc38da122402],[0x82471d8d020cf1c0aa5a46f408ca,0x1025106773e0b3242c69440c0c4a,0x31a771041020cf1c0aa5a46f420ca,0x41ee6b16a4a0e629062080d202828,0xce45080873e0b3242c69440ca04a]),
(0x9039830120ca4d51c784073980001e,[0x8e19987034aa,0x64615a7799c0,0x83539e933005,0x1c3290ec3340a],[]),
(0x9239830124ca0d51c585063980401e,[0x644b8ac51da0,0x12c235e572c60,0x8d19d2c315c0,0x184195cd024ef],[0x11255b04869dc33040a7c04b8005d,0x11255880869dc33302a7c04c00855,0x20e96b16a28c40099c483c1cc1055]),
(0x9039830124ca0d51c585073980001e,[0x646b0c7480ae,0x2051196743420,0x83639e96a807,0x1a4638a701869,0x8d1b0c7015c9,0x836b8a749980],[]),
(0x92618201230a294666040c2426b2c4,[0x16a20c4f40030,0x1f02086142d40,0x1c661429029a7],[0x2dc941d86835e311481028bf44223]),
(0x92618201230a294666040c2226b685,[0x16a23e0110068,0x14f1a50009885,0xa9684ce02983,0x262b9ea6892c,0x1af4b06132ca0,0x1257182c53da0,0x1ee398251258a],[]),
(0x92618201230a2946e6240c2606b285,[0x1440be0848860,0xa67058903daa,0x1256858603dc3,0x1c64b54501c2c,0x1c5324ec081aa,0x1250986a681ee,0x25329a978dc0,0x1257986163540],[]),
(0x9261820123082d4666040c242632c6,[0x14c339e148045,0x1cf304a902982,0x14b20868041e1,0x18e3980d0a4a2],[]),
(0x920d82012c0aa15460c40c80b89b89,[0x1ee1a98920440,0x14b2be0609100,0x6c688293bdc0,0x16a298104102f,0x16a7a025040c4,0x4170d8953da4,0x18a784434b8e5],[0x24011910581dcf52c4d61837c4305]),
(0x9261820123082d4666040c2426b2c4,[0x28508647ae00,0x1c6624412a80d,0xa13240f70d4c],[0x316d0a9283406771045780188420b,0x2d4c6a50734025710037881d44223]),
(0x9261820123082d4666040c2226b684,[0x14c784c503922,0x1f050c4442c20,0x435a024829e7,0x1e148d8022caa,0x262b9ea3892c,0x16a1903078808],[0x41ee0b58b3246a390454001d8420b]),
(0x920d82012c0a255460c40c90d81781,[0x16a2be0601101,0x1cf10d4460409,0x14b241e131500,0xa4404cb5020f],[0x30c74256e1b540092022bcbf0420d,0x358e0a9283146f209678006844289]),
(0x92618201230a0d4666040c3606168c,[0x20f1048b00d0a,0x247ad4204103,0x43241e850560,0x62441e450161,0x14b241e200503,0x1ee3314228409,0x4353e084ac24],[0x358e0a9283944b30df02006704283]),
(0x92618201230a0d42e6240c2606328c,[0x2a2bdc618920,0x1ee5192513020,0xae324ed50181,0x625201022c2f,0x1e7008a65b028],[]),
(0x92618201230a2d46c6240c36063284,[0x14113e0430d00,0x20f40c4b0808a,0x10450c4f02c30,0x14b2212f10070,0x2b410e278203,0x881c1ea58820],[]),
(0x92618201234a294666041c26063685,[0x1f01ad4808880,0x141190a9401f0,0xef0310b30825,0x1ed2b06132d27,0x1041c1eb0082a,0xd285c71c189,0x1c628187489aa,0x1f01ad4008888,0xce600a9129a7,0x1c660125129a7,0x885c1e302822],[0x41ed628e622465588204387f04891,0x3e05234205098941d6333851c4909]),
(0x92618201034a294666041c242632c4,[0x625be0402901,0x20f2086b52020,0x2e334474c180,0x1015c1e438860,0x4d0b2074b966,0xa6731493bc0d],[0x41ee6b16a4a0e629062080d24402b,0x1cca6360f22465588207207f04823,0x41ed7248132c056204351cd284c03]),
(0x92618201214a294666041c3606328c,[0x20f5886802881,0x1f01102b50d00,0x1866b827008a9,0xcc285c7789a0,0x62441e402961,0x203b50b60e05,0x1f05a00322822,0x97948a63866],[0x41ee6b16a4a0e629062080d2840a3,0x40d215f05098941d6371851c4823,0x41ee6b16a4a0e629062080d2c4c03]),
(0x92618201214a2942e6040c2606328d,[0x20f1a96400901,0x16a43e0408c40,0x16a1c1e820820,0x20f1ad4808880,0x20f4102a1006b,0x1aa285c04c0c3,0x201b51049d65,0xe334472c189,0x1f04296438861],[0x41ee6b16a4a0e629062080d3042a1]),
(0x92618201214a2942e6040c3606328c,[0x2453e0312d00,0x14b441e200483,0x14c4988f2880e,0x1f01ad4408900,0x8150c4802df0],[0x2dc941d86835e311481028bf84223,0x358e2292838c0b305f01146644283]),
(0x9059820104ca8d09c584063b80401e,[0xa8129700242f,0x6471d2d01586,0x16a141e82a420,0x18470c0933da7,0x1854916d19c0f],[]),
(0x92078201250aa15460644cc0781ec0,[0x1f0590a602903,0x2260dc7791a0,0x226b86701189,0x1c30b48064047],[0xc4d299f05118959dc1020504400f,0x41ee6b16a4a0e629062080d34408d])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_6 : OK 16 L17.flatten (d16_1_6.map (fun x => x.1)) := bat_ok (by decide) d16_1_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_7 : List (ℕ × List ℕ × List ℕ) := [
(0x92618209230a294666041c2606168d,[0xad0a4ec019c3,0x1cc31d25105a0,0xae4982d51d80,0x18d384ce024ab,0x4d7320732c29,0x1cd384c582580,0xac4982e79da0,0xe07320d12c26,0x16a441e408c47,0xc07314913ca7,0x1cb6b20748826,0xe05c181139a8,0xc04a98e208af,0x1ea010a941862,0x20b021a121c62,0x1ed6156130ce9,0xad624e600dc1,0xb07354938cc1],[0x41ee6b16a4a0e629062080d3800d1,0x2126394227360b20c0f53071008d1,0x41ee6b16a495063880408c0981074,0x3e0c2b94b090c76a062480d381128,0x82431d8d80dca2a1e05a47101928,0x41ee6b16a4a0e629062080d581c28,0x31a849c225c14e30c057903b81d01,0x3e0c2b94b010c76a062484d241d08,0x445399097360b20c0f53071020d1,0x41ee6b16a4a0e629062004d242291,0x3e05634803a9217204332cd5822d0,0x35873204178dca4c0055903b82311,0x3dcb4414c69c82018a11a417828c1,0x39f002d8a1984441ca16a41782928,0x31a73104180dca2a1e05a47103128,0x2d4c6ba0f4a0e629062004d244891,0x100d615f03a9217204332cd5848d0,0x82831dac78dca4c0055903b84911,0x2dc8488cc815e03b4241a87c44d01,0x19824a16e815e03b4241a87c4a301,0x2d4c6ba0f4a0e629062080d58b028,0x4474a18d5c14e30c057903b8b101,0x296e2b1f0010c76a062484d24b108]),
(0x92078201050a810a60640e00ec60f8,[0x411992a039e7,0x22634c748dc0,0x18a33dc202428,0x12613dc11818a],[]),
(0x92618209230a294666041c22263685,[0x1a50a4ec199c0,0x1cc3982d024a2,0xae4982c51da0,0x18d384c5025cb,0x1a2384cc825cb,0x1cd09d2c018b0,0xac324ed005cf,0xe06b20b3082e,0xc02b9ea3892c,0x1a5624e600dc1,0x14b410f078443,0x1656b0693bc26,0x60591a14260f,0x60510a9405f0,0x60790a94054b,0x3811a14256a,0x1ee614460a8e9,0x1f0410ca5a443,0x353e084ac85,0x382d486bc81],[0x41ee6b16a4a0e629062080d3c00f0,0x3e0c1b94b395216a006110d2000f4,0x41ee6b16a4a0e629062080d4002f0,0x48940805538703b5867acbf008f0,0x41ee6b16a4a0e629062080d500909,0x3e0c2b94b020c769062484d280d09,0x3e0c1394b4152069c640980701055,0x41ee6b16a49106388032840881074,0x41ee6b16a30c092a024388d3010b4,0x3e0c2b94b38d206a024308d3010d4,0x3e0c2b94b0a0c769062480d3c10e0,0x41ee6b16a114291a006390d2010e4,0x1c03208c17a2092b56e530b3410f0,0x41ee6b16a0940911c644180701134,0x3e0c2b94b0a0c769062480d4014e0,0x1409388817ba034358652cbf018e0,0xa649c2450d6e4418d7883b81d01,0xa242424538703b5867acbf020f0,0x2d4c6ba0f4a0e629062080d502109,0x41ee6b16a4a0e629062004d282309,0x14074188178dcb4c18d5083b82311,0x41ee6b16a4a0e629062004d30280b,0x4c328807835ea2390c4acb342909,0x3e0c2b94b020c769062484d30290a,0x10223a4a07ba034358652cbf030e0,0x2d4c6ba0f4a0e629062080d4040f0,0x2d4c6ba0f4a0e629062004d284909,0x102641ca078dcb4c18d5083b84911,0x29c42880d81de81b0264ac7ac4d01,0x296e2b1f00a0c769062480d4090e0,0x296e2b1f0020c769062484d28a109,0x1a22914e81de81b0264ac7aca301,0x4874980550d6e4418d7883b8b101]),
(0x920782010d0aa11660640c80fa0ec0,[0xa47a968040c3,0x1ed030650a562,0x88041e63ad4e,0x4150dc07b489],[0x3e0a6b9091acc51118101c160422c]),
(0x92078201250aa14660640cc0781ec0,[0x8553e081acc0,0xc322968015f0,0x1cf504c04b082,0x16a78cc544004,0x1f0594881a8c0],[0x41ea71c443146c425a102c684428c]),
(0x92078201250a315460640cc0781ec0,[0x16a20cc879600,0x1ee0a48a61802,0x1a30320b11ca1,0x419d4183848,0x6643e0b51480],[0x10ee0adf04254d31583100818428c]),
(0x920d82092c0aa15460c41c80d81789,[0x18d4844329dc0,0x1c33882d22580,0x1c3124ec005aa,0x1ac38443025cb,0x1ae3844382580,0x1834882d01dcf,0xe06b97061023,0x206b2074adc5,0x12768d611118e,0x401b9ea3912c,0x1cf1882c224ea,0x707082d21d2a,0x607092c53da4,0xe9638a21a9a1,0xd604ee2c06b,0x1806844329d2b,0x182dc7431a5,0x102ad4669101,0x22639671c1a9,0xf2296619502],[0x358429c227220303ccb52470c08c5,0x8262152880dcd780ea5b07081922,0x41ee6b16a4a0e629062080d641c22,0x31a849c22741e3280cb5103c81c42,0x445399097360303c8b53070820c5,0x3e0c1b94b39928215a1100d642285,0x35873204178dd00152a5903c82305,0x3dc85c0e9128660940d23017828c1,0x39f0021271984a285646b01782922,0x31a73104180dc8780aa5a470c3122,0x41ee6b16a4a0e629043004d4c4885,0x20226356a4c0e6291c303cd4c48c4,0x82831dac78dd00152a5903cc4905,0x30c8389cb7b605205230287c04c42,0x19824a16e815ed090e01a87c0a301,0x3e0c1394b39928215a0184d4cb022,0x4474a18d741e3280cb5103ccb042,0x50d7094b39930215801bcd4cb120]),
(0x920d82092c0aa15460c41c80b81b89,[0x1c3124ec505a0,0x1ac09d23589c0,0x1cd09d2300990,0x1834882d01dcf,0x1ac4844301dc5,0x1c311d2c005a4,0x206b20b49cae,0x401b9ea3a48c,0x1ee1882c524e4,0x1f04184a2a48b,0x70b970611a3,0x80128ee7c068,0x411b98d21d2a,0x1800a5651bdae,0x250d0449dee,0x807a06259d46,0xa0819a14256a,0xe19d446c04c,0x1cb81cc86b081],[0x41ee6b16a4a0e629062080d440125,0x41ee6b16a4a0e629062080d480325,0x48848805835ee330ea1acbec0925,0x3e0c1394b39928215a008cd340cc2,0x3e0c1b94b39928215a1100d4410c2,0x3e0c1b94b39928215a1100d4814c2,0x41ee6b16a4a0e629062080d601892,0x1c03088c57ba0d6208952cb2c18c2,0x2d4c6ba0f30864004e941407c1912,0x124104a873e075a86c6983b01c42,0x3e0c1b94b39928215a1100d60202d,0x296e3b1f0190c2081a849407c204d,0xe220ca6835ee4302a4acb2c2125,0x24011910581dcf52c4d6183b02305,0x41ee6b16a4a0e62904100cd342321,0xa2424245186d5b8f07b0bf028c2,0x1409388811b54672d0f830bf02921,0x10223a0a07ba0d6192352cbec30c2,0x41ee6b16a4a0e629062080d684125,0x20226356a4c0e62906e03cd5c48c2,0x1026424a078dd0634eb5083cc4905,0x3403089ca7b2073148942c7a84c42,0x3e0c1b94b39928215a1100d6890c2,0x50d1894b399302158073cd5ca121,0x1a220d4e81dec298284ac7a8a301,0x48939805741e36b10a5883ccb042]),
(0x92618209230a2946e6240c26063285,[0xa64b02d01dcf,0x1257354100ccc,0x1c53058d01d2a,0x1267140c0bdaa,0xae324ed0818a,0xce28587509a9,0x1c63b02d124a0,0x1a50a4ee030c3],[0x41ee6b16a4a0e629062080d5402b1,0x2dc878db011141398054b0c1c0329,0x41ed7248132c05620433a8d282291,0x41ed724c30ac0c120853a8d3422a1,0x41ee6b16a4a0e629062004d2c2309,0x1c232885831e13b50958c080a301]),
(0x92618209230a2946c6240c36063284,[0x22540ce41c04,0x62441eb0808a,0x885087002c2f,0x1aa0b86032605,0x8880c4a5bc20,0x1c66b027008a9,0x1614400313487],[0x2dc8488cc815e03b42450c7c4022b,0x29c42880d81de81b0265a47ac02a3,0x10aa3080e831e13b5091ac080a203]),
(0x920d82092c0aa114e0c40c80b81b81,[0x85541e60ad00,0x1c311d2d00584,0x14b314900050f,0x220d0f73147,0xc135e93946e],[0x41ee6b16a4a0e629062080d4c022d,0x41ed628e622462080ab7207dc220d,0x41ee6b16a4a0e629062080d5ca209]),
(0x920782212c0aa15660640cc0780fc0,[0x6e111a70402a,0x1041ad4603e07,0x4e09d2c201a3,0x2e10d8753480,0x14b8180443c65,0x2271d2d18184],[]),
(0x92078201290aa15841644cc0780fc0,[0x4160dc77b480,0x2261d2e181a4,0x22711ac50ce0,0x1ac11d201adc1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_7 : OK 16 L17.flatten (d16_1_7.map (fun x => x.1)) := bat_ok (by decide) d16_1_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_8 : List (ℕ × List ℕ × List ℕ) := [
(0x92078201250aa15841644cc0781ec0,[0x41191ac7b8e0,0x4c09d2e181a4,0x4161d2d201c3,0x1cf2298102446,0x226348703869,0xe0191a243830],[]),
(0x92078201250aa14a41640c80781ee0,[0x16a28cc8041e9,0x20f4148a180cb,0x2261d2d00dc4,0x6e0b5403c122],[]),
(0x9219828120ca8149e3840e0181cc1e,[0x647158d524e0,0x8371d2d300ac,0x1aa2a483081c2,0x1207a98313881],[]),
(0x920f82012d0aa15460640c807a0ee0,[0x4160dc97a9a0,0xc57a96804069,0x16a7948604103,0x220248a1bdcd,0x4c0a4ee181af],[]),
(0x920f82012d0aa15460644c80780ee0,[0x2260dcd79d20,0x1226040e1a9af,0x413b86d02584,0x22624ed781c3,0x41724ed50d80,0x1065948f82860],[0x41ee6b16a4a0e629061008d6c4087,0x36037a16e11146015270b0c184125,0x41ee6b16a4a0e629003104d5c4885]),
(0x900f82012d0aa15460644cc0780ec0,[0x4160dc7791a0,0x20f3296428109,0x20342c072b486,0xc82ad501900f,0x4173149681e7],[0x19824a16e815ed0914700c7c0402d,0x1a220d4e81dec299614247a8408d]),
(0x920f8201250a315460640c80781ec0,[0x227a98903864,0x411912a039e7,0x665148f4ad00,0x2c4880e19daf],[]),
(0x92078201290aa15461644c40780fc0,[0x2223dc91b140,0x1c20a4ed50184,0x1ee1240a61481,0x2269d2e01183,0x4160dc7011af],[0xc4d299f05118b425c101c580400f]),
(0x920782212c0aa15a41e40cc0780ec0,[0x4170d87011aa,0x827040c1bcea,0x1c26348148ce0,0x416380468ce9,0x4171d2d18184],[]),
(0x31e121e630080c81d87300c1860cde,[0xcc6946440167,0x12a08907801ee,0x166235c50246c,0x8b30c0e6c0ac,0x1074bccd13001,0x18d2988340167,0xe80bcad53122,0x4103dd03a548,0x417a92783900,0x1e801c226a54c],[0x1d0f3396a4840520c506344142131]),
(0x31e121e630080d805863c0f1860cc0,[0x1a62b06438168,0x8b30c0e640ad,0x107031412bc46,0xa0bdd03a448,0x642ac0e6c0cc,0xc54b5cb39008,0x10703ccd53122,0xa61aced72584,0x645b985804c0],[0x35ec5a92730c45239010408545c04]),
(0x92078201250aa14661640c40781ec0,[0x2223dc903143,0x1c320a000b547,0x1cf124040994c,0x4152460235ee,0x1c1124ec501a4],[]),
(0x3c61c8618c020c60106c0f0181b31e,[0xc5628225bc0d,0x834adcd01d8a,0x1a448c0e51d8b,0x1000bdd029c46,0xa613d8a42c20,0x646a40e5418b,0x1836a9c92848b,0x8d58d8903947],[]),
(0x92618201038a154366048c15031b89,[0x20f1a08b0804a,0x1c6614093a9a1,0xc50b14f72407,0x1520ce81ca3,0x16a820823bc61,0x1ee3140a62121,0x18d01d25599c4,0x805b4623a60c,0x1c5619014a8ed,0x1439672b20a,0x1cf314274a18a,0x20440ae59d43,0x4080da452568],[0x41ee6b16a4a0e629062080d704825,0x41ee6b16a4a0e629062080d7c4c05,0x100880cca0ac474b8ad7b08344c11]),
(0x920d82012a0a455860c48c80d81789,[0x20f42d41200a6,0x1c3124ec005aa,0x6c11d2e205a0,0x1ed6112259867,0x1ed6112259860,0x1cf48caa60022,0xc12a96803e09,0x1a7011cc58c50,0x697314113c0d,0xed201835b850,0x11002d45384c4],[0x41ee6b16a4a0e629062080d744885,0x2dcf2a50c198876c041028b284d01]),
(0x92078201250ae15c44644e406c00f8,[0x2260dc7799a0,0x226b86701989,0x20f314881ad40,0xc953dc220025,0x6a33e08100a1,0x18d11d201adc1,0x105341e41ad40,0xa8241e658d40],[]),
(0x92618201034a1942e6048c15031b81,[0x411ad4f20110,0x20f1ad4800824,0x8a181e909850,0x1821a71956a,0x1ed21d2659581,0x1f012d4820460,0x2c335e43ad25,0xc5731493bc0d],[0x3e0c2b94b3912168102198d58402d]),
(0x92618209038a194366048c15031789,[0x1ac29d26091c0,0x1ac3b8860a405,0x2e29d486400d,0xcc2a4ed791c0,0x18d29d26091cb,0xe16b97062005,0xc5724ec53da0,0x28040ae59d43,0x6013e0b52089,0xc903dc513144,0x6082d4813c24,0x401be084a964,0x76b20133964,0x1ac3982e224a0,0x1903848b70da8,0x1f01a08b09c4a,0xe0635c1240ab,0x1c5698293a980,0x1c561d2d400c1,0x933dc522982,0x804bdac1acc2,0x1a70b2002916e,0x20821a71b96a,0x101a08b51c41,0xc12b8ed54188,0xe082dc12310d,0xa1a12f09450,0xf488aa1a0c4,0x6203e0b52089,0x18571d260bda8,0x12773586090b0],[0x41ee6b16a4a0e629062080d7800f2,0x2d4d609011c00973c86394d4c0915,0x41ee6b16a4a0e628464008d241115,0x41ed724830ac02628a732017c1132,0x3e0c1b94b3992168088114d641905,0x41ee6b16a4a0e629062080d8820e2,0x3e0c2b94b391216804830cd582905,0x2d4c6ba0f4a0e3104a6010d4c3105,0x31a73104180dca281e85a46bc3122,0x2dc941c80098501b0ad7a87ec40f0,0x41ee6b16a4a0e629062080da44815,0x826424605356f3b0b071036c4870,0x1c64585007ba0a119ac494cbc4891,0x41ed724a412c23628c801cd8c4c05,0x41ee6b16a4a0e629062080dac806a,0x198919c800ac50438ad7a88049068,0x110d315f0089877006b4a8db4a062,0x41ee6b16a4a0e629062080dbcb022,0x4c32914b73e0d101276203e8b060,0x2965734400bcc764068490dbcb102,0x41ee6b16a4a0e629062080dc8b104]),
(0x9261822102ca0d41e4848c05818fc0,[0x1ac324ee21460,0xce694693a980,0x6d21d2603990,0xce61469029a7,0x1a7639601c0a6],[]),
(0x9419848158058ca9c1f900cc667000,[0x83139ea2b020,0x2253dc430067,0xaf100e91ac24,0x223a54f80cc5,0x2279c8031549,0x1c450c0d12181,0x647290d08182],[]),
(0x9261822102ca0d03e6048c05818fc0,[0xcd624ee20ca0,0x8a10de981820,0x1c5619004a8ed,0x1a6724ec190a0,0x2282d481bc04],[0x1c64585007ba0a118ad624cbc012d])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_8 : OK 16 L17.flatten (d16_1_8.map (fun x => x.1)) := bat_ok (by decide) d16_1_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_9 : List (ℕ × List ℕ × List ℕ) := [
(0x92618209038a1942e6048c15031b89,[0x1c6694090a987,0xcd71d2c090a0,0x1862a4ed791c0,0x1c129d486c006,0x412d2c835e3,0x1c5335403a42c,0xed6196070485,0xae698093a981,0xd21d268398b,0xe07351062c25,0x21be084ad44,0x30021a753963,0x18d380ce5a4a4,0xa1a12f81441,0x6013e0b4a08a,0x6082d4823c22,0x6203e084ad44,0xb3c184409a1,0x2791436412b,0x2050a1a752dc3,0x20509d48689cb,0x78048d4196e,0x4303e0b51109,0x100504432ae0e,0x55190149dcf,0x6203e0b4a08a,0x1a629d2c011c1,0x1af330274aca4,0x2001a08b51c41],[0x41804bca25388b6a02331cb500235,0x41ee6b16a4a0e629062080d8008d2,0x39670bcc350048491a58307dc0cd0,0x2d4c6ba0f4a0e2180c5204d74102d,0x24e640ca0130305a88f6b81981912,0x3e0c29c40090ce6a06b4a8d782892,0x41ee6b16a4a0e629062080d9c28c2,0x250732883815c2081ed5b06b43902,0x8245a92e6400d2bc67320a304231,0x82643c60535693b0b07103ec4870,0x2dc944080098471b0ad7a883448d0,0x110b4bc0709843635507146bc4c50,0x41ee6b16a4a0e629062080db4b102]),
(0x9261822102ca0d43e6848c05018ee0,[0x1a6724ec190a0,0xe971a0d61065,0xcd3b065025c4,0x60428ee818a2,0x10950de270025,0x607160753506,0x6f484aa120c4,0x60440ae0a8e2,0x1276b88c180c5],[0x41ee6b16a4a0e629062080d840325,0x41ed7248132c05628e810cd281115,0x41ed724c30ac02628e8214d341125,0x2d4c6ba0f4a0e310406290d5c3105]),
(0x9261822102ca0d43e4848c05018fc0,[0x1a6724ec010a3,0x8a10de901830,0x18d29d26591c0,0x85635e9380cb,0xcd4b06429c0e,0x41441eb1900a],[0x100880cca0ac474b9856bc834110d]),
(0x9261822102ca0d03e6848c05818ec0,[0x1a648d8e21ca0,0xae3b06d024c8,0x1a62b069391c0,0x1c62b5493806c],[]),
(0x920782010b0ac11a60648c80fa0ec0,[0x20f42d4620ca0,0x8978d8233420,0x8978d823342b,0x68598107a885,0x1af230615a447,0x41635e438c0e,0x806350b0c0e2,0x22031496bdc7],[0x106d31df05158b4b841020570400f,0x3e09638e8328a31016d090194402d]),
(0x9231822120ca8d13c7040e028180f8,[0x4150d104acc0,0x1031400659d41,0x1e3124ca59420,0x604a9ae140a1,0x1407990124045],[]),
(0x920d82092a0ac15860c48c80d81789,[0x6d63882480e1,0x6c3882d225c0,0x18d1b882480e1,0x18d384435a5c0,0x1c34882c51da0,0x243ac6c801a8,0x221a4ec535cf,0x1236082e7a9a0,0x1ac11d23205c0,0x626b00473ce9,0x4c68c093bdc4,0x1c36882902987,0x1ac19d2112dc4,0xd0b2071adc9],[0x358429c225a143780ce82470408c5,0x445399095b5437808e83071820c5,0x297020901024a77b86d6183cc2245,0x3e09638e8328a3101a122c19428c1]),
(0x920782212a0ac15860648c807812e6,[0x18d11d2e00c24,0x224b0cf7100d,0x224818d311ca,0x4c6840923dc7,0xa7260509862,0x653e08090a2,0x1a7639630c002,0x226b0044bcee,0x14d7260511861,0x20b021a729066,0x643adcc815a8,0xe96046e129af,0xed7018281023,0x22230cf3a40d,0x120539e12b043,0x82c1e61914b,0xed201818384b,0x4103dc933144,0x1c0526030b4a2,0x51a9684be0e,0x20802d4539864,0x201248c535e6,0xed6106b14001,0x4130cf3ac2d,0x1e65002241125],[0x48f488cc538656c0083ac9f808c9,0x31af42c62290ea839210184302243,0x41ed715044ace310406628d7022c1,0x3dc85c0e96a886288610301b828c4,0x360a7a0240192e28d671309ec40c9,0x144f4820c53881198eb6a0b504889,0x2dcf2a50c198876c041028b244d04,0x41ee6b16a4a0e629062080db89029,0x48b4a18d741e51a8063883489049,0x701050a3ad847b9a5324604a241]),
(0x920d82092a0ac15860c48c80b81b89,[0x6d63882480e1,0x6c4882e79da0,0x1ac19c0122dc2,0x803ac4c83da8,0x1c360829029a7,0x1c34882c01daa,0x8102c6d31d90,0x41724ec501a3,0x411b1496b9e7,0x417354361127,0x805a1a730a0f,0x1ac19d2e20440,0x1ac19d2122dc2,0x1871b4040ac4e],[0x2d4d609017180483c69394d5c0925,0x41ee6b16a4a0e3204a6008d281125,0x41ee6b16a4a0e530c41010d341921,0x29702090101ca97b86d6183b82245,0x3e09638e8090c3501a22ac1c02851]),
(0x920782212a0ac15860648c80980ee6,[0x18d11d2e20c20,0x4c684093bdc4,0x4103dc943144,0x1a70388183043,0x1a76396314001,0x4161de47200d,0x416b00473ce9,0x9729822bc23,0x1ed3b0415a483,0x1820b5e071127,0x853e06090a2,0x1a76106b14001,0x1ae381811a450,0x1028d0b51cce,0xa6029704a06f,0xc02a9704a06f,0x62c1e859143,0xa2a50f708c3,0x113dac52488,0x83839672b1a6,0x1e03212a208ab,0x7835041896e,0x1e70a18452c45,0x5329681c1e9,0x45a1a778a06,0x823e0612961,0x61735453c12c],[0x2dcf41c82199256c141030c4402c3,0x41ee6b16a4a0e629061008d941924,0x41ee6b16a4a0e629061008d981c28,0x41ee6b16a4a0e629062080da020d1,0x1c50190c562da97b9410203dc2243,0xc0a3998d825cf0ad042886cc3111,0x41ee6b16a4a0e629062080da84829,0x41ee6b16a4a0e629062080dc09029,0x186f09dcb5004d2c0884b07d4a0c1,0x12f104ca2a16c839a321c5f0a241]),
(0x920d82092a0ac15860c48c80b81789,[0x1ac384435a5c0,0x1c30a4ed50980,0x6e688293a980,0x4168e0e628e9,0x18d19c0112dc4,0x1c360449029a7,0x221a4ed53980,0x1ae3844c82460,0x803ac4c83da8,0x27a48c3346a,0xec1b5e40ac4e],[0xccf2910c539276c04102c9dc00ce,0x41ee6b16a4a0e629062080d8c02c6,0x41ee6b16a4a0e629062080d90102e,0x41ed7248160c075a8c51201a01126,0x2d4d6188048c2f41dc51401c81922,0x6b104a8638e44a8d07b4bb820c6,0x31af4186500522838eb5103b02246,0x41ed71504608035a8c9384d7c22c2,0x6b384a8638444a8d07b4bc428c2,0x20e96b16a2904f181c60c01bc2922,0x41ed708c1620045a869394d083122]),
(0x920d80092a0ac15860c48c80b89b89,[0x1836a4e203dc1,0x6d63882480e1,0x6c6b88708049,0x18219d2e781a4,0x62724ec53da0,0x1e03212a208ab,0x6261d2e7a9a4,0x1a7232001b962,0x6d6388748041,0x1ed230033a44b,0x1cf4804c29c6a,0x855a18f308f0,0x2005a0263a8a4],[0x360a7a0240192e28ce262c9ec402e,0x1c6a205006bd8b32450714424420e,0x41a8031c9798811954b3889e8482a,0x360a78c26020ae3a44462c9b8482c,0x41ee6b16a4a0e629062080db04924]),
(0x920d82092a0ac15860c41c80d81789,[0x1a361d21201c2,0x18d18829201c7,0x6e4882d51d80,0x1833882d225c0,0x813b51060163,0x6c3b40e12424,0x1ae3844c02470,0x1ac70c0209127,0x6c688093bdc4,0xec1b40122dc2,0x1ac70ce249001],[0x2d4d111010246f3b0b071836c024e,0x358429c225a143780ce82471408cc,0x82431d8d80dc8780aa5a4714182a,0x50d2914b73e093b04301836c904a]),
(0x9219828120ca8d59c7840f0181801e,[0xae219a754060,0x1e55184818024,0x1c419d2d28186,0x8e19d46600ad,0x41541e82acc0,0x8371d2c301a5],[]),
(0x920d82092a0ac15860c41c80b81b89,[0x1c34882d51d80,0x18d19c0112dc4,0x1ae09d2300990,0x18d19d2e20440,0x411b88c51da9,0x12403da33098a,0x8013cec52c68,0x1c438a001a9ac,0x1836880923dc7,0x1a360829381c4,0x3731490bc47,0xe622c6c405b0,0x1f02212a59446],[0x2d4d1110103c693b0b07183ec024e,0x48f488cc538656c10702ca0008ca,0x50d2914b73e093b0430183ec904a]),
(0x920782010b0ac11660640c41780fc0,[0x41191ea3a40d,0x1cf0298512501,0x20f32d4821460,0x7022d466a007,0x223b5c022583],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_9 : OK 16 L17.flatten (d16_1_9.map (fun x => x.1)) := bat_ok (by decide) d16_1_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_10 : List (ℕ × List ℕ × List ℕ) := [
(0xfc10c3998219fc000e071830c61f8,[0x430b127800ce,0xe9320435802a,0x223a583538c8,0x624040e34127,0x623040c4c0e8,0x4160c8e3a206,0x4130dec4c0e8,0x2270c8c41a09,0x2240dae34127],[]),
(0x920d82090a0ac11460c41c01b81b81,[0x1a360447491c0,0x1a311d2e00584,0x8e180e1541a9,0x20c3802e415ab],[]),
(0x920d82012a0ac15460c40c80b89b89,[0x1f032961400a4,0x1cf1a98111520,0x1236044e7a9a0,0x14b299e881001,0x1ee0b149388a3,0x697044c53da0,0x6e608293a9a0],[0x2dc941d86835e520c41028c14420d,0x1028324a078dd0634eb5083a44305]),
(0x9239820124ca8d51c5850e0181c01e,[0x8c195cd7a4e0,0x18d224e502c6e,0x127695c45806c,0x4143e0a580c5,0x6471d2d31580,0x1ac21d2502c6e],[]),
(0x9261824120ca0d41e6048c05838fc0,[0x1ac31c6402dc5,0xce6946902987,0x1c4634033c126,0x1ae61c64040c5,0xcc7146903da7],[]),
(0x920d82092a0ac148e0c48c80d81789,[0x1a311d2e20580,0x1836880923dc7,0x1c3124ed50580,0xed2320013963,0xe91b9e26b141,0x4c20ccf3a40d,0x1aa7260511823,0xa03212a805eb,0x4c68c0923dc7,0x20802d4521827,0x623e0861562,0x16b970494e3,0x6c688044bcee,0x20b021a729026,0x807b10b11cc3,0x10082d4523c26,0xc31248c53dae,0x1af60d6710489,0x50c12a419cb,0x1ae380620a590,0x14d1b8874c041,0x1400946943dd0,0xb441e6390a1,0x4048ccf6914c,0x10b041e609487],[0xccf2910c539276c04102c9d000ce,0x41ee6b16a4a0e629062080dc402c6,0x41ee6b16a4a0e629062080dd01d10,0xd4e2b1a703c815c10911867c1d20,0x31af394230110a8396648840c2246,0x41ee6b16a4a0e62904100cda8408e,0x41a8031c9798811954b11c9e840ca,0x360a78c26020ae3a4825b09b840cc,0x41ee6b16a4a0e629062080ddc902a,0x48b4a18d741e51a8c700834c904a,0x2f4acc81a882838ac69c6b4a242,0x2f2ad48198828392c69c69cb042]),
(0x920d82012a0a455460c40c80d81789,[0x18a1bdc909440,0x1f0414860814b,0x1ee4844a28c0c,0x14b41486081f0,0x1271b9ea6082d,0xd130874ac6e,0x803b51011963],[0x3e0c2b94b020c3204ed124d304285,0x31aa49d06795d01904102c72c4305]),
(0x920782012a0a515460640cc0781ec0,[0x20f4296520cc0,0x4163467011c9,0x221b14f3a40e],[]),
(0x92618241218a194366041c15031789,[0x1cd3948c024c1,0x1862a4ed791c0,0x18d71c042acc1,0x1cc39486025a1,0x1cd61c01240a6,0xce4948c01daa,0x18d71827480a4,0x81580ed1b990,0xce224ec015aa,0x13acac83da8,0x1ac71d240acc5,0x85638c04a8ed,0xa4735463812c,0x18a390af72426,0x1cd61d240c0c5],[0x2984185002b5627c12e31c8e4086a,0x41ee6b16a290493046801c1c0106a,0x41ee6b16a4a0e3104a6010d48190c,0x2d43110c161db02812f7203b82268,0x41ee6b16a3102549c4800cd40290c,0x2d4c6ba0f4a0e3104a6010d68310c]),
(0x92618211230a314666042c2604b2c6,[0x1cd31c2204185,0x4d61c2e5c0c0,0xce614293a9a0,0x18e698050a4e2,0xc96142e029af,0xe1609cd5c0c8,0x126731406bc25,0x10482d430bc02,0x14998e509af,0x1267142c03daa,0x4d604ee240cb,0x277350262e06,0x1045c1e30a802,0x4d704ec82cc4],[0x41e84942271da462c6a0185301d01,0x3125719a80a81012de419cbcc280b,0x41ee6b16a4a0e629062080dcc2909,0x4454a20f71da462c6a018530b101]),
(0x920782212a0ac15a60e48c80780ee0,[0x41624ee00daf,0x1a209d2e2006c,0x2e10d8d51d20,0x4170d87491aa,0x1a111d2e23060,0x1826840923dc7,0x2261d2d00dc4,0x1a23b06e22420,0x35391011ca9,0xed2320013961,0x6f5250609402],[0x2dcf2a50c118876c14100c9d400c7,0x41ee6b16a4a0e320406288d2c1125,0x31ae3a909008cf1c1652046f420c5]),
(0x92618211230a314666042c2424b2c6,[0xce694293a980,0x1a2604ee5c0c0,0x126704ac03daa,0x18d31c222adc0,0xcc714293bda0,0x18d71c222acc0,0x1135cc5a4d0,0xa16240e7a9a6,0x1262b9ea6040d,0x276080e6c0cb,0x4d3b20b3040e,0x1a23b97060406,0x1266142e7a9a0,0x54998e51daf],[0x31a849c22594067406a7903f81d01,0x35873204150dc9040ab7903f82223,0x3dc85c0e9004666a84523017c280b,0x39f032127289ab1a82023017c2909,0x82831dac50dc9040ab7903f84823,0x4474a18d594067406a7903f8b101]),
(0x92618211230a314666042c2226b685,[0xae698293a980,0xa96182e7a9a0,0x262b1496b9e7,0xc17258553da0,0x125704cc53da0,0x1c561829029a7,0x18d714470acc9,0x14f48cc0220a1,0xac6982903dc7,0x1250bdac1980a,0x1cd614474c0c1,0x3791414412b,0x1cd61c20140a6,0xc1625c57a9a0,0x2a180a9839e4,0x125604ce7a9a3,0x1cc69447480c1,0x8353e084ac01,0x647a9680c009],[0x14c1680875a20a7b84c1a460c1115,0x312e081421aca683d0d390a681909,0x20662144a7a5c76416d0044682311,0x1060404a24b0ee83d4d5989382909,0x28400b9891aca683d0d390a683109,0x945219037a5c76416d0044684911]),
(0x920782212a0ac14a60e48c80781ee0,[0x223b06e025a4,0x4e0b54960067,0x1c208d8d524e0,0x1c208d8d500e9,0x4169d2e00d84,0x224b06e79da0,0x1cd19d2183040,0x221b8874b1aa,0x2269d2e2286c,0x411a4ed031ca,0xed232000b962,0x4e48d8d51c20,0x6e526000b4a2,0x4d09d2e2006c,0x1a261d2120dc0,0x411b9e93b14d],[0x10ae69d6a1bd8640921040d1000c7,0x2d4d614604902f41c4e3401c41921,0x2d4c6a5072904f1802e3401c42921,0x2d44688ec825cf298610203683910,0x41ee6b16a498e440861014d103920,0x2d4d240a61246f3b1c10203683d00]),
(0xfc10c3b98219cc000e071830c61f8,[0x6209dc93010c,0x12c31c435802a,0x434840e3c106,0x16a3818f414c9,0x623840c440c9,0xc71a58102848,0x10930023538eb],[0x1d0f63420290ce82963124414082b]),
(0xfc10c3b98079ccc00e070000c61f8,[0x4309dc93010c,0x433840c440c9,0x659d2878d4c],[0x1d0f83420291c6624625a841401a9]),
(0x92618211230a314666041c2606168d,[0x1ac39825125c0,0xae324ed50580,0x185704c903da7,0x1ae61825024e2,0x18e31d25005a2,0x185324ee005af,0x1ae09d2501990,0x1ae3982c024a2,0x262a4ed7b1c3,0xed0b20b70805,0x205c187439a3,0x1ac71d2112ca6,0x1cd61d21140a6],[0x2126394225b54e20de083071408d1,0x445399095b54e20de083070420d1,0x1d0e625f0028c2690612ac17828c1,0x182410d6a61da5825ee0203cc4851]),
(0x92618211230a314666003c2604b2c6,[0x1ae604e24c0c0,0xe112ccc801a8,0xce69d2502982,0x1cc6980511d21,0x4d704ec82cc0,0xcc0b9e969402,0x2c335e072d22,0x2012ccc83da8,0x186714293bda0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_10 : OK 16 L17.flatten (d16_1_10.map (fun x => x.1)) := bat_ok (by decide) d16_1_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_11 : List (ℕ × List ℕ × List ℕ) := [
(0x92618211230a314666041c2226168d,[0x1ae09d2501990,0x185484cd79dc0,0x1ac31d2e104a0,0x185704c93bda0,0x1cd61c01140a6,0x18d384c5025cb,0x1a7639622c0c1,0x1ae61d2510026,0x1ae61829100a7,0x6023e0b4850a,0xe082dc1131a8],[0x21303a9cf5b1a30148230428800f0,0x41ee6b16a4a0e629062080dd402f0,0x358429c225a14673c700246fc08e2,0x3967124cc50468795b0010a1008f0,0x41ee6b16a4a0e629062080dd8182a,0x182e10ca4620096bd6a3c0d081928,0x198911dcb50468795b0010a0420f0,0x35820a4a05116879a0e19c3402270,0x180d1b1f00a04772ca44a8d90282a,0x2d4c6ba0f2904649c600a01bc2928,0x10067360f2a029628623acd183128,0x21303a9cf5b1a30148230428c40f0,0x182410d6a61da5825ee0203c84870,0x2d4c6ba0f1142919900390d8c48e0]),
(0x92618211230a314666003c2426b2c4,[0x1866942903dc7,0xc97142c53da0,0x1ae09a0249c0c,0x1ae61c222c0c0,0x1c661d25129a0,0xa6624ee7a9a0,0x4d71c2c02cd0,0xe11320b301ae,0x1a23b20b70406,0x76b96234185],[0x358429c2273c065a0705246dc082b,0x8262152880dc753dab0306dc1905,0x447291ac73c065a0705246c8202b,0x1d0e625f00880d328642ac198280b,0x41ee6b16a20c29288e60201982905,0x198349c05091e8539a282c7e02909,0x31a4184e0819c253d0b2a46b83105,0x18244260f62c0571c6a6884f04823,0x4874a18d00d66740af5083e8b101]),
(0x92318301218a195367041c130305a9,[0x1c56902730189,0x1a5730c4024e1,0xa4624ee799a0,0x1ae29d24600c1,0x1c5235463812c,0x1e65250220065,0x1247140c53da6,0x1a53b0c40a5c0,0x1a77320122c05,0xae3b0c40a5a0,0x1e6508a442403,0x19009c687196d,0x1cd29d260c08c],[0x3967124cc5046043cad810a4800f8,0x41ee6a507290413306b0281cc106a,0x2dc878db01114938406614c1c1134,0x198911dcb5046043cad810a0020e8,0x445399095b540239e38306f420f0,0x41ee6b16a4a0e329841010d8422b0,0x2dc878db01114938406614c183124]),
(0x92618211230a314666003c2226b684,[0x1856982903dc7,0xce61d25029a2,0xae6a4e60a980,0x1c63b5451240c,0xe16b20b2804e,0x264b1cd008af,0x1257182c03daa,0xe0140ce429ab,0x1ac714470acc9,0x18d388ae004cb,0x6f010a94054b,0xa6731406bce9,0x1cd3144c004e9,0x1ae614474c0c1,0xc5624ee7a9a0],[0xc90519cf0940b121876a4254280b,0x41ee6b16a4a0e629062080de02909,0x41ee6b16a4a0e629062080de43109,0x4454a20f71da462c6a018548b101]),
(0x92618211230a314666001c2226b685,[0xae6a4e60a980,0xac698293bdc0,0x1ac71829100a7,0x18a339e510127,0x1a7639622c006,0x14d71a0748045,0x1ac71c2012ca6,0x8303e084a961,0x1601418d404e4,0x18e69829100a7,0xe23390a6c00c,0x16a410e278203,0x18d71447480c1,0x26731426bce5,0x1cd614474c0c1],[0x2dc5209a1831e919c0a4189580274,0x41ee6b16a4a0e629062004de802f0,0x41ee6b16a4a0e629062080dec222a,0x2502094e0819e45b9aa1b007c2322,0x24070898d53d103148372c69c4270]),
(0x920782212a0ac11a60e48c80f80ee0,[0x41624ee78da0,0x1ae19d2203030,0x2248d8d51dc0,0x416b88c180e9,0x4170d8d490ea,0x2269d23629c4,0x4d61d2120dc0,0x6a7260509802,0x4169d2e20d80,0x417240a6bc6c,0x2261d2d20dc0,0x4161d2e20da8,0x223b06d225cf,0x1a23846e62404],[0x2dc4781b049d41430a21989e01125,0x2dcf2250c004a76c1421989e028c1,0x2d44688ec825cf298610203d03910,0x2d4d240a613c693b1c10203d03d00]),
(0x92618211230a314666003c2026b6c4,[0x1c669d2512980,0xa6624ee029af,0x1a271c3032c0c,0x4d61c2b3400e,0x1a2732013ac06,0x1c669d251280c,0x1c661d25129a0,0x18d33962284e9,0x323e084ad41,0xe0688a68218b,0x8303e0b52029,0x801be084a961,0x37a82444125,0x1001a97029c8f,0x180684c95bdc2,0x1cd33009104a7,0xe62b9006894c,0xe60144c439aa,0x1620418d21c28,0x400c18e21dab,0xc0731454bced,0x1ac7182038925,0x1287a96431c65,0x19012dcd404e4,0x1450186f72507,0x6403e080ad49,0x6403e084a961,0x8d732014ac46,0x2822d4f11c70,0x4082dcd404e4,0x1022d4809c62,0x54986f6214e],[0x41ee6b16a4a0e629062004dd402aa,0x41ee6b16a4a0e629062080de802e2,0x3e05334880898e38d69028d9c0c54,0x38a112c0c20d2a79db04189180cd0,0x41ee6b16a4a0e629062080df01454,0x8262152880dc753dab0306cc1914,0x3e0563488088ce38d69028d881c14,0x41ee6b16a4a0e629062080df4222a,0x1d305a1ee098026a8a41b01bc280b,0x1da94316080dc42bc265085f42905,0x41ee6b16a4a0e629062080df82909,0x39f032d8a11428190ed0241982914,0x25a20ad8079dc42c0685186003105,0x31a209ca0811c653d0b1a46b43114,0x39ea3c1095b1a30148209828c40aa,0x41ee6b16a4a0e629062080dfc482a,0x10074256e09843815af5307ec48a2,0x41ee6b16a4a0e629062080e009054,0x39633a1867b60911481028844a250,0x462b9044aced60de1540db4b014,0x4c32914b73e026a4ec0203f8b050,0x396312481030e8795b0328c0cb101]),
(0x920d82412c0ac15461c41c10d81789,[0x1cd1b0820a4e0,0x1c21918d01d2a,0x1cd3918382440,0x624b08e01daf,0x62724ec23daa,0x1cd19d2464041,0x4e1a4ed50184,0x1c33b0820a5a0,0x6e224ed0304a,0xee1b54464041,0x1c3124ed2058a,0x43724ed50184,0x12270c0a6bc8c,0x1a361d22091c0,0x1ee1944943141,0x1c268c0922987,0x1a7732011ac02,0x49191ea6980e,0x1a3138074848c],[0x10ae69d6a1bd8832441040d0c00ce,0x31a9438875c14013ca61843b4106a,0x296428c2673e074804d62036c144a,0x41ed725002902351ccc12cd1c1914,0x2d42680ec825c178c8532036c1922,0x358533c0350964839283843b41d02,0x445399095b5437808e8306fc20c5,0x3e0661c620a8a8225ae02cd1c20ca,0x3e0660460128a8225cd3ac1c420cc,0x41ec5b889320a75344100c4c82205,0x3e0c19d00098455a5ae228d8c2215,0x41ed724a412c2831d83028d8c2285,0xcc57a9b00a00e3a4825b09dc228c,0x8247007053d68698a74b06fc2314,0x1864125cb01c2d428af8309dc2815,0x41ee6a50729043504cc02c1c42914,0x41ee6b16a498e820c41014d0c3910]),
(0x9261824120ca0d4266048c45018ee6,[0x1a63948e1a580,0x1c64948c01daa,0x1ae21d2c814c0,0x180225616bc46,0x18a4bdc6080a2,0xa01a9a67a5c8,0x603c0ae5a9a8,0x20c22dc70a1a2,0x780c8e419ab,0xa61b9ea6a407,0xa05190349dee,0x267314923ca7,0xe06c0a3221cb],[0x296e331f03a12d09443010d180869,0x41ee6b16a2a02649c43010d181911,0x31a84aca3741e6389410103dc1c50,0x1d0e625f0090cd1140352c1bc2849,0x41ee6a5072904c3040352c1bc2911,0xca832dac140e97b9410103dc4870,0x3443399ca7b2044a0a102c7b04c50]),
(0x920782412c0a515461640c40781ee0,[0x22539e34b004,0x227308d18127,0x1c20a4ed2018a,0x1c20b54960087,0x417346748184,0x41724ed50184,0x1c20b089181a7,0x411b14f3a40e,0x1cd21d2283020],[0x41ec5b889320a75344100c4dc2207,0x3dd0018826956c40c2a3a428c2215,0x41ee6b16a4a0e218026290d7c2285]),
(0x9039830124ca0d51e5850d0181c01e,[0x1ae224e664060,0x6e2198d024ea,0x833b0ce2a5a0,0x127238cd64060,0x8369d26601c5,0x1a41b8ac300e9],[0x1c232885831eb184ed4240801125]),
(0x92618211230a3142e6042c2606168d,[0x811be0b50109,0x1266148f7280d,0x1cd31d2510580,0x1250a9ae79803,0xb410e21b20f,0x45639e9684c7,0x1260314f7148d,0x811be0850169,0x127315ae7858a,0x2c680a95bdc7,0xae324ed50580,0x1203148f70d8a,0x807a9634c106],[0x358429c2273c065a0704a86dc02d1,0x94e3012c6a2012bd6321ca681115,0x3e0c3394b10cad39109004de41415,0x31a849c22741e65946a0103481451,0x296e131f00186d39509204d481505,0x198911dcb50468795b00109f820d1,0x358629c20509687920e48c3902251,0x38e04358b83c8a304651244e82291,0x409399ac509687920e28c3804051,0x358429c2273c065a0704a86c840d1,0x30c838dcb7b609114810287e44451,0x296e131f00186d39509204d689105,0x39633a20d6182f500822a4c18a301,0x254a20f71da462c4a198500b101])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_11 : OK 16 L17.flatten (d16_1_11.map (fun x => x.1)) := bat_ok (by decide) d16_1_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_12 : List (ℕ × List ℕ × List ℕ) := [
(0x92618211230a3102e6042c2226168d,[0xcb621a72004f,0x1812b5e03ad2e,0x14c3250473c05,0xed7083062c06,0xa90a9ae79803,0xc12b9ea68127,0x1ae394460a580,0x20c11c887016d,0x1c0698293a8a2],[0x35870a8c85804970caf24071c08f0,0x653858941a0d73c8252c7a0182a,0x18eb6b1c97808a40465140c001928,0x41aa41001615237b84b31c8b0282a,0x2a5b4c77b88c40c454c0c482928,0x182410d6a61da5825ee0203a84870]),
(0x92618211230a3104e6042c2424b2c6,[0xc97142a63c0d,0x181699604bc4e,0x1a271c3062c06,0x20c11c8b68d0e,0x187014461b5c8,0x18a2a503701e6,0xe168926591d0,0x14a9ae240cf,0x12053dc6204a3,0xc3956833c6d,0x1e01a96428509],[0x358429c225a14673c700246cc08e2,0xa8385cb518497b4901b082008f0,0x2dc8484a0811e7134ca1b08201854,0x82431d8d80dc553d0b0246cc1914,0x3e0c2b94b088cd38d09010d881d04,0xc05530e62402b689c87a47cc2854,0x1d305a1ee6a866090a203019828c2,0x18e55b003439aa08a047a47cc28d0,0x39f0321271142b1914d0301982914,0x2d4c6ba0f4a0e530c41010d8848a2]),
(0x92618211230a3144e6242c2604b286,[0xa66b02903dc7,0x2c335e9100ae,0xc54b9ea6802c,0xae324ed0818a,0x181335e512d2e,0xa953dc603023,0x1ae314470c189,0xce6940962827,0x6153e0848085,0x76b20b30c4e],[0x360f500a310588399cb4909e82291,0x360f500a310588399cb4909ec22a1,0x1dcd5016c28cc8205f04884e83109,0xa2831ee52d21218e36a0424b101]),
(0x33c10c3c98001d03ccf801830c61f8,[0x430a547400ce,0x4309dc950106,0x2248d6e3c106,0x624840e34107,0x623840a4c0c8,0x1804b5cb39506,0x1af6008532967,0x2230d893b90a,0x4148da6428ee,0x42bdcb5418d,0x18b68085439e9,0xa47816c839aa,0x8624c770dab,0x85581ed72990],[]),
(0x92618211230a3106e6242c2626b285,[0x12a0bdc6180a4,0x1a673029100a7,0x292986f7114d,0x254986a681ee,0xc5730293bda0,0x1212a9ae180cf,0xc50a4ed7b1ca,0x12151483701e6,0x1250986f6b14e,0xa6724ec081aa,0xce4944d09d8a,0x254a9ae7c0c3,0x1cd33029380a2,0x6453e084ac01,0xed708ac02cd0,0x1cd61446004e9,0x1260940f7314d,0xe26b20b3200e,0x1414bdc6200a3,0x1212a9a6781c3,0x1c62b5413892c,0x47601ae5c0c8,0x8303e084a961,0x292a9ae790c3],[0x545219037a5c76416d10046c4930]),
(0x92618211230a3106e4242c2426b2c4,[0x254a9ae1c0cf,0x1a7708ac82cc0,0xa26350b700e6,0x12a0bdc619404,0x18d714474acc0,0xe26b20b72006,0x254a9ae180cf,0xce6b0202a447,0xe3354164122,0xa23b1c6581a8,0x1c663402484e5,0x8353e084ac01,0x6053e044ad01,0x1ee4a9850a0c3,0x64781414412b,0xcd63802484e5],[0x38a112c0c20d2a79db032091802f0,0x39a111807625457ad1019028408f0,0x3001590c379dc22c1a852461c1914,0x1dc520901825ed1ac06628b402254,0x39613a404518487b4b060c7dc22d0,0x39a142c0561c4a7a4d01902b828d0,0x41ee6a50720c2c2894602c18c2914,0x25a419820809cc3bca852c6243114]),
(0x92618211230a154666042c2606168d,[0x18e31d25105a0,0x241a97078109,0x1c5324ec005aa,0xac324ee785a0,0xc12a4ee5098f,0x1a1381c58258b,0x6153e084ac05,0xb221a279e03,0x1272982a6b9ec,0x247a9684c003,0x14048483741e5,0x23b50b3120e,0xa97a98103866,0x45c1e36a902,0x1a7708ac82cc0,0x1a7608ae5c0c0],[0x31a849c22741e65946a0103500c51,0x358732420509687920e28c37c2251,0x3dcb4414c69c66090a202419428c1,0x40931dac509687920e28c37c4851,0x41a838dcb6182f500822a4c1c4d01,0x3e0c3394b10d2d0810521cdcc8451,0x4474a18d741e65946a010350a051,0x39633a20d6182f500822a4c1ca301]),
(0x92318301218a191367041c170305a9,[0x1ae3998502490,0xa4624ee799a0,0xa97100a63ccd,0x1c53b0c40a5a0,0xee2b54664081,0xae224ed3058a,0x12a219e270c05,0xe16b20b72005,0x1c523549380cc,0xae23407484cc,0xcf5250323045,0x8e2b549380cc,0x1257106a6bccc,0xae61d2d09888,0xa10c8943cd0,0xc384855bda8],[0x3967124cc5046043cad810a0808d8,0x102538c962db0091e329c40c106a,0x2dc8781b01954938826610a0c1134,0x296428c2673e00135276203ec1468,0x2d42680ec825c3215e13203ec190a,0x2001240656bd8e1296649c40c1d08,0x3967124cc5046043cad810a0c28c8,0x2dc8781b01954938826610a083124]),
(0x92078301260a511c64640c446c10f8,[0x41624ed799c0,0x411b9ea62407,0x1cd3998282420,0x1227040c53da6,0x22731436bc07,0x2e308aa68d27,0x2c709036bce9],[0x39aa4ac87821ec3144100c4e02207]),
(0x92618211230a1542e6042c2606168d,[0x1257182a63c0d,0x241be0b4810a,0xe412ccc801a8,0x1a7639622c006,0x8e335401412c,0x14118125839e8,0xae024ed51981,0xa44bdac180ca,0x10404471b96a,0x1ac700472acc9,0xce60125129a7,0x2453e084ac03,0x18d71809390a2,0x2303e084a965,0xd63962340e5,0x8082d486bc62,0xed1018e594d0,0x61029682be09,0x92bdc61a981],[0x41ee6b16a4a0e629062004dd802aa,0x653858941a0d73c825a87a008aa,0x8d499f010d8e0a90559cd18150c,0x25cb530e628d0d2040f808c00190c,0x82431d8d80dca2a1e04ac718422a,0x20a61422399644386d4bc9f848a8,0x10d325f010d8e0a88559cd1c4d08,0x10ae48c2652da203d0c81cd08910c]),
(0x92318301218a195347041e030305a9,[0xad3902e02586,0x24639e9680a7,0x1cd2b0c4480e1,0xee2b40124186,0x1c53902c025a6,0xe90b58e590a0,0x244958d51dcf,0x1cd21d2c304a0,0x1cd29d2124186],[0x2dc8488cc815ea3802d1907c41115,0x30c8389cb1b40a4bc258107c02115,0x2dc8488cc815ea3802d1907c03105]),
(0x9231830120ca0d51c7044e028190f8,[0xc3040ae11da1,0x832a4ec035cf,0x1a53906c025c6,0x18d4b96329c04,0xae3906d02586,0x8e694064a8ec,0x12760c8e5940d],[0x29c42880d81deb1a12c0987ac1115,0x3403089ca49d0b23e0c2987a82115,0x29c32080d81deb0a12c2987a83105]),
(0x92618211230a2544e6242c26063286,[0x185698693bc0e,0x1c661d25105a0,0xae324ed50181,0x1c62a4ec509a1,0x2c31447481cf,0xa953dc603023,0xc5724ec53da1,0x1262b9ea6802c,0x2d71a0728049,0xa97180c0bdaa,0x1267140c0bdaa,0x88041ea1046b,0x1a7008a68398b,0xed608ae5c0c0],[0x3967124cc50468795b0010a2400f1,0x198911dcb50468795b00109f420d1,0x41a043c655b8ea618222249ec2291,0x4c32914b73e026a4ec02034ca051,0x3e0c2b94b004cd3890920cd84a301]),
(0x92618211230a1542e6242c2606328d,[0xa60b9e93b140,0xc5624ee005af,0x1262b9ea6802c,0xae324ed0818a,0xc54b9e161d4d,0x1250bdc61b140,0x1c661d25105a0,0xce4944c09daa,0x125718616bd4c,0xa953dc61b020,0x6a784884c005,0x4d3b20b3100e,0x1c769a0060445,0x25c18d43887,0x6a0be0829009,0x4d61c8b3400e,0x34102a5a60f,0x1492986f7102d,0x482d4313d0d,0x1ae33149390a2,0x10410eb1b44a,0xae3342a3c12c,0x12a285ae1c0cf],[0x2d8a0046428a0d4bdc74184ec1914,0x3e052204050d896acee0984ec2223,0x41ee6b16a4a0e629062080e244928,0x10e95050d72de534043600e24a051,0x440292034a0ee5b5ea6186fca308,0x34e91b1050404b7054f2186fcb108]),
(0x92618211230a0540e6242c2606328e,[0x1262b9e16014d,0x14c49483701e6,0xa6724ec081aa,0xa953dc61b020,0xa64b9e16814c,0x1a171d25100d0,0x47040ce4342b,0x1257182a63c0d,0x1c069cc580582],[0x82a2160068d0c5b8c77a49f81928,0x82b2160068d0a619c979ca7c3908])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_12 : OK 16 L17.flatten (d16_1_12.map (fun x => x.1)) := bat_ok (by decide) d16_1_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_13 : List (ℕ × List ℕ × List ℕ) := [
(0x92318301218a155347040e030305a9,[0x221a97078109,0x242b9e93814c,0x207acac19d28,0xae21d2c305a0,0x1aa71200488c5,0x16a7844304128,0x14b1be0848820,0x103141eb3040a],[0x2dcf2a50c1988a105a7040b282305,0x30c74256e835e0188a40a8a0c4311,0x41ee6b16a4a0e629062080e04a301]),
(0x92618211230a2544e6242c2604b286,[0x1262b9e16014d,0x662b9e96b147,0xce61440684e9,0x1c5324ed50181,0xc5724ec0bdaa,0x18d31d2500dc2,0x61510af80128,0x12553dc61b020,0x10409415b887,0x1ea484642a006,0x2353e0848085,0xa64b9ea6002d,0xce69440484ec,0x1253298d78dc1,0x1c62a4ed50181],[]),
(0x92618211230a1542c6242c3606328c,[0x1c66944748580,0xce694474858a,0x1a261c8b3400e,0x1c7688a680580,0x1ac71d2012ca6,0xa67242a63c0d,0x1c7308ad04181,0x12023dac51563,0x1cf2a989090c3,0x3429640a60f,0x1c661440484ed,0xe97342262cc5,0x57a9861b921,0x8082d431250d,0x18d31d2072ca2,0xf1a9642a501,0x4d0320b71c86,0xa07192c0bdaa,0x10020c507856a,0x14303e0829029,0x80c1e312d47,0x4d3b20b3100e,0x37a9642a121,0x12c680a623dcb,0xcb610e24a1af,0x202a8ee1c0cf,0x7140ce5b428,0x37a9642c121,0x47040ce5b428,0x14f00cc542424,0x1008048a3bc62,0x1e0190a94314b,0x805a503629ed,0x1ac481c6588a4,0x1ac480ce588a4,0x20671447505a9],[0x296313408215cc39a090bcd740c54,0x3e0c3394b10cad39109004df41454,0x3e0c3394b10cad39109004dec1514,0x29673100173e056a04c1a43401c50,0x41ee6b16a4a0e629062080e102055,0x8a4081aa49d637b8d0430de82223,0x41ee6b16a4a0e629062080e14222a,0x39f0321271142b1914d0301942914,0x31a73104180dc553d0b0246f83114,0x3e066356138c8e10109514e144454,0x30c838c24835e24b8a05a8a80482a,0x2d4c6ba0f4a0e530c41010dc848a2,0x20857360f4acec30c41028dc848e0,0x1cca635c90888b2c0607a07b84c50,0x296e331f010cad39109004dfc9054,0x41e76b008215c312cc1524d8ca308,0x20ac1a5a70404b7054f3106fcb00a,0x110d615f0088ce38d69028da4b014,0xa220d4b73e016a0cc3a43b4b050,0x296e2b1f0088cd38d09010da4b104,0x20ac1a5a70404b7054f3106f8b108]),
(0xb00f0e018e18e31c00e073f7ff8000,[0xc5790625802a,0xaf218435002b,0x411bc86628ad,0x236088f698ae,0x2278ca66008d,0xa623e0b10141,0x437840d2b984,0x61788a4638cd,0x1ac71c624bc28,0xa6790225c06a,0x16a81cc543c89,0x1e43056a19ca2,0x1e1191ac31c45],[0x41ee4a0e6291ac18961028e08005b,0x41ee4a0e629143130205b4e084049,0x41ee4a0e669483130205a8e1840c9,0x41ee4a1aa1040520ce662c08c4239,0x3e0c7354941cc520c4102c0e04638,0x39f06a92810407330a41ac08c480f,0x316a6bd27104062b8834401384a09,0x320f525cd41cc2080a41ac0e05807]),
(0x71e1c78e3c1fc3f8fe7070e000000,[0x62090c7500a9,0x4408d4928106,0x41191692a906,0x8140cc249caa,0xe5099cf24043,0x1481256c23423,0x22220e553869,0x221954832c87,0x22191c6514e9,0xa611d6e24023,0x1280a9cb23043],[0x18a44a0eb541ac70c4103c090009f,0x14836b2020816a7a507338e0c0413,0x14836b1c2081eb51cc9440e0c0433,0x1483525e839841039ac5c00e00783,0x292f2906208107339ac5c00e02073,0x35902906b53c4102507338e0c2083,0x358e2906f5a84101cc9440e0c2183,0x35905a9e520c4102507338e1c2403,0x3170525e208107718a41b4e202413,0x292f62e083b841018a41b4e202483]),
(0x6180f800ce001c7c1f0c7c70001df8,[0xa6235e8500e9,0x1c208d07581ec,0x20d52406610ab,0x4170d0f600eb,0x866950753c09],[0x1e0f7358942d4520c4101812c30c0,0x298d5948100c4733dc9440114c00b]),
(0x40cfc30006061cc38fe7f78f000000,[0x4309de53008e,0x430b8a7480c8,0xc7205ac138a3,0x433840e2a4c4,0x622040f320a7,0x2278d4823925],[]),
(0x92618211214a3142e6042c2606328d,[0xcd61d25005c2,0x2453e084ac60,0xc5724ed50580,0x2c2b5e032d27,0x92bdcc190ca,0x811a9684be00,0x259c906b90c,0x2a00cc5425f0,0x1ea48cc1020a4,0x200410e21b96a,0x18d700e22acc9,0x1a671d2228580,0xe0140cd585c8,0x247a9684c003,0xb410e27b203,0x1c06b202490e5],[0x3125719a80a81012de438cbcc0055,0x3e0c3394b10cad39109004dcc00d1,0x3dc85c0e9004666a84561017c00d5,0x35863a020509697920e28c3780271,0x1d0e625f00880d3286459419802d1,0xc90519cf0940b121874b425402e1,0x30c740ca0135497b8815c07e00455,0x2dc941d86835e11100a28ca181055,0x35863a062511697860e28038c1071,0x8a0704646aa083bd8932c9381115,0x41ee6b16a314274904800c0981123,0x3e0c3394b10cad39109004de01415,0x31a849c22741e65946a01034c1451,0x296e4b1f0020ad0888619cd401505,0x408399ac509697920e28c3784071,0x3e09638e80880d3286459419840d1,0x39e6540640940b121874b425440e1,0x30c838dcb7b609114810287e04451,0x140341d86135497b8815c07e08055,0x39633a1867b609114810287e08251,0x296e331f010cad39109004de09015,0x4474a18d741e65946a01034c9051,0x3e0c4b94b020ad0888619cd409105]),
(0x92618211214a3142e6042c2606168d,[0x241be0b4810a,0x854986f6014e,0xd71d25804c2,0xed639622c006,0x12f2a98609003,0xc9731446bc05,0x241a9684be00,0x6a0be0829009,0xcc281c7789a9,0x1ae300474c185,0xce681253a982,0x282dcd430e4,0x8d639624c006,0x5335e970587,0xc02b1496bdc7,0x12503dc60b143,0x160410e27b203,0x2303e082a969,0xe06882b62206,0x1600a1a718a0f,0x23029682be09,0x18a190a9419cf,0x100a1ab508e3,0x1a71018e814cb],[0x180d1b1f00a04772ca4524d9002aa,0x41aa41001615237b84b3988b008aa,0x2442a0d615237b84b3988b020aa,0x44552c104b9844186d3bca7c22a8,0x3dcc4c16d12067080c42a8164288a,0x314b12127215b000de13381d4290c,0x3e0c1b4c00a04772ca4524d9040aa,0x41ee6b16a20c2549c40418194422a,0x20b514224b9844186d3bca7c48a8,0x1864125cb01c257a1b06289dc4c0a,0x296e131f00202d390c928cd0c4d08,0x3969110c301c257a1b06289dca20a,0x3e0c1394b0202d390c928cd0ca308]),
(0x92618211024a3104e6042c26263286,[0x14c2bdc332120,0x16e3c18800c4d,0xae618696a807,0x18e380ad124c8,0x2c035e9398ab,0x1ee2a98332120,0xed088a68300b],[]),
(0xfe18661cc2c0e780180c0c0618cde,[0xc829d4968163,0x1a839166180ae,0xcb514e80352f,0xe82b54b200c3,0x12a5bd06100a1,0x1072ac8d4b8ca,0x1497ad8230025,0xa642c8d500e9,0xa63ac8d4c10a,0xe8334645b8a0,0x1a8399c458065,0x833b40e34105,0x1492ac0f388c8],[]),
(0x92618211014a3102e6042c2626328d,[0x20c3adc80104d,0x20c5a1a71b844,0x16e1418869c80,0x1cc680474a0c5,0xa13012f68d47,0x1cb3c182011a8,0x190121a703964,0xc5624ed005cf,0xa90a9a61b80f],[0x3dcc4c16d12067080c4514164282a,0x35870a8c85804970caf24072c28d0,0x1da07986c2c1245b8225208002928,0x3dcc4c16d1a080104e5518148380a,0x298882ce90bc0268ca47181d43908]),
(0x2078e067c0000c781e03f3f1e78000,[0xc573c8238028,0x831158b73426,0x2220dc55bccc,0x8208dc6600ab,0x982907635eb,0x1c62bc8240027,0x83289a00b0ce,0xc5239a00a062,0xe87a4c5535d0,0x4e2840f240c3,0x22180ae63c8b,0x12a800e85b5ec,0x411b98b34085],[0x160f7358732d4940c4101013c103c,0x298849cc1035e522e03138c581074,0x2d886948978c4102a073386e81134,0x41ee69ccc5948a48c41020e284113,0x29cc4148b69cc31040983c9484131,0x29ec8148101cc3135c942c114a007,0x3a0f5a50d6148100c47328afce003]),
(0x92618211024a3104e6042c242632c6,[0x1c5625033280d,0x14c2bdc941860,0x19042dc21b4e4,0x81956c51dee,0x125339ea60c0d],[0x18a270ce483da862d2a0805a42894,0x3e09638e83284d014811ac17c28c2,0x18ed5b003438aa08a047a480028d0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_13 : OK 16 L17.flatten (d16_1_13.map (fun x => x.1)) := bat_ok (by decide) d16_1_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_14 : List (ℕ × List ℕ × List ℕ) := [
(0x92618211214a3142e6042c3606168c,[0xed1302071566,0x2440c4b5020f,0x1a7138203160c,0x854bdc61818a,0x1262b14f6900e,0xc9639e46a805,0x1015c1e33a802,0xa44a9861b9e0,0x1262b9ea6900c,0x1cd600472c0c9,0xc0639e96a8a7,0x1c66348028927,0x81441ea1006b,0x4059c906390d,0x30021a71896a,0x1ee2314331509,0x405c18d0b8e8,0x18d700472acc9,0xce60125129a7],[0x2d4c6ba0f2904649c604041bc02aa,0x2a5b4c77b88c40c45824c4808aa,0x18ed5a8017b88c40c45824c4820aa,0x1da07986c2c1245b822428800288a,0x39f0031ab29c4920503328148290c,0x41ee6b16a2904649c604041bc40aa,0x41ee6a50729046628605841c44c0a,0x20e96ba0f29046628605841c4a20a]),
(0x460e9e070000e1ec57000200f381f8,[0x1ea3384320025,0x43685495b80c,0x1cd4a84340027,0x411a9e66b1c9,0x433040c735ea,0x620b98f480ca],[]),
(0x9039830124ca0d51c5850f0181801e,[0x64639e06a927,0x8d19d2e28186,0x836b0c7700a9,0x12503da30b082,0x83338a7031aa,0x205419670b402,0xc9501c483462],[]),
(0x92618019230a314666003c2604b2c6,[0x1ae304e204189,0x4d604ee040cb,0xcc724e503da1,0x1cd6180939422,0x271320b321ae,0xc5624ee029af,0xe96186f6a8ae,0x4d6002e5c0c7,0x8882d4313c01,0xa6724ec53da0,0x104041e312d41,0xe11396d43206,0xe9714cc53da3,0x10b241e309c02,0x10402d430c1e2],[]),
(0x83f1c00186061cc3bc1e0000039df8,[0x8731509681ec,0x627840b44149,0x1ee4244330027,0x1ac280c75b88a,0x109784e613883,0x230090983dcb,0xc43950f6292d,0xe6495c07b504,0x430052853dcb],[0x31aa39862290205bd28740c944189,0x3e0e188e8498a46a8205b05904289,0x35d020de952d0731441030a8c4298,0x41e8734c520d4962c4101cb0c4618]),
(0xc18e78040e0f007c1f007070001df8,[0xa6229e8800e9,0x430b9ac40167,0x620b907581ec,0xa4518e803d30,0x86515074bc10],[0x3dd03ad4d6250520c4101844423c0]),
(0x92078201250ac14a60640a88059ee0,[0x1ea1212321420,0x14f404a012464,0x830a1a07c04a,0x124784e31354c],[]),
(0xffc30186061cc38ce6778f000000,[0xa7310436802c,0x430b9e938106,0x2270d2833c07,0x623840e224c5],[]),
(0x3f8198033000e01c07007070e39df8,[0x1493a18d30164,0x14f3a0a66008b,0xc54900e3c148,0xa63900f4c10a,0x85518e873d20],[]),
(0x4671063b0033e183e0ec0c00001df8,[0x86615075b80f,0x1c3089aa38128,0xa4719674b10a,0xa66100f3a968],[]),
(0x437142398031e0c030f47008001df8,[0x623ba014b580,0xc5791285b80a,0x86594ec7b80a,0x1c310408625a7,0xb328ec7c085],[]),
(0x580ee03cc00301e0780383871c1df8,[0x620b50a5812c,0x433840e4b10a,0x62505076b920],[]),
(0x92318201218a154363040a181c19a9,[0x14c2bdc40a4c0,0x20f4296110cc0,0x856192e7a9a0,0xca2a1c00c08f,0xa73314f7242d],[]),
(0x92618019230a314666003c2226b684,[0xac6a4e60bdc0,0x1cd61829100a7,0x276b9702804c,0x18d388ae004cb,0x18e69829380a2,0x127339ea60cad,0xae6a4e602981,0xc53b9ea6240d,0xc54b9ea61c0d,0x1ac714470acc9,0x4b0418d41c24,0x1cd614474c0c1,0xe69a074a845,0x1ae3144c004e9,0x276b2021adc5,0x20202dcd41c24,0xc5624ee7a9a0],[]),
(0x920d82012c08855860c08a88271b41,[0x10123e0602963,0x626912c03dc8,0x14c48ce1781c2,0x1af130a01ad24,0x1cf1a48c50820],[]),
(0x920d82012c0a455460c40a88071789,[0x2253dc303128,0x12b10f48d67,0x16a4148f080d0,0x1ee0a48a188ec],[0x2a5b4c7608b0725e8190c484285,0x144a0ba0f6a50462ce61805a04291,0xc05530e66882983c8b7207e04305,0x396a2bd901892d09d00218df84311]),
(0x920782012c0a5154606408c8079ec0,[0x1cf0886a60089,0xa443e0302d46,0x16a810a61bd00,0x411a98f2240e,0x16a2c1e839066],[]),
(0x920d82012c0ac55460a40a88071b89,[0x221bdc903148,0x1f032141580a4,0x1483048078e05,0x1062be0a59020,0xc82c1ea0102b],[0x41e5310011894941dcc5b45144285,0x41e63b42a62dc9180851209644311]),
(0x92618209230a29466604185818328d,[0x4382d483bc81,0x1a1732072ac06,0xc92b9ea6880c,0x4322d483be00,0x35a1a12160f,0x1ac081c63a4ab,0xa23298903dc8,0x1cd005263b0b0,0x1cc3242d11ca0,0x1e80296430865,0x10913dcc214ca,0x60821a151564,0x2d639672c006,0x4d7320732c09,0x850cc5205f0,0x382d483bc81,0x2058d8d414f0,0x208350371567,0xa6731490bc0d,0xcc2b9e90880d,0x1262b14f6880e,0xc0495ae5058f],[0x41ee6b16a4a0e629062080e2c014a,0x2d4c6ba0f2900648d071041a4034a,0x24076984142d8e50df0214cfc054a,0x396a2bd9018928005a431cdf8094a,0x320f2a9cb18928005a431cdf8214a,0x14417214983cec02c836985c822a2,0x41ee6b16a2900648d071041a4414a,0x2928704a283cec02c836985c848a2,0x30c740c04834224956e7a8b144c22,0x41ee6a5072900660d6a1041c84c42,0x30c740c24834024956e7a8a244d02,0x82669d2042d8e50df0214cfc814a,0x8341d86834224956e7a8b14a222,0x20e96ba0f2900660d6a1041c8a242,0x48341d86834024956e7a8a24a302]),
(0x92618019230a314664242c2604b2c6,[0xcc6a4e50bdc0,0xa6724ec03daa,0x18d714474acc0,0xcc71d2503da2,0xc96142e029af,0x2768810621c6,0xce604a9029a2,0x1cd604e2040c9,0x1ae304e24c180,0x1a7139603160c,0x88041e312d41,0x88041e312961,0xe1339a254188],[0x2123208075b54173cd02b06b808e2,0x445399095b54473c700306c820e2,0x1d0c7254b33cad0886404019828c2,0x1868215ca81de95880c6845743054,0x10264258d5954778e007083f84862,0x182410d6a61da5825ee0203f44870,0x20857360f4acec30c41028dac48e0,0x4474a18d741e65946a0103e8b050]),
(0x920d8201244ac15860c09a88071781,[0x411bdac01128,0x1cf188044998a,0x1af604435a480,0x437248c03daa,0x875c18d33820,0x1ac7248300447,0xa4518283adf0],[0x25ca59460241e7105ac3207c4480d]),
(0x92078201250ac154606408c8079ec0,[0x16a23e08014c3,0x8a404c0139e3,0x6f1218051424,0x6642d502808f,0x662a0eb5120f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_14 : OK 16 L17.flatten (d16_1_14.map (fun x => x.1)) := bat_ok (by decide) d16_1_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_15 : List (ℕ × List ℕ × List ℕ) := [
(0x92078201250ac154606448c8059ec0,[0x4123da353008,0x1f05948832867,0xf2a1833096a,0x22229ae7a408],[0x41e47358b52506388a100c5c0448c]),
(0x920782212c0ac1586060cac8058fc0,[0x226912c03dc3,0x417248c03daa,0x4c7040923da3,0x416b80922983,0x12098d7a468,0x801a16613e01],[0x8ce20df0530ab3a121034870008f,0x2c0e31df0531a32882849088c082d,0x2d4c6ba0f290081844649c1a4102d,0x2c28215f05004c19cce4b4864202d,0x39ea341095b0e3289a1010230282c,0x2cec6ba0f5144648c810205dcb00c]),
(0x920782212c0ac15840e08ac8058fc0,[0x8a1a1c230030,0x227248c03daa,0x416912c03dc3,0x18a1246e79c20],[]),
(0x920782212c0ac15260608ac8058fc0,[0x416912c03dc3,0x14b320e378205,0x417248c53da0,0x41239ec1a40d],[]),
(0x92318201218899436304086c08e1a9,[0x20f1990a58041,0x16a30de20a010,0x1c961025029a7],[0x25cb530e66c1e3200222a0be44321]),
(0x920782012608e14c6064094c039cf8,[0x14c13dc919820,0x20f2296540cc0,0x4168d2c43dc0,0x123139ea6982c,0x226246e029af,0x1aa139034c020,0x1c04b4c70c182],[]),
(0x9219820120c88d49e384083c0e701e,[0x897158303daa,0x20f4082a018ab,0x647a50563540,0x64735450212c,0x14d7146482120],[]),
(0x920782212c0ac15460644ac8058fc0,[0x1cd10d2c21c20,0x417a98943804,0x1c26840922983,0x226b08073c69,0x2e135401912c,0x804286283826,0xc02ad4f39110,0x18d00d225b827],[0x41ee6b16a4a0e629061008e30008f,0x396a2bd901892d09cc8010df8102d,0x41e63b42a62dc918104288964140d,0x41ee6b16a4a0e629062080e34202d]),
(0x92318201218895436304086c2c61a9,[0x14b799030c040,0x418196353ce0,0x20f1ad4600448,0x1663844363e00,0x18a4b9e501026,0x20b19d0233401],[0x358e0a9285bcf0314831006b04225]),
(0x920782212c0ac15a40e08ac8058ec0,[0x1441a1c280026,0x1e35202229006,0x163340802b507,0x1aa1b8223a410,0x417112c1bda0],[]),
(0x920b82012c0ac15860c08a88271b89,[0x1236044e029af,0x16a298100a0ef,0x1ae1320049c83,0x417246c03daa,0x1cf1b14112404,0x627248c03daa],[]),
(0x920b82012c0ac15860c09a88271b81,[0x416112d78dc0,0x1ac70ce920022,0x1cd1112300590,0x1831248d785c0,0x18d7248338820,0x12e1b54061c41],[0x10a831dac4c1c2081ea58c3b0480d]),
(0x920782012608d14c6064094c038cf8,[0x20f50c8802ca6,0x6913dca0182c,0x14b41065819e0,0x1f01a966010a8,0x20f40c8559940,0xc850c857ae01],[0x41ee0b58b510e5325031001b04234]),
(0x920f82010d0ac15860608a88858ee0,[0x2260dc9029af,0x1c31258d51c20,0x18d1386921c20,0x113dc453109,0x417248c03daa],[]),
(0x920b82012c4ac15860c09a88071b81,[0x1ed604430112b,0x221bdac02488,0x219148741ec,0xe4034cb7060c,0x221bda941584,0x1ae608e01c124,0xa65a0f07a801,0x627248c03daa],[]),
(0x92318201214899436304186c0c61a9,[0xc85c1e30a840,0x2230e0b7a0e0,0x17019d000b446,0xc782dc00b043,0x1c14b4c704185,0xcd0b2072b969,0x411c1ea3990b],[0x1ccc52d2e201012b45078c7f04125,0x20e36356e28141324507902d44425,0x4046a8ee40ccb4944f83051c4c21]),
(0x9261820123082d46660408985832c6,[0x18a13dc609520,0x1f04296418820,0x1213080e79d4c,0x20f0ad4440c40,0x18a339e9008a1,0x20b391a012061],[0x358e0a9285bce5310501806c4420b]),
(0x21f0a1c501cc039c180c7c70001df8,[0xa62396a40127,0x43684ec03d0b,0x18811de06b861,0x43785078340c],[]),
(0x9261820123082d466604089858b286,[0x4553dc90b0c0,0x1ee1242c514c0,0x16a441e408860,0x14f28028190c9,0x1862b9e14880d],[0x250a098838316d115e7700230420b,0x314b1212781824015c37b41d44223]),
(0x9261820123082d46622408c8783684,[0x18a11829795c0,0x1f01902a4080b,0x18a284cf70920,0xc14b14e0144f],[0x41ee0904b1b14941cc5680884420b,0x1ccc7ad2e68d4104045220bf04303]),
(0x9261820123082d46e22408c8583684,[0x1f02204a1802b,0x1411be0428900,0xea0c12e20043,0x1cf494460b140,0x70220eb53401],[0x41e90984b2a9cd611071802cc420b]),
(0x920f82010d0ac1586060ca88858ec0,[0x18208dcd79120,0x226100e1a1af,0x18208dc4481af,0x1824b5e30102e,0x224b86d0118a],[]),
(0x230e4c3a19e1800c0fe7f78f000000,[0x6209587680c4,0x622840d32487,0x433040c2a4e4,0x1096a8625b02e,0x4338485034cc,0xc728e0013081],[]),
(0x241e4b1958d5830602150803e67000,[0x41225a55b060,0x412156969c60,0x4122ca951c60],[]),
(0x920782212c0ac15461644948059ee0,[0x4153dc943080,0x820a9ae78128,0x226b0891bdc0,0x490b9ea6008d,0x1220918d781ca,0x412246d531cf,0x417118953da8,0x1c1135441c12c,0x2253dc943085,0x226b0895bdc3,0x10a23e0609402,0x6d7320712c01,0x22229ae40d2f,0x412250f7314d,0x41735441a12c,0x417246c23daa,0x16a790a60c109,0xad732070ac69,0x200320e520d6a],[0x41ee6b16a4a0e629061008e380087]),
(0x92618201230a2d46660408b81832c6,[0x41541e472d00,0x225be0462900,0x14b4087079001,0xc0508af0b10e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_15 : OK 16 L17.flatten (d16_1_15.map (fun x => x.1)) := bat_ok (by decide) d16_1_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_16 : List (ℕ × List ℕ × List ℕ) := [
(0x92618201230a2d46642408a81832c6,[0x1f0221421802b,0xa13250a601ee,0x4a0a1c07c0c4,0x62241e83814b],[]),
(0x9219828120c88d49e384083c06701e,[0x1c92158d51c60,0x647354562120,0x644b5e02a18e,0x12470c0c53da5,0x22441eb51805,0x5521c483462,0x644a9a57a1c0,0x225990f82807],[0x12066a9672b9e960c410208a0029c,0x4086a8ee20ccb624a27c05200315,0x4046a8ee40ccb624a27c051c2215,0xc456a92e31d0b604047c05042311]),
(0x92078201250aa158606448c8059ec0,[0x1e41218352c20,0xab1c1e83980d,0x1e4005631218a,0x143020812bc50,0x8d1b2070b962],[0x3e0c4b462710a752d010181b8448c,0x3a0922ce27b4a3428c10302084c0c]),
(0x9239820120c8cd41e384083c0e301e,[0x1e55212410061,0x1252298f71860,0x1cf215490186c,0x1ee2a98921803,0x83731496bca0],[]),
(0x92618201234a2946660418a8183685,[0x1030be0402965,0x1830a567781a5,0x885c1e302822,0x1041c1eb0082a,0x43241ea3810b,0x23591a77a608],[0x3587320414c1cf50ca022c3504095]),
(0x9261820923082946e62408c8583285,[0x14d09868700a9,0x126539e22b001,0xa66a5016280e,0x206b870328e9,0xc96144f6a80e],[]),
(0x9223820123082946622408c8583685,[0xa96182e029af,0x189704c503da7,0x14f0a12521803,0x4d718ec82d20],[]),
(0x920782212c0aa15860644ac8058fc0,[0x221b1046bc0e,0x224b9ea6100d,0x1434100233830,0x417a98943804,0x4c7040923da3,0x606b20712dc1,0x8040deb130c1,0x14803e06090a2,0x881be060a962,0x6f410223314b],[0x21a2838eb328af4b061010b68008f,0x41e63b42a62dc91810428895c0c0d,0x39ea341095b0e3289a1010208282c,0x54d39a0f62dc91810428895ca00d]),
(0x92618209230a2946e62408a8183285,[0x6e0a607501a5,0x1e11a12521940,0xc57240c53da1,0x1e152126180a4,0x1267140c53da1,0x662a50a685e0],[0x41ec5b88931ca11200a68c4d40315]),
(0x92618201230a29466444085818b28d,[0x16a1a1e1800a4,0x1e54040b53066,0x205185405b90d],[]),
(0x926182012188394365040859189b89,[0x1cf2a98601121,0xa66242e7a9a0,0x1ac714e00ad26,0x1ee3314500524,0x297158603daa,0xcf5148943001],[]),
(0x92618201218a394765040858189b89,[0x16a43e0300445,0x1cf3298502424,0x81428103386f,0x121615c67a9a0,0x1e02a96848826,0x18d700254acc7,0xa43c4432465],[]),
(0x92618009230a2946644408c818b28d,[0xc50a98903dc8,0xa253dc643120,0xa0619614a1af,0xc17140a6a12c,0x1262b14e68820],[]),
(0x926182012148394365041869181b41,[0x1041a82f81802,0x1643844363e00,0x1cf22989014c2,0x8d726073040c,0x1c9018ec511a5,0x1ee490aa388cc,0x2533dac42d2a,0x25335ec42d20,0x1f01a08a0984b],[0x41ed71504308296006b51cd9c402d,0x41ee6b16a4a0e629062080e44410d,0x2d4d62441320857007079cd9c480d]),
(0x92618209230a2942e44408c818328d,[0x2f2a1261814b,0x1c93058d51ca0,0x1267140c53da1,0x15160373506,0x189301cd11caf],[0x2c66700503a88c4bc2d41463c02b1,0xc0d3890973e0c311412ace000315]),
(0x92618209230a2946e46408c81832c4,[0x2015086471d00,0xa1518604b50e,0x1a271ccc80121,0xea0c122181c4,0x140121c179a04],[0x41ee6b16a4a0e629062080e3c02a3,0x41ee6b16a4a0e629062080e40030b,0x20e62b1614c1ee69062500e3ca203]),
(0x926182092188394365041859181b89,[0x1ac2852e01ccb,0x18e3242d01ca4,0xc56b90062829,0x1266148f6a80e,0x18d714e00ad26,0xa67354062121,0x60141ea5a087,0x1001ad4f09450,0xc74b9a52058a,0x1c03b48c09930,0x2d7320732c05,0x1262b9ea6100d,0x21c1e822d47,0x121718ec2b48a,0x80128f07b869,0x1a0285cc41ccb,0xa7a0822c066,0x1cb0b47061d05,0x62041e83a964,0x20040da111d6a,0x1a00acc53a190,0x415b47061d05,0x43041e822d47,0xa033dac52d28,0x67a5052354c,0x1ee314894098a,0x62041ea3910b,0x35c1e23a901,0x10053e022ac66,0x1e01296849464,0x121331ae79ca4,0x2d02dc743205,0x887a9632c046,0x120790a61398a],[0x41ee6b16a4a0e629062080e4802b1,0x41ee6b16a4a0e629062080e4c082d,0x18e95010d1c1ee0b164288ddc0c15,0x41ee6b16a4a0e629062080e601142,0x1cca602045b9056bc620a480412b0,0x4081a8ec4be0d2384532c8ec1312,0x41ee6b16a4a0e629062080e641512,0x41ee6b16a4a0e629062080e681542,0x41ee6b16a4a0e629062080e701942,0x41ee6b16a4a0e629062080e7c202d,0x41ee6b16a4a0e629043004e442215,0x41ee6b16a4a0e629062080e842225,0x2dc941c2680142191a57b0c0c22b0,0x1443081c821d2b83cca6b0d402312,0x3a0923d0a5b4a2080676182542845,0x41ee6b16a4a0e629062080e8c284c,0x41ee6b16a4a0e629062080e983142,0x1028124cc7b8071a8ad82ca3040b1,0x20e62b8624ad4d602040bce884825,0x202232d4c7b4033b9258104f04831,0xe0f015a431d285a9c1608d5c4912,0x41ee6b16a4a0e629062080ea84c10,0x1028124c07b9671a8ad830acc4c11,0x41ee6b16a4a0e629062080eac4c12,0x41ee6b16a4a0e629062080eb04c14,0x2dc848ccc81007104ad7a882c4d10,0x352259945704033920c7a05e890a1,0x41ee6b16a4a0e629062080ebc9142,0x41ee6b16a4a0e629062080ec092a0,0x39623a4647b001419a58287f0a029,0x41ee6b16a4a0e629062080ec8a221,0x41ee6b16a4a0e629062080ed4b140,0x18348961828c7438ad790834b220,0x18348961828c7438ad7907ecb300]),
(0x9261820921883942e5040869181b89,[0x1c93058d51ca0,0xa64b541021cc,0xc5735410212c,0x1c93348c09c05,0x1257180c53da1,0x24028f033869,0x56996863c29,0x1257180a6bc2c],[0x1cca182045b9056bc2262480802b1,0xc0d389096296e305e42c0df00315,0x80e38569291066a9e3640d9c0325,0x2d4d6244132085702033bcd9c2215,0x2d4d624413208e282033bcd802225,0x41ed724a462062081663a8da02305,0x394313c814b0c7401a582c834a221]),
(0x9261822120c82d43e5840839180fc0,[0x70509c441c01,0xc9539e51b004,0x1a41b8093b0d0,0x418110a3bc60,0x14d70ca682120],[0x2dc848ccc3b5e180144288844022d,0x1028124c07b9671a9856c0acc030d,0x258541dcf18a046a961018998a20c]),
(0x92638201234a2946644418c8183285,[0x12c305cd01caf,0x1037ad400c0a4,0xc56240e7a9a1,0x2b78d8543404,0x2a43c06224a3],[0x41ee6b16a4a0e629062080e5040b1,0x86f215ca4b0c83b40b80481c4115,0x20e62b1614c1ee69062028e3c4c11])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_16 : OK 16 L17.flatten (d16_1_16.map (fun x => x.1)) := bat_ok (by decide) d16_1_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_17 : List (ℕ × List ℕ × List ℕ) := [
(0x9229820120c83d41e5040839981ec0,[0x1ee20cc951580,0xa44b14e79860,0x14c4b9e6010a3,0x666148e7a920,0x854b9e650183],[0x39672a04d798644b141040b6c430c]),
(0x9269820121c82d41e5044839180ee0,[0x18930dcd79ca0,0xac335e372d20,0xa64b5e30218e,0x1256180e1a9af,0x1037acc513401,0x189698ee19005,0x1af1b1053acc9],[0x2cea690501b9e5325810208a440b4,0x21243b42f1020c199c552cddc4115,0x21243b46f08202619c552cdb84125,0x41ee6b16a4a0e629062080e584825,0x41ee6b16a4a0e629062080e5c4905,0x258541dcf18a046a8c102c9984c14]),
(0x9229820121c83d41e5040839181ec0,[0x6f1296801424,0x1ea0212510cc1,0x8b3898083c61],[0x8c54ad4c7b464438e1040584430c]),
(0x9419848158058cb1c1f50801e670c0,[0x412292f71860,0x6413dca03029,0x414bdc432867,0x8a1b9e26002d,0x414be06200e3,0x4f0a54430067,0x83728ad08182,0x83728ac13da1,0x414be061a8e4,0x83039ac128a1,0x121008c723e03,0xf03250b11401,0xad032081b964,0x8a70c0c0bda2,0x837280c0bda2,0x83734412a54c,0x2249c83339f0,0xf0498ab0a002,0x1a57320822c03,0x414bc06228e3,0x207018ab0a502,0x2070250b098a2,0x64628ae005af,0x2233e0900cea],[0x41ee6b16a4a0e628404188e54011d,0x41ee6b16a288c92040740c5dc42a1,0x18aa6356e4a0f020c4103ce6c4aa0,0x11453244f72dac81d0100c5dc4e04,0x11c93c10552d8d3040313ce6c4e20,0x15493990f72dac81061008e54a007]),
(0x920782212608e11a6464094c0180f8,[0x4150d2e034c8,0x838140659d48,0x1a670d2180047],[]),
(0x92618209218a3946e5040858181b81,[0x2045044371d00,0x1641c1e238101,0x704044401d4b,0xea2003048dc2,0x100505e582cc3,0xa4328017b909,0x2034082401d4b],[0x2d2321801288ef5218d7404d802a9,0x3dcc80808098a3224eb53435ca209]),
(0x94c1848143043c87ca70c90c667000,[0xa653822680ec,0x414be0438066,0x14571d0c101a1,0xa053822440ed,0x14671c0c0bda2,0x223a92f28cce,0x147618ae789a0],[]),
(0x92618201228a31466604285818b28d,[0xa67242c03daa,0x1ed330014aca2,0x2933145681ee,0x29299ac509cf,0xa17186a63c0d,0xf0a186588a3,0x14f2a120190c1,0x121639e56a8c7],[0x4cf189cb21d20521b06149b844a1,0x1060404a2729b04b1e759893c4815,0x1c0e190c54ad4c68a0f4040804831,0x342910c0a830c74156e790b144c11,0x342910c0a830c74156e790b1c4c21]),
(0x9249820120ca2d45e5044838980fc0,[0xc970cac03da4,0x8b1040381de8,0xa34b00f6acce,0x1267146c03daa,0x1f002968204a2],[0x31a849c2230d4e590102bc3e8402d,0x41e84942661c04689cb1a8548410d,0x10a831dac4c1cf5096100c370412c]),
(0x9419848158058ca9c1f50801e67000,[0x222254f29860,0x4123ca901c6a,0x207494c10204b,0x222392554060],[0x41ee6b16a4a0e628c41010e6ca013]),
(0x920d82012a0a455860c48a88031789,[0x4150c0f73109,0x265c1e83a8a4,0x1f02a0e651161,0x1cf48caa60022,0x202b90a48e07,0x75b4b0638c4,0xd2320713963,0x1cf4844c50065,0x17031d0568404,0x43031496bdc4],[0x2d4c688c1194904012e79cd744485,0x41ee688c14a00b2906c51cd744511,0x38413bc90180a85196c6a48504885,0x120f3b10d5a8ce024611148504911,0x41ee6b16a4a0e629062080e744c05,0x2d4c6a44132090180ae79cd704c11,0x41ee6a44128c0b410cc51cd704c81,0x18226b16a1949041d2e780e744d01]),
(0x9261820122883546660428c8383685,[0x1f022d4110068,0x1f020c480816a,0x1f059023428e2,0x20b21d020b403,0x15389029c69,0x281be042ad40,0xef0816460869,0x64944d7218a,0x1a011ccc5b930,0x201b96753205],[0x2dc941d8680143115a123cb144309,0x2dcf284e012149199b0610b284415,0x18226ba0f4ac0c19507510e744909,0x40880daf399854896e5108304c05,0x1008805af399834956e5088344c09,0x41ee6b16a4a0e629062080e804c11]),
(0x9219820128cac15861843a380633c0,[0x4123dac42c60,0x22599b0400ef,0x227ac8c43406,0x415b10f390cd],[0x41ee6b16a4a0e628c41010e784c03]),
(0x92078201230ac14a60648a88039ec0,[0x627840453509,0x664149051d6f,0x664148b7820a,0x124635e158c47,0x416812e1a984,0x20f5a0032a886],[0x41e37358b52507314810085bc448c]),
(0x920782212a0ac15860648a88818ee6,[0x1c349d456400d,0xed60c8b4c00e,0x6581d4e5a406,0xa682d483bc03,0x67734ac82d20,0xc042d4520e0f,0x416012e229af,0x64148b51df0,0x603c12e2a9a6,0x120539e22b023,0xc235e23a42b,0xe068c8b71990,0x2203dc923148,0x6e0260561d4d,0xed6006e5c124,0x2013dac4112a,0x1c9600223a9a3,0x1a71b200491cb,0x1a02320713961,0x1c0526030b4a2,0x2013dc922988,0xeb0418d30c85,0x1f0298eb51068,0x410248c73daa,0xc558203428ef,0xe080c8d2b16e,0x2203dac4248a,0xa682d4043c67,0x602b970534e9,0x1668148043ce3,0x414818d511cf,0x559870428ef,0x68148b53ce3],[0x180e089076948b83c69628e340325,0x18017360f1146b41c89628e340869,0x312e18950321ab23ca101cc540964,0x34802a9cb404cc124e37c0df81069,0x10e28290e1b1257b5610185701164,0x3e042a46641dc20818a6ac5001c05,0x41ee6b1615250731483100e901c48,0x3e052202049d82199ca6ac5002151,0x348502049504ec72cc37c0df82225,0x41ed728c56248758503100e902314,0x10f010ded53165439210185702864,0x2dcf41c82199856c141024c444170,0x2dcf41c83119456c181024c284514,0x2dcf41ca2199846c141024c4c4550,0x150c52cee6c1e9198410109e44914,0x41ee6b16a4a0e62904100cea44924,0x41ee6b16a4a0e629061008eb44950,0x14897360f620eb30c41028ea44960,0x2dc878db03994428981024c4c4c14,0x2dc878db03994520981024c444c24,0x2dc8789b03998520d41024c284c50,0x41ed724a4620665a8e1008eb44d04,0x150a634665c0493b9e10109e44d40,0x41ee6b16a4a0e629062080ec48069,0x41ed724a4620665a8e2080ec48225,0x44539a0f20d095b80c6a89649049,0x4472916e30c0983d0c6a8964a205,0x2620d69288ec6ba0f5204d8b005,0x24315ae18a0c5a4ef5204d8b041,0x402f7358b5250731483100edcb044,0x348e2a5488098b33ce100c984b080,0x41ee6b16a4a0e629062080ee0b081]),
(0xc80c46028a331880e10c6306141789,[0x6e425620bce0,0x225b9070246f,0x10238c0c4916e,0x1e81256e18404],[]),
(0xc80c46028a331880e10c5306141b89,[0x1c3484487ace0,0x683b98b08049,0x414256303dc7,0xe34398208169,0x1075882e62460,0x12b0a1e370807,0x1070a56e60870],[]),
(0x9261820122ca3144e60428c818b286,[0x10113e0402966,0x1f05a0811a840,0x6222c0f83107,0x1040c1eb00c4a,0x1045c1e102843],[0x41e9410c32894e61c0b0b452840a3,0x3a044bc665b4a209d00530244410b])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_17 : OK 16 L17.flatten (d16_1_17.map (fun x => x.1)) := bat_ok (by decide) d16_1_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_18 : List (ℕ × List ℕ × List ℕ) := [
(0x92618209228a3146660428c8383685,[0x223ad2c83da4,0x12e604c53a9a0,0x18d72406388a1,0x413b49060169,0xa96182e7a9a0,0xae0812d51983,0xc92818d509cf,0x8082d4313d07,0x413ad2c83404,0x1641c1e008907,0x1ac4b840098e5,0x57986a4b90c,0x2e2a46061d4d,0x1e052126208a3,0x23ad2c83da4],[0x2a5b4c7608af43a03224c080949,0x40c315074c1ee6896a190e580c15,0x3e042a46641dca6882062c51c1c11,0x18eb6b1c9508af40203204c482149,0x348502049504e37b99032cdf82309,0x3587320414c1ca78c045943502815,0x41e9410c32894e61c0b6845282845,0x1daf01a0a2044558d0e4b08002849]),
(0x9269820121ca2d45e5044838180ee0,[0x18930dcd79ca0,0x185335e302d2e,0x487840b2406a,0x224116351df0,0x22241e83ad40,0x417a0eb54064,0xc68dc9394cb,0x102784041c14b,0x1854b5e372cc0,0x1c93018d51ca4],[0x41ca7a40438828315636b034c4115,0x41ca7a40438826415636b03484125,0x41ca79c0448826415636b03504825,0x3dcc80808098a3225a75a835c4905]),
(0x92618209228a31466604285818328d,[0x18d3242e11ca0,0x1e12a18052cc3,0x29638c53a9a0,0xf52126188a4,0x6282d483bc24,0x160388646be0c,0x293398d01caa,0xc92818d509cf,0x13b46e5960c,0x189680c513dc7,0x1e1400a65b143,0xc4b5e23acce,0x10053e0428866,0x40591a77a608,0xf410aa5a462,0xa6731490bc0d,0x64944f7218a],[0x1ccc52d2e2010568a0f1847dc08b1,0x41ee6b16a4a0e629062080e880c15,0xc0e315074ad4c68a0f090e840c91,0x41ee6b16a4a0e629062080e9c0ca1,0x1ccc52d2e2010568a0f1847f010b1,0x41ee6b16a4a0e628c41010e441491,0x41ee6b16a4a0e530860090e8414a1,0x41ec69408225cb508e61847f01c11,0x41ec69408225cb508e61847dc1c21,0x3a044bc665b4a209d006282442845,0xc4e299074ad4c6920f080e8890a1,0x2004089a558ccf49dd0628244a221]),
(0x92618209228a31466604285818168d,[0xc903dc523142,0x700048b720ea,0x1e8010aa10ccb,0x18d01cae5a422,0x20b01d0408c4d,0x18d0242e11ca6,0x68029640c1e5,0x24b08f6acc7,0x50b90a6986c,0x823e0332d42,0xa1a1c521830,0x1f0220eb50443,0xe094ec525a3,0x70c18d589c3,0x1847886b31d09,0x20059d031102d,0x9331456bdc2,0x269cc98118b,0xa3148f48d0e,0x208390a3946d,0x68029702902f,0x9309cc21daf,0xe85c18d20823,0x605048872e05,0x600a8f0291c8,0x700048872d47,0x44284f1a4d0,0x8803e0b50c46,0x20b01d031102d,0xe05c18d20443,0xd71cc908990,0x1a04b8472c186,0x18d01cc95b841,0xe5160133469,0xf221265a843,0x20f221261894b,0x10953e0430865,0xc07944c53528,0xa0729891bcc1],[0x2d4c6ba0f4a02530c8011cdfc034c,0x4455a08900e0c7b947334d4c0c15,0x41ee6b16a4a0e629062080e940c91,0x2dc07a4413208551e0c1b4d9c1491,0x41ee6b16a4a0e629062080ea0214c,0xe0f601c64044b291474b4d4c230c,0x41e73352058d0a61424708a2c2344,0x41ed724a4620e312cc1028e742348,0x41ee6b16a4a02530c8011cdf4414c,0xd0c52cae6c1e63a424008a2c4815,0x340a31cae4048958e0f608b404891,0x20262a46272d4d6408079cdfc4c05,0x20e21b1604c1ee694c1228e744c11,0x20e532481641ed72c62500ea04c14,0x20262a462641ed72c8051cdf44c44,0x41ed724a4198226216a01cdc44c81,0x304e0a00983ce3510cb2b4dc84c90,0x182c10d004c1ee6956a21cdc48348,0x41ee6b16a4a0e629062080ed890a2,0x3cea1c08543041700cb4b4dc8a148,0x208a298e34adcf00a0c0b4d9ca228,0x20e532481641ed72c62500e94a308,0x48b4a06c3b4065160f708b40a340]),
(0x920782212a0ac15840e48ac8018fc0,[0x2268d2e22980,0x18d1388349c20,0xf429650a4c2,0x89635e23802b,0x22029ae40d2f,0x123704ed1018a,0x22731496bc03],[0x2dcf41c83119456c121030c28008f,0x2025338804ad50188ec6bcdf4082d,0x41ee688c14a00b290e3628d74102d,0x19046b20f025c3104aa59c7b8900d]),
(0x92618009228a31466604285818b28d,[0x1af608a658127,0x253390a68c0c,0x1ac3384909c05,0x1ee2a46061d46,0xae080cd52583,0x1f020c4750168,0x1e052126208a3,0xb3c18d20443,0x201c0ae4354b,0x257186a6200d,0x14c29868705e9,0x1a03b20b4844e,0x29618ef6a845,0x18d718e908805,0x4b01d0463e0d,0xa03390148d4d,0x12b13da639584,0x6222d27431f0,0x1022d4838462],[0x30c8389a0804834956e7a89f441a2,0x41ed7188048c456216a384d1842a2,0x41ee6b16a4a0e629062080eb84308,0x3e0733960531a84946410488c430a,0x3e0733965531a4188204a0898430c,0x8262152880c0a3bd8d72c6cc4322,0x180e089074ad4c6960f190e344328,0x31a84b80253e0520d6131c8644348,0x41a143c455906a619c901cb084388,0x11c732da5831411240878c8ec4814,0x2dc8489a180083395867a8b1c48a2,0x8662156e6014d3a60f40491848b0,0xc0c315074c1ee6896a090e4c4c14,0x41ee6b16a4a0e629062080ecc4c22,0xc0e315074ad4c68a0f090e7c4c90]),
(0x920782212a0ac14a606488c8019ec0,[0x8e1b4413b010,0x45a18f808c3,0xa482d461bce8,0xc35c1e82a887,0x953dc22b026],[0x41ee6b16a4a0e629061008ea4008f,0x208e2b0606882b83d4649cda4048d,0x250a6360f598a72384100c7b0100f,0x41ea59c2230d85681c8490b40140d,0xc0c2b904688305a9e649cda4808d,0x4475aa0f30d8d2b808490b40900d]),
(0x920782212a0ac15a60e48a88018ee0,[0x497040c1bdaa,0x143400b0138c1,0x29139e06a983,0x6f5212228026,0x2203dac52488,0x1a02320713961,0x1062c1eb51003,0x68148b53ce8,0x180235e13a44b,0x371d4569a09,0x6f0a12a21446,0x75c18d2b886,0x113dc942984,0xa2a1c378a06,0x224a9a37a1c0],[0x402b43c656804e31c8a624c000325,0xc456a92e31d047c18102c5041087,0x3a0922ce27b4a8199810282081164,0x406b43c45539260048c69cc482225,0x41ee6b16a4a0e628483100e782314,0x4895aa0f415cd1b006388b44900d,0x2d4c6ba0f4a0e208066290e5c9085,0x1666384a2a0e983da3204514a205,0x102831ee098a75a9a322435cb005,0x2c2c6ba0f5250731483100e6cb044]),
(0x920d82092a0ac158e0a48a88031b89,[0x25828ee32408,0x1821b5e472c09,0xea815ae3242b,0x87ad46240a2,0x10599a728488,0x18268d6473c09,0x160390a66be0c,0x91b9ea0944d,0x1091b9ea69441,0x2e02607195aa,0x180235e35a447,0xc54020179d4b,0xa43c25124c3,0x12e0058d28cea,0x4303dc923148,0xa0328e17a608,0x206400a121d4b,0xd61c69205cb,0x650a90673e09,0x12c12e33547,0x182035e448d6e,0x13028567534ce,0xa15412e31c08,0x65c1e83a885,0x260d647a1a9,0x1c46ac6282187,0x160790a661d02,0xe0734b04ac2c,0x91b9ea6144d,0x1e200d6452189,0xc82c1eb51001,0x970caa13c2c,0xa2a1c130e0f,0x140285e870cc9,0x823e061a962,0xc88148b0bc0a,0x21bdac4112a,0x604882a621cd,0x12e680433a981,0x91b98d09c4a,0x209704432a9a7],[0x2dc848ccc3b5e5200305087ec00ad,0x19ee80c8c0290b694293889580325,0x2990011215944f198ed438da40970,0x106b689c809cc58014c4bcb8c0d50,0x41ee6b16a4a0e629043004e74102d,0x41ee6b16a4a0e629062080ed0108d,0x21cf0b04a38170234a61a41a01161,0x20302154331d6f4b1c0134c002292,0x41ee6b16a4a0e629062080ee42312,0x824695c859cc38014c4bcb202c50,0x41ee6b16a4a0e629062080ef44312,0x29c048ce5091ed608d05a09f44324,0x1cca635c9288238016443cab44512,0xd442b02681dab781091386784550,0x41ee6b16a4a0e629062080efc4930,0x15c63ac2250d8d8010923cb484950,0x8f072d0563d462242068cb404960,0x41ee6b16a4a0e629062080f004c50,0x1cca609c9090658016d43cb784d10,0x2585688ca80c045bce17207904d40,0x2dc8494cc3b5e2080705107d0808d,0x4895aa0f415cd1b0e6008b48900d,0x1c018246a12dcd6208533c9dc9049,0x41ee6b16a4a0e629062080f149085,0x11f051c0c335c9414221acbb89089,0x41ee6b16a4a0e629062080f18908c,0x10100894d6150f32c6e3a4ba4a282,0x29e3224a641dc20818d82cbc0b402]),
(0x920782212a0ac15260e48a88018fc0,[0x414b06d791c0,0x4170d8d51120,0x6c135c901c24,0x1227040c1bdaa,0x41011cd78d88,0x1f0320e452c65,0x1c468d8238030],[0x2dc878db03994428921030c4c008f,0x14877aa0e435860a5631003c4100f,0x2d4c6a44132090180e573cd70102d,0x12681dee2a14b2358110c604900d])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_18 : OK 16 L17.flatten (d16_1_18.map (fun x => x.1)) := bat_ok (by decide) d16_1_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_19 : List (ℕ × List ℕ × List ℕ) := [
(0x920780212a0ac15a60e48a88038ee0,[0x20f320e450165,0x1c352600134a1,0x1ee480223a985,0x6a400b0138c1,0x416a48c1bc0e,0x1e35212230025,0x20f598083a885,0xd2320713961,0x12e101436942c,0xe05c18d2b886,0x1ed6112258027,0x410354e2246c,0xb0301435b907,0x414818d511c3,0xf220e609562],[0x41ee6b16a284024106649cd8442a1,0x406a43c455b9260048c69cc084321,0x41ed72502614865a8e100cd104350,0x2de5808c868c044b1c70a87984d01]),
(0x920782212a0ac15a40e48ac8018ec0,[0x85320e37820b,0x8a1a02283c06,0x189680223bdcb,0x896b0013bc4b,0x2061a0e42ac0a,0x143400b0138c1,0xc5020f050d6f,0x120139ea6942c,0x1e0429650a4c2],[0x2d4d624a2720e683c8100ceb4008f,0x18226b16a1949041c0973ce74102d,0x4475aa0f30d8d2b808490b48900d,0x360f1a50a29c465b981010b24908c]),
(0x920b82012a0ac15860c48a88231b89,[0x696044e029af,0x1237082c03daa,0x1ee4a98228061,0x1ac1b88049c41,0xc1b5e44ac41,0x75c18d2b886,0xd3b2044896e,0x12c684435bdc7,0x189704433bda5],[0x18226356a19490401c93bcdc44825,0x4a831dac4c1c4189ea5803684905,0xc0c2b904688305a8c93bcda44921,0x2dc8494cc3b5e2082032287d04c05]),
(0x920b82012a0ac15860c49a88231b81,[0x1ed611230044b,0x1ac09c6e58124,0x2c48ced011cf,0x1237082c53da0],[0x41ed71504608235a92601cdac402d,0x10a831dac4c1c2081ea58c35c480d]),
(0x92618009228a3146660018d818b285,[0x6251d0402e0f,0x1af62562300e5,0x435a0e47aa00],[0x212e5a98d1be011100531c698424a,0x8ee20df0531a84aca60808684342]),
(0x92618209228a3142e60428c818168d,[0x1a90384c09cc5,0x2080dae414eb,0x14b80c480bc87,0xf221861944b,0x1c903545384cc,0x10a00ccf090b0,0x4402ccf82187,0xeb04182091a3,0x700048b520ee,0x57986a63909,0x180799624b485,0x1ed6256730445,0x4069ccc59130,0xc06248f6a84e,0xa0504c91b5c8,0x68029640c1e5,0x20b01d0408c4d,0xe094ed53123,0x189018ed789c5,0xa40cc5839e4,0x1401a1c521830,0xa03250a685ee,0x8803e0332d42,0x2591ac418f0,0x4b011a74418f,0x17001d0369022,0x1a0726073082c,0x12d601c5104c7,0x1a0625672844e,0x1a07260730825,0x189301ae79ca2,0xc02bdac4092a,0x5729891bcc1],[0x9a4799074ad4c082051b8e441491,0x9af206054806c32d07538e44284c,0x666056a489a47c1072b8e444c14,0x20e67904d4ad41640032b8e4490a2,0x2d4161803489af222053b8e44a228]),
(0x92618209228a3106e60428c8383685,[0x8b80c483bc01,0x1864944f6a00e,0xd389cc8192b,0x2050d2e81ca4,0x600c0aa221cb,0x1c9680c53a981,0xf00808b7086d,0x553dc61b128,0x1c05160133469,0x3410aa585f0,0x403ad2c83da4,0xa66012e7a9a8,0x480c4b0bcea,0x1a071cc908990,0x12b618ed2844f,0x600c0aa3a1cb,0x14c794834b906,0xc04944c721aa,0x1a038589595d0,0x1a06256770445,0x8302d483c1e1,0x1862812d409cf,0xc118e9439af,0xc92818d789ca,0x8080c4b53ce8,0x5539e61b121,0xc07b14513928,0xa08d2523dd0,0x359201428ef,0x60228f07b828,0xc02bdac50928,0x20022ce143462,0x17001d0468861,0x480c4b0bd0a,0x1c0684c9828a7,0x7684504916e,0x20f59023128e8,0xd730272ad26,0x13c12e229a3,0x281c0ae5b544],[0x40c1914f41609688ee32cbc41c90,0x403634ee414c92094f82cbc42894,0x2dc8489a1800833958653cb1c414a,0x2dc941d8680143115a123cb1c4309,0xc4e299074ad4c6920f004ecc430a,0x20b031dae081825248f1acbc44415,0x20a68288f080623a5ae62cbc44c44,0x256a041af189c4430c7284ecc82a2,0x400a234415b92560ce643cb1c90a2,0x4004530e65b90568c414bcb1ca2a0]),
(0x92618209228a3144e62428c8183286,[0x12d3058e11ca0,0x4e69ccc08130,0xa97180c0bdaa,0xf40cc52314b,0x1c9094ed3300a,0x1262b02d009cf,0xa67240c53da1,0x1813240e11cad,0x1e13284848085,0xa64802a6a1cc],[0x20262a46272d4d640803bcdfc012b,0x40880daf399854896e22883010a3,0xc487aa0e4b587310255803d01123,0xec78e0e299095a84d2046b49023]),
(0x94e1840153043c87c670c80661b300,[0xa613dca4b020,0xa61292f71c20,0xc56280e389af,0x227a546180a4,0x1e6514070a582,0x1466140e789a7,0x221a545219f0,0x837a50b140e1],[0x41ee6b16a4a0e520c41018ee84170,0x41ee6b16a4a08311cc1014e6c4a44]),
(0x920782012a0ac15460640948079ec0,[0x14f1100941823,0x22511c04b46f,0x69208ef0b14d],[]),
(0xc80c460a8a331880610c6306141789,[0x1070a563809c0,0xeb1b1c111500,0x6e4882702d0f,0x18940e01128e4,0xe38cab4bc28],[]),
(0x9219820108cac111e1840b086633c0,[0x124129a37b820,0x646a4016284e,0x640a40d5304f],[0x1d4973165240cf68c410206504223]),
(0x9306a30663084f083186060a06701e,[0x1c5128eb0402f,0x22728c02a16f,0x1497a0a220023,0x1241bdac50105],[]),
(0x920782210a0ac11460644a49018fc0,[0x4170d2d01188,0x18a1250e0142f,0xe858cb0638c0,0x1072c18e30c0b,0x1c46802982847,0x691358e01c24],[]),
(0x92198019380b817061803d006670de,[0x125731430bc8d,0x125611c37a9a0,0x83724ac53da0,0x64624ae7a9a0,0x647152c53da0,0x225c18d33807,0x125239e36a980,0x782d4813cc1,0x836152e7a9a0,0x100794c72416a,0x1c9600640a9a2,0x4182dcd3b006,0x10553e071ac04,0x642b14f6a50e,0xe6041e812d41,0x12c7006413da1,0xe602d48141e1],[0x292471568831e668c4101c8fc109c,0x8ab7a988499ae21c610409741454,0x1d6e10de432909615a1040a541494,0x39641a4a27a1ac818e1028e544c14,0x310a7ac45499ae21c610409749054,0x3c83138eb32909615a1040a549094,0x41ee6b16a4a0e629061008f089414,0x1449191cb7a1ac818e1028e54a214]),
(0x92618019230a314666003c0067bfc0,[0xa661d2e029af,0xe9718ac53da0,0x4182dcd1b004,0xa6724ec53da0,0xa671d2c03daa,0x2082dc21b1a4,0x10053e0332c87,0x322d480c1e2,0xa6624ee029af,0x645c1e812801,0xa63b14f6a50e,0xd732013ac46,0x225c18d23803,0x6482d480bc02],[0x41ee6b16a4a0e629062080eec0115,0x3e0c3394b6904100d0549c1b80135,0xca022c413a906825cc6bcee40315,0x28400b989320e382c8d2bca680915,0x1060404a272969830cd3bc9381115,0x358a4416f3b8c101483124c3811b0,0x312e08142320e382c8d2bca682115,0x82b200653a906825cc6bcee44115]),
(0x920782412c0ac15860648a88818ee6,[0x1ae6248238023,0x1ac7248218027,0x1cc6a48238023,0x170019a728c88,0x645c187339a0,0xed1b9704900c,0x18d4b96711061,0x1ae4b20711061,0x32bceb530c9,0x1c06a603128ec,0x1a4032070b962,0x18d72481008e3,0x32a8f04b8cf,0xc0594707a8e8,0x64148b79e0a,0xa65c1e83a803,0xa682d483bc03,0x1a4039670b202],[0x41ee6b16a4a0e62904100cef00154,0x8ce20df0530ab3a5a10208700354,0x41ee6b16a4a0e628c41010e300954,0x21a2838eb328af48c81030b681154,0x41ee6b164525073144100ce541c44,0x2d4c6ba0f4a0e628c41010e302154,0x39ea341095b0e32b4410102502864,0x3e0323846530ab3a5a10208704154,0x2c8c6ba0f525073144100ce54b044])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_19 : OK 16 L17.flatten (d16_1_19.map (fun x => x.1)) := bat_ok (by decide) d16_1_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_20 : List (ℕ × List ℕ × List ℕ) := [
(0x920782412c0ac15860648ac8038fc0,[0x227246c53da0,0x226246e7a9a0,0x4e6840922983,0x322c2c83da8],[0x41ee6b16a4a0e629061008ef0008f,0x20e62b8624ad502040c6bceb8082d,0x41ee6b16a4a0e320406288e2c102d,0xc4e299074ad502040c6bceb8202d,0x39ea341095b0e32b4410101f8282c]),
(0x920780c1380b817060614c43019cf8,[0x417246c53da0,0x69131ae0142f,0x8382dcd3b0a0,0x802c12e329ab,0x1c96802222985,0x18e6a46101444,0x759a04428af,0x836941059dcc,0x30b10f6ac4e,0x80819a53a56a,0x1cb80c8d3b0a8,0x167341e828c04,0x42c12e329a7,0xc03a8a47a608,0xc782d482bc04,0x1c0624222a9a4,0x200290c76a96e,0x4103dac50d28,0xe658204428af],[0x10067360f48d68088e5628d180855,0x2d4c6ba0f30d041002549c1bc1055,0x186a4ad0c7b8ed112010149281087,0x277a16e289a649143640b501445,0x1028124cc7b8ad02e071a8a301485,0x182e10ca44ae08028ec6bcd082055,0xc90519cf5b105389a10242502854,0x8c070d8883c2469d2552cda89045,0x2d4c6ba0f4a06238026290e489085,0x39671a4cc790ad08208128ac89405,0x41ee6b16a4a0e629062080f0ca045,0x41ee6b16a4a0e629062080f10a085,0x2c6c6ba0f524e6408a1010e54b014,0x3d262b4625388b3a181040580b084]),
(0x92198019380b817061810d006670de,[0x18d724a410061,0x18a4b9e410061,0x225c18d3b806,0x1aa7260220023,0xeb818a80bc02,0x16a31c414020f,0x16a398417a608,0xa02310f6ac6e,0x41726006994c,0x103ac22434c5,0x14b398414020f,0x2000adcd39446],[0x41ee6b16a4a0e629062080ef80325,0x8ce20df053167404056a48704321]),
(0x9219830120ca0d41e185090c0670de,[0x1a7718b04ac0c,0x125635e43806e,0x83639e04a8ad,0xa96b0645bdc7,0x20931d427002d,0x20588d0428ef,0xeb0418d118a1,0x73418e115ab,0xed6396534009,0xe6a4833a986,0x2282d483bc06,0x6403dac524a8,0x323dc92a988,0x106805a752562,0xed3320b4940e,0xad032071b964,0x200398226a96e],[0x41ee6b16a30c470a4a8010de40925,0x2d4c6ba0f118e00a468214d480945,0x31237188f120ad8040a59caf00961,0x41ee6b16a30c470a4a8010de01125,0x2d4c6ba0f4a020398a4188d401145,0x41ee6b16a118e00a468214d682145,0x2cae31df05308d48c410208ac4143,0x104743d6e1994c484056c0c444941]),
(0x92c18031260a614c6c005910cf5409,[0x4f221265b145,0x12661c4e029af,0x12e608e6029a3,0x1a3732014ac02,0x4168c10615cb,0x404b88a1c0cd,0x18d7242010ce6,0x1ae4b007104c3,0x67a98723928,0xa45c1e812803,0x221b4ab6020e,0x4182dcd2b003,0x18d4b96338446,0x2811a32a56a,0x853e0530487],[0x41ee6b16a4a0e629062080f04010e,0xca022c413a8d04b98d7a0ee4011e,0x41ee6b16a4a08339841014ef8030e,0x3e04194203254d11dcc5a0514090e,0x392c6acc7509e8040a4184c080916,0x3587320414c14f181cb214348092a,0x2961130106a08728d2e798db80c2a,0x3e042a02049d4d10dcc598528110e,0x3587320414c14f181cb21434c112a,0x29621b0106a0872852e798ddc142a,0x3e042a46641d4d105cc02c5201c22,0x392d6280258de8340a409cc002116,0x180e089076952c82c8353ce342312,0x299042dee1142d398801a41d42816,0x293a186289e46b87052c81c902a,0x44d2916e30d874c0087a895ca222,0x66104e5611cb4412d7a84d4b022]),
(0x92c18031260a614c68206980cf5409,[0xc13bdac50128,0xe97182c53da0,0xe9604ce7a9a0,0x4168c10615c9,0x267a98743920,0x4d639601c0c9,0x1cd0b20338809,0xc36080b491ae,0x12e604c7029a3,0x12e6340239861],[]),
(0x920d82412c0ac15860a48a88231b89,[0x1ac1112e59c60,0x697082c03daa,0x12c6844303dc7,0x6e6882902984,0x1897044303da7,0x1c16a600628e3,0x62a0f05116f,0x1240b5ec3886e,0x1ae60ce114124,0x202a8f04b8cf,0x1c360829029a4,0x1ae6248208067,0x8101c6e33590,0x10390a66a16e,0x1236082e7a9a0],[0x39ea341095b0e32b4410102542861]),
(0x920780212a0ac15460604b48038ee0,[0x1077a966240a0,0xa43c1e60214b,0x16a2be06010e8,0x64401700b4c2,0x8533e0a580e8],[0x3e0d5396c188a4424c101c1d84268,0x41ee6b16a290c74a02310085c4348]),
(0x920782412c0ac15860848a88818ee6,[0x1cd6248218027,0x1ac1112e59c20,0x18d1396401c29,0x33c12e329a5,0x1246adc23b030,0x1cc6a48218027,0x14b43e05100c1,0xc6a5613bc43,0x226b0095bdc4,0x16e2344138190,0x1cb2340713201,0xa0328e34260f,0xa43e0610ca1,0x417314923c0d],[0x48f41e0d5180e28d8912ca240c29,0x48f4a20d5380628d671309f41429,0x18e95090d710ab83c61030d981c50,0x50d189877280f4c16429834c9409]),
(0x92198019380b816861803d006670de,[0x2068989819cb,0x642a9ae7a408,0x2232d2c83407,0x4182dcd33007,0x837a98943805,0x60724aa6bc8c,0xe0341ea1150b,0x82a96721a0f,0x10a2be0721803,0x167341e809402,0x1ac7002222d23,0x1c9600640a9a2,0x1a65890762601,0x190585076b8c2,0x607a9892b888,0x15c18d33847,0xa414833b9f0,0x644b9e06154d,0xe6041e812d41,0x14043c643a4a6,0x207018a812d41,0x41634cb4c00e,0x602a9ae7a488,0x20119ac82d27,0x10f2a96719804,0xf0598a812801,0x1cd480221c184,0x1ae6006409522],[0x40d628e65c0497148f40cc4801a5,0x409399ac440442bd4e1ac38002a5,0x3e041942032447429ae62c5140325,0x392c6acc750a000bd0520cc080345,0x31237188f1214b384056c0af00361,0x144862e0f728c4484071b44bc03a1,0x264258d38a052386f52c3800455,0x1ccc52d2e6c0620148f404c0008a5,0x40d628e65c0497148f40cc080c85,0x2a5b4c760a0e4bd0520cc481055,0x10a78256d6190f7040312816c1143,0x148961dab820ce78c4102816c118c,0x41e531001189283b98a6ac5141415,0x8ab721f06194921c610344bc1454,0x25cb530e66c0410148f40cc081485,0x258610de472907595a1040af01494,0x1d902b968235ea48c41018904188c,0x258233a0a191075b4a103cc541c84,0x18eb6b1c950e0013d05204c002055,0x25458110b73dac384031189042143,0x2a5b4c760a0e4bd0520cc082245,0x312e189503208b3840d2bcc542341,0x3dcc4c16d399042840312816c2843,0x39f03b1ab4a0c520c4102816c288c,0x4a635c958e063bd05204c004145,0x41ee6b16a4a0c52040710ce304321,0x41ee6b16a4a0e629062080f604415,0x14874a18d30a000b86f52c3804445,0x392c6acc750a000bd0520cc484845,0x20e321801289307b98a6ac5144c05,0x10ad7254b6190f81c4100ce304c24,0x248c439f05994229c610344bc4c44,0x1d6e189e432909615a1040af04c84,0x3e0c4b94b69d0530824180f608225,0x10a831dac4c04103d4e1ac3808285,0x80d5a92e640673148f404c009085,0x3e0c4b94b6990429c4100ce309414,0x25cb530e66c0410148f40cc48a085,0x1d0628c202244f829ae62c514a205,0x14896356a720d07840710ce30a211,0x2ce23388f1a14c484056c0af0a241,0x112e5b20f428c5104071b44bca281]),
(0x920782412c0ac15840e48ac8038fc0,[0x227246c03daa,0x4168d2c23dc0,0x4e6840922983,0x226246e029af,0x1ac4b96709002],[0x31a419c2052caf1250e340898082d,0x24076984142d8f190ae540cfc102d,0x392162883588b0300ef434b08202d,0x2d883b44673d444c061014214282c]),
(0x92c18031260a6148e8206980cf5409,[0x66609ae2412b,0x4d70ccc82d20,0x263a9ae4012f,0x18d718623ad20,0x1c96340330447,0x435c18d2b804,0xc31312d201cb,0x4b20ccc83405,0x1c969c460a980,0x203a9ae7c128,0xa784883c0a9,0x58102813d43,0x1ee51c864b101,0x8b280434320f],[0x2961130106a08728d2e33cdb8032a,0x31a741801289cb8254f190390092a,0x403520c52416911d8f7348b018e0,0x41ee6b16a4a0e629062080f1c1ca0,0x40c315074c1cd12de3228e58222a,0x31a941c01309cb8154f19037c282a,0x39f03a54862c833144103416428e0,0xc01395466b05022d0e7a479830e0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_20 : OK 16 L17.flatten (d16_1_20.map (fun x => x.1)) := bat_ok (by decide) d16_1_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_21 : List (ℕ × List ℕ × List ℕ) := [
(0x9219830120ca0d41e1860a0a064f1e,[0x13029d427002d,0x12b29de26002d,0x1670418d094c2,0x2282d483bc05,0x782dcd130c5,0x189680642bdc7,0xd718b022cec,0xcd032071b964,0x225c1e83a805,0x1a6039671b204,0xa74adcd0c182,0x1693942263e0d],[0x31a62b96453ce980c410208cc0153,0x106743d6e11949604056c0a500951,0x41ee6b16a4a0e629062080f201115,0x31aa71d0610d69204102bc7581151,0x2dcf41c8311949604056c0a502151]),
(0x920d82412c0ac108e0c48a88231789,[0x1cd1a48c01c41,0x2c6a56073ce3,0x19021d067016d,0x180409647b4c3,0xa43e05104c3,0x782dcd30485,0x180111e86ac6e,0x128798622b14b,0x21b14f71924,0x16260cc8691e9,0x20c21d0b694ce,0xcd21c4e5a590,0x20702dcd29026,0x123708206bd4c,0x16081d06090ad],[0x2d4c6ba0f4902031c432a0d600962,0x41ee6b16a4a0e629062080f240c8c,0x41e63b42a62dc91a0a40089541c0c,0x1409408817b9666c0e3530c04282a,0xccf491d05b4a83b0410282542868,0x3509280e452dd0105e3330dd84922,0x2d4c6ba0f4a06531c41010da04960,0x41ee6b16a4a0e629062080f2c4c84,0x25c63946a804025bda4620b584d40]),
(0x9219830120ca0d41e1860b080e0cde,[0x64724ac03daa,0x64624ae7a9a0,0x836952e02986,0xa9611c3029af,0xa92314f6846e,0x1ac1b96649ca4,0x1ae1b20649ca4,0xd3992c591d0,0x1c461523029a6,0xa970c8c53da1,0x1257106c53da0,0x1ed330833a4ab],[0x31a62b96453ce940c410408cc00bc,0x34eb424ce8314f204031148a0221c,0x19c942da78314f204031148a0481c]),
(0xc80e46028a330c80610c3346960ec0,[0x18f20c2232c0a,0x227246f39008,0x413ad2e63d00,0x8569943031f0],[]),
(0x920d82412c0ac148e0a48a88031789,[0x411a9ae4012f,0x1ae1a48c09c40,0x4c1b5e022d2e,0x1059d05204cd,0x243c8b1b0ca,0x8d639671c002,0x47201ac5a5c6,0x1ee1a98241921,0xcd732074ac82,0x8012dcd44186,0x1ea0212330825,0xe69c6920590,0x8d7320712c03,0x1f02a968488c1],[0x41ee6b16a4a0e629062080f28008e,0x2d4c6ba0f4a0a730c41010f0c028e,0x48f41e0d5180e28d225b0a24048e,0x25c7311438010b13da5604ba4108e,0x18e95010d1c1eb215c1130ddc148a,0x41ec694c8225c31054b01c7c41d02,0x25c7311438010b13da5604ba0208e,0x10223a1468140b6bc697307b8220e,0x41ee6b16a4a0e3204c5008e88222a,0x35f00a86b291c2600c83a4f002286,0xc87508c87400d2bd215b0728282a,0x41ee6b16a4a0e629062080f404922,0x206c30945724105b4e179055c4c06,0x2dc8488cc814046bce11a880c4d02]),
(0x9231830120ca0d41e2860a088c1cf8,[0x12c68c8503dc7,0x1c56906932980,0x18d2192e01cab,0xa970c8c53da0,0xac7106933da0,0x1cc694e320126],[0x2130329cf115a75802c20c2541115,0x2c644260f61c4a2b5c10185544914]),
(0x9219830120ca0d41c3860b080e0cde,[0x836952e02986,0x1097a96220023,0xa97106c53da0,0x8e61523329a0,0x1ac2380929c66,0xc5712001a1ac,0x18d2192e29c60,0x646152e029af,0xc51b9006c08c,0x1a62b20e21c03,0x853e021ac25],[0x2d883b44673d5018409290214110d,0x392162883588a03a1e66c0b081905,0x41e63b46a62dc8110a10249281d04,0x34eb424ae8314f204031188a0230c,0x24076984142d842a9c383ccfc2905,0x31a419c2052ca9419c283c8983105,0xceb425ae8314678405208560490c]),
(0x92078301260a614a60660a4803e0f8,[0x4e684091a986,0x183099e06ac4e,0x411a9ae4240f,0x183124cd7adc1,0x417a98943803,0x1ac019225b827,0x411a9ae7a4c8,0x2e68a03628c9,0x69029ae78445,0x1c268403628c9,0xd7320612ce9,0x55c1e83a864,0xa66c0235a1c7],[0x106743d6e119492b601030a5000a7,0x41ee6b16a4a0e629062080f301415,0x10071c0ca0adc22b5e84b08041425,0x34eb4248e8314f3144100c8a42207,0x3da03c12572c482194160c8142215]),
(0x9219830120ca0d4861860b080e0cde,[0x1cd2192c01c65,0x8301586439af,0x64724aa6bc0c,0x8e68c092a986,0x10d299c45b070,0x66c0853a1cb,0xa01a1c67c08a,0x1ea40064124a1,0xcd714f01ac04,0x1ac019233b88b,0x602914f6a50e,0xa0339038288d,0x32152a339e8,0x2d639674c0c3,0xa0221a65406f,0x87a9621c024,0xc32916f6b10e],[0x41ee6b16a4a0e320445018e341905,0x10ec3156d7412f1840a1202142861,0x396a2bd901892638101234df82905,0x208662e0f71cad484031284b4482c]),
(0x920782412c0ac11a60e48a88818ee0,[0x226b06923dc0,0x41735432012c,0x1ae608e908c04,0x4153dc903068,0x6c125ae79c20,0x1c1135432412c,0x381d456a4ce,0x201314f2212e,0x6c6a56273c27,0x227248c53da3],[0x360f500e923961430a21989b82225]),
(0x92618211230a3146660428a8383685,[0xa97182c03daa,0x1256182e7a9a0,0x18e6a440098e5,0x12c684c53bdcb,0x1c9684c582987,0x13ac836be0c,0x54986f7214c,0x6482d483bc01,0x201bceb4b08a,0xa9604ce7a9a3,0x201a8f04b88f,0x125704cc1bdaa,0x645c1e80a807,0x203c12e229a3,0x159de36a48c],[0x41ee6b16a4a0e629062080f340145,0x41ee6b16a4a0e629062080f38014d,0x2d4c6ba0f3902931503008f040345,0x41ee6b16a4a0e629062080f3c0949,0x25cb530e66c1e428c28008ac41115,0x41ee6b16a4a0e629062080f441145,0x41ee6b16a4a0e629062080f481415,0x2d4c6ba0f4a0e629062080f3c2149,0x41ee6b16a4a0e629062080f4c2309,0x3dcb4414c1148169cc30241ac2849,0x41ee6b16a3902931503008f044145,0x2d4c6ba0f4a0e629062080f4c4909,0x2d4c6ba0f4a0e629062080f489015]),
(0x920d82412c0ac118e0a48a88231b89,[0x1ac1112e59c60,0x1ae1a48c01c41,0x436250f7280d,0x18d708e022d23,0x1a47320712c03,0x43639006a889,0x202a8f07b8c9,0xc02c1e80ad47,0x1407a0261c0a2,0x200599a728488,0x5341e83ad41,0x1c069c6c81121,0x1821b5e022d2e,0xe6a6011a8e2,0x6013149439e4,0x21b14f2250e,0x832d4f808a4,0x69139ea6040d,0x76c121595c4,0x190111ae41c6b,0x57992141d4b,0x1c06a601628e2,0x46350b1c04e,0xc189a47adc8,0xe4b5413c06c,0x20524c571de3,0x607882a63928,0xa0328e17a608,0xc5041e83ad41,0x60788294354c,0xc5041e83a961,0x260d68491ed,0x1cf4a9832a041,0x2060148b51d01,0xc208ed42dc3],[0x2d4c6ba0f4a0a730c41010f10028e,0x41ee6b16a4a0e629043004f2408ac,0x41ee6b16a4a0e629062080f500d50,0x2c8360045399417b60e42481c142a,0x41ee6b16a4a0e629062080f541512,0x41ee6b16a4a0e629062080f5c1950,0xc0e315074ad501058d23ce84222a,0x41ee6b16a4a0e3204a6008e9c222c,0x1026031e872c454a8ed80c9b02286,0x148038983404c97b60b538de02312,0xcc97910a5b4ae3b0410402542868,0x41ee6b16a4a0e629062080f6c2950,0xca4381c640449535707b0db04912,0x4096356a720e280cc523ce5c4950,0x2dc8488cc810056bce11a88084d02,0x41ee6b16a4a0e629062080f704d10,0x2dc8488cc810056bce11a87d44d40,0x20ac125a77041053d633106bca08a,0x28e4589a97141063c614185f0a08c,0x116e315e7081421a5ac820ec8a20a,0x3dc659d8a82482080a3434ee0a20c,0x3e05638880a8021a5a659cec0a282,0x29a3101215b9e629207430e48b005]),
(0x92618211230a3146660428a838168d,[0x1257182c03daa,0x1256182e7a9a0,0x169ca958dd0,0xc12b14f7012d,0xa9604ce7a9a0,0x18d4b96730825,0xc16250f6a8ae,0x1cc6a44009cc5,0x12e684c53a990,0xeb0418d20443,0x262b9e90314d,0x1250b14f6986e,0x1a07320232ce9,0x18e4b40730825,0xa9704cc53da3,0xc14b9ea620ad,0x6259030428ef,0x20702dcd18444,0x53250f60d4e],[0x41ee6b16a30c4929107004f380145,0x82b20065339e78254c434ee40345,0x41ee6b16a4a0e629062080f581491,0x41e323408625cb508e6284a401c11,0x2d241a980408af399ae8044d42341,0xca022c41339e78254c434ee44145,0x300a19169408af399ae8044d44941,0x41ee6b16a4a0e629062080f684c11,0x2d4c6ba0f4a0e629062080f589091,0x2d4c6ba0f4a0e629062080f68a211,0x10d20e0f625cb508e6284a40b011])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_21 : OK 16 L17.flatten (d16_1_21.map (fun x => x.1)) := bat_ok (by decide) d16_1_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_22 : List (ℕ × List ℕ × List ℕ) := [
(0x920782412c0ac10a60e48a88819ee0,[0x22735432012c,0x4e0b54960064,0x6c4b5e270027,0x4153dc943060,0x490b9ea6806c,0x4e0b5432012c,0x6e6a6000a8e2,0x227248d50183,0x226b06943dc4,0x460b14f72504,0x200390ab720cd],[0x41ec694c8225c31040a59c7bc1d01,0x40c103d0e6296410da549cdec2829]),
(0x920d82412c0a455860a48a88031789,[0x18e1a48d09c40,0x476b0cb70089,0x411a989039e8,0x8d732071ac02,0x2591e868ccc,0x411bdc94158a,0x1031d0568564,0x62a0f07916a,0x891358e59c66,0xa41461325f0],[0x320f2a9cb1892d39900204f3c008e,0x31037004683da1224aa59cda8028e,0x48f4a20d5380628ce262c9f4048e,0x34024254e8056c2bc67310c00088e,0x2c8360045399417b60e4a081c0c8a,0x41ee6b16a4a0e629062080f641322,0x41ed61c04315c91056a40c7ac1d02,0x2dc941d8680d4d2bc41010c08208e,0x102241d468140b6bc697307bc220e,0x18a07214983c475b5832045a82286,0x277a16e2892d3286c810b50408e,0x202232d4c7a40d2c0677104e8480e,0x1d8b23db01054e415201985b44886,0x2507688c383dc553160204f4c4c02,0x106d309c95140f5b02782055c4c06,0x41ee6b16a4a0e3200c5104e404c0a,0x34a40a92b301cc3890f80ce344c82,0x1cca615c920c101056d7a08144d02]),
(0x9219830120ca0d09e3860a0a064c1e,[0x64735453012c,0x836b0a933dc0,0xac490ed181cf,0x6453dc9030a8,0x126695833bc8e],[0x40c103d0e629636a4a2390dec1115]),
(0x92078301260a614a40e60a4803e0f8,[0x41199e07310d,0x1cd1192c01c23,0x1c2684091a986,0x10a1be0511001,0x1266b0613b84b,0x2270d2a6bc06,0xc97340c12ce1,0x5241ea38d0b,0x1ac339670a402,0x2002a0eb51883,0x963ceb09482],[0x1af1a20c5b88a38925098f581511,0x34eb4246e8314f314410108a42303,0x2507690455a98e7982080cf402309,0x3da03c02572c48219436247fc2311]),
(0x9261801923093146660038c8783fc0,[0x1a7639624c025,0x12c734e230025,0x22734ec02d30,0x603920b7a04a,0x41634ee0412b,0x2271dac02d30,0xeb08d8083c44,0x20b189000b487,0xed7080c0ad30,0x12c038222b4e6],[0x292471568830e313cc10348fc0147,0x186a4ad0c7b8a101da22409280345,0x360e79d066296310405224be00c43,0x218b4a8c37b8a101da22409284145,0x12066a9672b9231040f4308a04c41,0x20c77b9b06296310405224be0a043,0x2cea698902b9231040f4308a0a241]),
(0x92318301218a154363060a180c19a9,[0x1a1732064ace5,0x411c1ea3810b,0xa4731496bc06,0x1cc2992d01c81,0x2d31cac581d0,0x1a061c89589c6,0x2d339672c180,0x4058da77a608,0x18d301c55a487,0x1ae019253b090,0x44944f6a14e,0x4080da752568,0xf1212a1948b,0xa4639e93280d,0x221a0eb79a0a,0x1a13320b280ee,0x1a071c8980986,0xeb04186185a2,0x1071c1ea1182b,0x7834623256e,0x85724cc53da0,0x85624ce7a9a0,0x42a50a689ec],[0x41ee6b16a4a0e620c41014f2000b1,0x2d4c6ba0f30c414950021cde002b1,0x2130329cf115a702d8418425404b1,0x1409408817b97019dac328c0408b1,0xc87508c87400f0a4ac6ac7280c31,0x100e31d012ad426b06f824dec0ca1,0x1022424a07b97019dac328c0420b1,0x2dcf0aa0c3010349447234d302845,0x41ee6b16a30c414950021cde040b1,0xc90519cf5b0ed008a94041e84c11,0x41ee6b16a4a00731483104d544c41,0x39ea34109115a702d8418425480b1,0x190251c647400f0a4ac6ac728a031,0x2027338802ad426b06f824deca0a1,0x39e6540645b0ed008a94041e8a211,0x2d4c6ba0f4a00731483104d54a241]),
(0x92078301260a514c60660a4803e0f8,[0x6d3396713201,0x1827040933da3,0x22719436200d,0x41619e37200d,0x1cd3018282427,0x123500222b1cf,0x411bdcc524c8,0x18d301c13a44b,0x2253dc91b008,0x4163809329a3,0xc07346c3ac50,0x4e60409329a3,0x1cc1192d19c20,0x75b4a43260c,0x80815a74256a,0x411a98e7a4c8],[0x31aa71d0610d69815e101075800a7,0x340910dca7b0d0290283ac8440c25,0x196228cea721af64121010bac2814,0xc492b160341e1220ee6a8f684c05,0x3943125a07b0d0290283ac844a025,0x2c0c2a462341e1220ee6a8f68a205]),
(0x901ea28663080f083186063a667000,[0x641298f2a020,0x2223caa0386c,0xc53ac22801cd,0xc559c22831cd],[]),
(0x92618211230a3146622428a8383685,[0x1257182c03daa,0x18d3396229c09,0x12c684c53bdc0,0x1256182e029af,0xc14b9ea680ac,0x207260760da5,0x201a8f07b889,0x267152c03daa,0xa9604ce1a9af,0xd71ccc82d22,0x160388706a08c,0x17260728daa,0x282dcd218e8,0x1c9684c53a990],[0x20620b0c06948972e0f3a8da80949,0x1cc85b14d2bdc18080920c6f01115,0x30c83a4a01902f135ca82c7e81145,0x39006ac2748cca7c0a2230b502149,0x28a03302b20dae7c12241c55c2309,0x3dcb4414c1148169cc30241bc2849,0x2c41600833994e83d254348144909,0x1408089476112e59a0f68c4d84941,0x41ee6b16a4a0e629062080f749015,0x41ee6b16a4a0e629062080f78a211,0x50d2920f625cb50ce6008accb011]),
(0x920782412c08d11a60e48a88818ee0,[0x490b9e36814c,0x417248d1818a,0x1c8091406404d,0x227248c1bdaa,0x416b14923dc8,0x1a4639670c002,0xe85c18d28086,0x1090b9ea6144d,0x18d0912e41c40,0x4e0a48d50183,0x2060148b520e3,0x224bdac52003],[0xc4d299e9538e45b201020580028b]),
(0x92318301218a154362260a080c19a9,[0x242b9ea3012c,0xac224ce005af,0x20901d437044d,0x1262b98d01c81,0x1846812533dcb,0x1cc2992d09c80],[]),
(0x92618211230a3146622428a838168d,[0x189684c53bdc0,0x125704cc53da0,0x264b14f700ad,0x1ae0b20728809,0xc37a96448105,0xcc681255bdc2,0x12c704c503da7,0x12e684c53a980,0x14f1948849801,0xc37a1252014b,0x206100886a96e,0x125604ce029af,0xe05c18d20443,0x1a43b96261a09,0x1011d0470d6d],[0x25ca594206190468a0f19c82818b0,0x41e42b42859ccc50d2e008a301c30,0x41a143c45618e05b883524b142328,0x299042dee1148069cc30a41a4282a,0x34034888143970395867a8a7028a2,0x140341d864b950134817ac7cc28b0,0x14033a1864b950134817ac7c830b0,0x8af4020d618e15b883524a244928,0x3469215ca38410409867acb704d20]),
(0x92078301260a514c40e60a4803e0f8,[0x223310373c0d,0x1c2604091a9a6,0x1481be0509002,0xc963441381cb,0x18e1192d19c20,0x411818e534c8,0x13021d406b8ab,0xeb034a43260c,0x1287a96411401,0x102a0eb1988a],[0x41a13bc45010683396a624b202309,0x350380889618aa7ace10388882950,0x82b235c829cc01c1ea624a984d01]),
(0x92078301260a514a60660a4803e0f8,[0x22719436a00c,0xcd639670c002,0x227a98943803,0x687a9650c002,0x227246a6bc0c,0xcd7320712c01,0x803ad2c2bdb0,0x10f00c8512961,0x41639e93280d,0x1139ea60d26,0x22731496bc06,0x60b9036c04c,0x22019436b90c,0x12c6802223dc7,0x1200b14f6904e,0x20139034a8cd,0x10a1be0509002,0x1603418d410e3,0x2003adc628da4,0xc6a56413ce1,0x1287904c53425,0x80815a74256a,0x16e6984138d90,0x41301cd42583,0x20f2a12a58483],[0x114e8092c1aca67a1a101cb6c08a3,0x140c6b828228e9341e21acf5c0ca1,0x14493a0837b9506b0c102cc2010a3,0x140c73428228e9341e21acf6c14a1,0x41ee6b16a4a06729841010d942350,0x1502819a960cea7ac810388842950,0x104f38e0d004a83396a624b804889,0x82b2160f69cc01b90a624a944909,0x3409089ca7b0d0290683ac7fc4c21,0x2181281ed388ca22c6e4c0f184c81,0x110c734400a8e91c1e532ce9890a1,0x39633a0a0790306b0c9128a9ca025,0x41e26b02830dc7514805a4f78a205,0x41ee6b16a4a0473148100cd6ca244,0x18ef50864434a95c181038d98a310])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_22 : OK 16 L17.flatten (d16_1_22.map (fun x => x.1)) := bat_ok (by decide) d16_1_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_23 : List (ℕ × List ℕ × List ℕ) := [
(0x92618211230a3106e60428a8383685,[0x2c4b5e03acae,0x181498ed2adcf,0xa66250f6a80e,0x2820c0a5960f,0x11a8f07b889,0xa66012e7a9a8,0xb220e21b20f,0x281a9642be00,0xa04986a721ec,0x1ae01ca980582,0x207260728daa,0x645c1e83a801,0xa04b146721ed],[0x1ccc52d2e6c1e428c28008ac81115,0x41ee6b16a4a0e629062080f7c1145,0x314b0c1cf411a3024c7288e701415,0x41ee6b16a4a0e629062080f801541,0x41ee6b16a4a0e629062080f842145,0x35013408f01ca34b14e5889f42149,0x2507680c483dcb1894c094e402309,0x3e041942051d666892e4305144145,0x41ee6b16a4a0e629062080f884415,0x41ee6b16a4a0e629062080f8c4505,0xaf41e0d5392361882584c188215,0x314b0c1cf411a3024c7288e989015,0x41ee6b16a4a0e629062080f90a211,0x10d2920f625cb50ce6088a6cb011]),
(0x92618211230a3102e60428a838168d,[0x1ea28cc809009,0x1814b5e072ca7,0x207260750da5,0x20c12dcd400e4,0x18a28ccf4910e,0xe082dcd18824,0xa97182a6bc0c,0x19011d0472c0d,0x1608102343ce2,0x180591a2418ef,0x16081d0468861,0x35c1e43a901,0x109790a65b143,0xa47a9864b903],[0xc0b6904153925640e67a0b0818a2,0x25ca584a0619026920f19c81c18b0,0x3da41c10c72d47080a2324e7c1c90,0x4c9788072216c6c1c32a8cfc282a,0xc0d5904153925640e67a0a7028a2,0xc05530e65b90d240417a47e028b0,0x1862680a483dc85a8e90b01c84928,0x2d4c6ba0f2902930d07008ea04948,0x1ca209a004a1af52c64730db84c90,0x20e3131616948971a0f028efc4d40]),
(0x92618211230a3142e22428a818168d,[0x2a196004b90f,0x667a96448105,0x26516097b5c8,0x262a9ae78128,0x1c04b541640a7,0x6a0be0849005,0x65b10f1148d,0x1a03b9620c189,0x1059d0368482,0x6f401452242b,0x1c069ca913030,0x1280954f6986e,0x120094ee7b1a3,0x1450a50f71860,0x8d11cce8258b,0xc76092d2380b],[0x1aa40d6e289f038584324e0014b0,0x4455a08900e0f629c669cd4c222a,0x298082c663a5046bca2704da422a2,0x3da04c0272988e6216250c7a822b0,0x1862684a483dc85a8e90301c04328,0x663a82273ca8635305906dc44b0,0x106b689c851401640e67a4b504c30]),
(0x92c18019260a514c688039806ddc20,[0x226346e5c120,0xc33bdcc4012a,0x4182dcd23005,0x1a31398901c30,0x1ac480223adc6,0xe9339ea68c0c,0x838140813d41,0x120731470bc62,0x12e6b14710cc1,0xa45c1e812801,0x667a989438e0,0x90280224356a,0x1cf48cc712981,0x206888b7160c,0x63bdac52d28],[0x8ab7a988498e3736010109740117,0x277a16e2886c33609228b500315,0x29091c1cf62ca231c8103416028c4,0x31037004683caa2056d3a4da84115,0x2c66700503a989785a42a063c4815,0x41ee6b16a4a0c520c47004e50a205]),
(0x92c18031260a454c68206980cf5409,[0x1a270ccc02d30,0xc13a98e78128,0xc179caa4b90c,0xe9639e16a806,0xc31308b481ae,0x1a23308b48c0e,0x1897342031c62,0x1c96b147184c2,0x4d1b08b71809,0x164140c01a1a5,0xc149c0a7a1cc,0x1400be0549107,0xa08102a13d03,0x855c1e81a802,0x401b4a46416e,0x8582d4813c03],[0x29621b0106a0872852e33cddc032a,0x41ee6b16a4a0e629062080f9410e0,0x31a849801389cb8154f190378112a,0x186012cea205102b98d7a4e1014e0,0x258d29d460805022d0e78c7a018e0,0x248380045619ae785075a88201ca0,0x39f00254862ca4398620b414828e0,0x258d29d460805022d0e78c79830e0,0x30c83a401289e46b8705a881c412a,0x41ee6b16a4a0c520ce0104e3c4c22]),
(0x92618211230a3144e62428a818b286,[0xc50a9ae78128,0xa953dc61b020,0x1813144d481cf,0x1813244d7adc5,0x1262b9ea6002d,0x1ae4b026008a7,0x1e53250a60c20,0x25329a9401cf,0x181498ee789a5,0xa1329ae7c128,0xc553dc903028,0xa67240c0bdaa,0x1a063962340e5],[0x154c7016d40c8249e0f09851010b1,0x3d2034065531686b82221c4e82229,0x40a043c6d2044a5b8c76247bc2309,0x20e62a462641ee6916a004f8ca301]),
(0x92c18019230871466a0038c267fc00,[0x41634ae5c120,0xab111801bc30,0x1a5726023802c,0x4182ca36b080,0x1c961c060a9a5,0x125039e70b142,0x8382d480bc02,0x3241e812d45,0x127339ea6940c,0x63bdac52d28,0x2e115ac81d23,0x835c1e812801,0x1ac4802232dc7,0x1c96b04139406],[0x1d6e10de4328ad82121030a540117,0xcc3b60f1a0444954172cd900155,0x1028124cc7b8e3515a05c0a300315,0x3e0c3394b6a0e208c09290dd80855,0x41ee6b16a4a0c520c47004e484115,0x1cca182045b8ad784484b08084815,0x9446b20f19cc9704055a04c4a051,0x2cea690501b8a64840f4308a4a211]),
(0x92c180192608514c68803980eddc20,[0x1c96b14708cc2,0x6d708e908190,0x410412e2b464,0x416346e5c120,0x12c1b9e709802,0x1a31398981c20,0x41732006ac69,0xe96186f7280d,0x22801ab1b085,0x10095c32284b,0xa7986743924,0x12e0314710ccd,0x41834ab0308e,0x80594c8129e1],[0x10665c1ee514e2625a1020250110b,0x10665c1ee514e0625a11202541129,0x3dd05a924414e0619a110c2701c21,0x96453a0f19cad6192102088494c0,0x41ee6b16a4a0e629061008f98b0c0]),
(0x9261801923093146680038c8783fc0,[0x12e634e228026,0xeb111801bc30,0x833c1ea12001,0x3241e83ad42,0x41634ee5c120,0x16e034222b206,0x97314513cc1,0x70b89062849,0x8381d0a0bc02,0x1cc6a44131c05],[0x2dae21e05629e31212101852c0c07,0x186012cea20528815cc6bce101415,0x352a61a075b9e520403120b649403,0x904818a71bdc96040d52c41c9411,0x41ee6b16a4a0e628c41010fa09490]),
(0x958180614c04cc99d87300c79e001e,[0x4f0a548280e6,0x224be06380a8,0x227a548280e6,0x1483b9e26002d,0x490be06380a8,0xc582c4923c03,0x6482dcd2b006,0xe8539e16244d,0x20f124c542c27,0xe87280c13da1,0x1477202263c0d,0x10a71c0c0bda2,0x645c18d2b806,0x1477206c13da1,0x140439ac090e2,0x1ca600e8205a3,0xa65c1e920403,0x1ae600643c148,0x6022dcd2c186,0x830418d32dc5],[0x360e79d0c50c41014864acbe011c1,0x41ee6b16a4840732043214e544215,0x41ee6b16a4948838c41018fa8421c,0x316d73e0a48c4732081014edc4a14,0x220a5bda96040520c473386484cc0,0x19286c18752dc31040523cb7c4d40,0x41ee6b16a49cc520c41020ff0a003,0x41ee6b16a49483120c101cee8a007,0x3dc68216d6148950c4101cca0a013,0x41ee6b16a4a0e520c41018ff4a043]),
(0x92618211230a3106e22428a8383685,[0xa90a9ae79803,0x143785042c009,0x1ac3396229c09,0xc56250f7280d,0x1814b5e672ca7,0x1202858d79dc3,0x10591a740443,0x1c36a601628e5,0x1a7039620b209,0x1ac718e22ac09,0x6a785004c0a4,0x10022d4f11870,0xc56012e7a9a8,0xe6a6012a8ec,0x1202b86131d4d,0x533dca4052c,0x6a0be044a005,0x482c2313ce8,0xb609e8390cd,0x262dcd440e6,0x1c063525104c7,0x1c02a5ac09cca,0x190135063956e,0x833c4b51185,0x9094ed1b1ca,0x353e080ac85,0xe0b549398b0,0x45c1e83a862,0x14008de522130,0x1ee2982a61128,0xf50cc80aca9,0x1e050cc80aca4,0xf3212558d4c,0x4082dcd218e8],[0x41ee6b16a4a0e629062080f9c0d44,0x94e3052c2be006a16321cac81115,0x8c7805090146d73d4b230eac1544,0x54e8092c23cc7035632a09ec2149,0x41ee6b16a4a0e530c81008e94222a,0x106d5860053922614e67a0b8c22a2,0x314b3c00f0a1a4198a24b8f8c22b0,0x38c14b48b3818a83c451a04e82309,0x1862684a45a98883ce90381c04328,0x253248b79d4c1c04e434e5c4544,0x4124580a3628ef105c66a0f144944,0x10b01a9e770128099826acdc84948,0x34c21a82b015cf41e09230f5c4d04,0x106b689c864001514e67a4b704d20,0x106b689c864001514e67a4b784d40,0x82f519cb0348541e091b0e989015,0x408c03da83882b329c349486ca0a2,0x2c2c10d074c1ed718a4028f18a222,0x1409609016a96371a0f390f70a282,0x39613a04d5020f618832a4aaca290,0x15cf402091056a19da6610f5ca2a0,0x41ee6b16a4a0e629062080fd0b011])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_23 : OK 16 L17.flatten (d16_1_23.map (fun x => x.1)) := bat_ok (by decide) d16_1_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_24 : List (ℕ × List ℕ × List ℕ) := [
(0x92318301214a194363061a180c19a9,[0xcd0b2072b960,0x1ac31c8e0a40b,0x1ac714e020526,0xcd385c05960c,0x170384436a006,0x1247144a6bc0c,0x265b5003960c,0x1a231c8e5a590,0x185235e03052e,0x2b31d1060c0d,0x10953dc51b082,0x20f1a0e11196a,0x85639e96a806,0x1207118553da2,0x853e0222c65,0x20058443320ed,0x124039ea6144d,0x892b9ea6880c,0x165610267a1a9,0x20b09d0368806,0xf40c825a541,0x170380261a1a2,0x169384436be0c,0x876b970488cc,0x132cac83da8,0xd3b82661609,0x4040c8a825eb,0xa408a4839e3,0xf1a12a59441,0x18d3992e59001,0xcd0396723205,0x1040ccb51c22,0x1ac01c8e59921,0x5610264a1af],[0x2d4c6ba0f30c414950021cde402b1,0x8a780d4c6bc24580c9438e3c08b1,0x3da03c12572c480b0c41a88140945,0x3c830c0ed281023394c4aca140ca8,0x2507690455a98e041e6184f400d42,0x3da03c02572c481b0c44a87fc0d44,0x41a13bc4501068530ce4acb201542,0x41ee6b16a498a820c4101c0801911,0x489188cb7400f3a8ac6a07441c28,0x1c802a5a852dc178c50618dd820aa,0x41e522c4169cc05306e4a0a943142,0x41ee6b16a4a0e629062080fb040b1,0x3e0733965531a820c410248984145,0x1862684a85a98e241e049cde44815,0x35e181006114e3429895b8e3c4831,0x25076988383dcc0ad42280fb04891,0x2dc8488818140f19dac3287c84941,0x1408089ca7907049dac32ca144c28,0x296e284623900963510798dd84c42,0x41ee6b16a4a0e629062080fe44d01,0x1a943d865b947188a40c0a884d40,0x25076988383dcc0ad42280fe480b8,0x24c56a06283dcc02d4121c0809031,0x2d4c6ba0f4a0e4188a6004f40a02a,0x2dca41c450352f0b0c41c0a88a0a8,0x40a04bced5b9023102c1a87c8a0b0,0x39623a1867b410484a41a87fca228,0x39623a1867b4101a4a40a8814a230,0x298d320627c0ee02ca1224898a290,0x833a1868342f488ae52cb20b00a,0x34e62018383cab4882e520a94b042,0x3dc63c0a95310b10483034ef8b140]),
(0x92618019230931266e0038c8603fc0,[0xc92b9ea680ec,0x6482d480bc02,0xc56250f7280d,0xed7260230025,0xec4b9e6080a2,0x415c18d23803,0xa64b9ea6a0ec,0x16a79d0434065,0x1267140c53da7,0xc50314f7250d,0x608102241d6a,0xc5031496bdc8,0x125339e76854c,0x64382027ac2a],[0x82b21600539ed60ce9418a7c0155,0x82a21600619ed58d274389f82055,0xc4d299e953a01011674305804145,0xcc9291f041c4a6840e62c544a051,0x3d4c4b966390a868c410408c4a250]),
(0x9261821123083546660428a8383685,[0x281be0b50085,0x1a138189595d0,0x201bceb53089,0x835c1e83a801,0xa9339ea6840c,0xd708a682187,0x10150ccf82ca4,0xa93314f7040d,0x2078d8959ca4,0x201a8f07b889,0x150dc921cb0,0x1a0608a65a1c7,0x6482d483bc01,0x1a0732074ac46],[0x41ee6b16a30c4929107004f440145,0x408291f050d69688ee3305280345,0x30c83a4a07b943134815c07e80545,0x41ee6b16a30c4929107004f7c0945,0x20e3124a072d4c69a0f090ef40d41,0x2d4c6ba0f30c4929107004f7c2145,0x21cf09e092886c3100b5341a02849,0x3e042a02050d69688ee3305284145,0x41a83bc055392361882584c1c4415,0xc4929907641ee6916a004f784c05,0xc492990772d4c6920f004f684c09,0x41ee6b16a4a0e629062080fa44c11,0x41e63b0602044d2a56e52095c4c41,0xc4929907641ee6916a004f904d01,0x14093a1867b943134815c07e88145,0xaf3a20d5392361882584c1c8215,0x2dc941d8680d42034af204c148415,0x140910d0772d4c69a0f090ef4a141,0x20e62a462641ee6916a004f78a205,0x20e62a46272d4c6920f004f68a209,0x2d4c6ba0f4a0e629062080fa4a211,0xc0c39a0f2044d2a56e52095ca241,0x20e62a462641ee6916a004f90a301]),
(0x92c180192308710e6a0038c267fc00,[0x222c12e23403,0x60241e82ad42,0x415c18d1b804,0xcc69d684bc0e,0xe9718aa63c0d,0x222820372c89,0x8302ca17c048,0x648150a13c01,0xc4b5e612ce1,0xcc035e849d6e,0xe9700cc53da5,0x38104151568,0x6022ca178a08,0x83015615404f,0x60215705082f,0x8382d480bc02,0x4102ca36c08c,0x22034ae5c12c,0x1057ad433c086,0xe64b14d7a1c0,0x201418d2adc4,0x11412e5b4a4,0x74a98f2a0ce,0x1a05b20143846,0x1202b9e70b142,0xc07a1275b54c,0x1805b5e60a502,0x1a35b20243826,0xc76250f6a80e],[0x41ed72408628c759483104f1c0155,0x258233a0a191a57a0e102cc540907,0x41ee6b16a4a0e601483104f1c0c25,0x18a2541af1a169730e10105701107,0x248380045619ae53c283ac8201425,0x24901b146015cd13c283ac8202055,0x18aa10dc883d2b6b0e10105702807,0x15cb5098148203434e433c9304055,0x15ca5a50010470634e433c9304425,0x2d4c6ba0f4a041018a7190ee04905,0x2d4c6ba0f4a0c71148100cf9890c4,0x924315cb1c0e87840c6a89749421,0x92620df02ad077040c6a8974a051,0x2d4d6244873ce68148100cf98a224,0x9843152b1b4f07040f5204bcb021,0x98620dcd2ae074840f5204bcb041]),
(0x92618211230a2546642428a81832c6,[0xa133dcc4012a,0x2d71cc980182,0x1262b9ea6840c,0x1a061ca958dc2,0xb40c507b485,0x18094871887,0xf1a12559944,0x382d483948d,0x2d7092c018f0,0x107241ea10c2b,0x1cc698e228409,0x1a17320730809,0xa133dc903148,0x19011d046ac2e,0xa04bdac52cc3,0xb388706208d,0x1c603149104ad,0x1f0220e21ac2a,0x120714ed30d8a,0x4909cce23590,0x186039e9104ad],[0x41ee6b16a4a0e629062004f4800a3,0x41ee6b16a30c4929107004f580149,0x30c83a4012886f235ca5c081c02a3,0x3e0c3394b10c0d39109094e000349,0x314b0c1cf411a3024c7114e7008a3,0x3dcb3414c38ca468528008f640949,0x39f00ad8a411a3024c7114e9820a3,0x250c52cae6c1e730c410109582223,0xca43818683dc85a422534d6822a1,0x29621b0106a1243942f338ddc40a3,0x3e0c3394b10c0d39109094df04149,0xc4929907641ee6916a004f584809,0xc0d3890973e0c3114b094e00480b,0xc0d3890973e0c3114b094df04849,0x1481389c35a988824067b4d2848a1,0xca469d2883dcb3054c008f644909,0x82d31e0f615cb50d2801096c4941,0x2d4c6ba0f4a0e629062004f7480a3,0x3dc85c02200ca43a586534d68a023,0x298882c06114813a5c37b4d28a141,0x20e62a462641ee6916a004f48a201,0x86f215ca4b0c83b4015c081ca203,0x11a3020c75b9f00a58a114e98a221,0x21243b42f6296219410338ddca241,0x20e62a46272d4c6920f004f74a281,0x11a3020c78314b0a5cf114e70a301]),
(0x92618241218a194365040859189b89,[0x14b43e0228061,0x18d718e928081,0xce6948902981,0x1ac714e032d21,0x18a29809711e1,0x1ac29cce0912b,0x14803e0328826,0x121299ae5118f,0x62041e83a964,0x1ae618e42c121],[0x4cf189cb21d2a015a86409b82225]),
(0x9261821123082546642428a83832c6,[0x1266142f6a80e,0x1267142a63c0d,0x470418e5b424,0x1a17320730049,0x4441ea58462,0xa1be0448505,0x1a061ca910dcb,0x1cc3342249c05,0xc9639e12a80d,0x18a724a60bda7,0x2d7244c518f0,0x2d71ccc82440,0x13b89062849,0x2070086b0b48e,0x20201d0b0b48e,0x2013890328ec,0x2d7092c818ea,0x1498ee7898a,0xa43e0428466,0x1ee5142643123,0x12e03146684a7,0xce0244c505a5,0x1a1718ec52450,0x4961ccd0c16e],[0x41ee6b16a4a0e629062080fac10a2,0x250a141ee690260158b38c1e810b2,0x41ee6b16a30c4929107080fac1144,0x250a141ee3316d0148138c1e81154,0x41ee6b16a4a0e629062004fb414a2,0x41ee6b16a30c4929107004fb41544,0x41ee6b16a4a0e629062080fc018a2,0x41ee6b16a30c4929107080fc01944,0x41ee6b16a4a0e629062080fc41c10,0x316d19ca28250a011ee3042441c12,0x32097a90702c41290c3734f241c14,0x41e52340859ccc5092e184a141c30,0x316d19ca253dd0011283042441c50,0x32097a9070986029162734f241c90,0x41e523408625cb508e6184a141d10,0x41ee6b16a4a0e629062080fcc30a2,0x1ccc52d2e2050d28e0f008a5c30b0,0x1ccc52d2e6c1e428c28008a5c3114,0x41ee6b16a30c4929107080fcc3144,0x41ee6b16a4a0e629062080fd84809,0x418a1bd6e29d01489a4018fbc90a2,0x418a1bd6e0b485488e8018fbc9144,0x41ee6b16a4a0e629062080fe0a201,0xa4820e9534430b1cb798d54b022,0xa4820e91b96a0b1a2798d54b140])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_24 : OK 16 L17.flatten (d16_1_24.map (fun x => x.1)) := bat_ok (by decide) d16_1_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_25 : List (ℕ × List ℕ × List ℕ) := [
(0x9261821123083546622428a8383685,[0xa9504ce7b003,0xa9784cc1b80a,0x18d3396229c09,0x1430be042a009,0xe485a754185,0xf2986862d49,0x143785042c009,0x1ac718e22ac09,0x71418e205ab,0x1250bdcc1980a,0x125339ea6840c,0x822d4f81862,0x2d4b86a640a7,0x150dc921cb0,0x662bdac52d28,0x64041e83a961,0x66b10b4bc45,0x1a202dc743206,0x2878cca5c0a4,0x1601218683da4,0x20021d411386b,0x1c06b20728449,0x1e01a12a598a4,0x92982a6b9ec,0x14028503741e9,0x1a071ccc82d22,0x3241ea3850b,0x602202a7960b,0x801c1ea3850b,0x57a5060b543,0x406adcc41cd0,0x9714e168d86,0xc4b5e63acae,0x5484cc539e3],[0x3541440cf491c05b0471949640945,0x8c7805096a96073ca3610eac0d44,0x182a13db05b88349d0c01496412b0,0x41ee6b16a4a0e629062080fb41494,0x41ee6b16a4a0e629062080fbc1544,0x2dc07a4413208a2c0e36b0d9c222a,0x82d22e005392560ce67a0b2022a2,0x41ee6b16a4a0e629062080fc822b0,0x418653c0d105091ace5238d902849,0xcc3b60f1a0241154b4b8d9042a2,0x186e225f00218a105653b4fb044b0,0x254988b79d4c1c04e434e584544,0x80e385692910d30df0530d9c480b,0x41a13804b625cf518832a0b204849,0x2dcf1aa0c29d01489a4300fc84941,0x106a63c10439613984d494ab44c14,0xc8953d0d140060ace5638db84c28,0x82b235c85400560ce67a4ab84c30,0x106a63c10439613984d494aac4d04,0x82b235c86400550ce67a4aa04d20,0x82b235c86400550ce67a4ab44d40,0x2dcf1aa0c29d01489a4300fbc9094,0x2dcf1aa0c29d01489a4300fb49144,0x20e62a44172d4c68e0f010eac9290,0x3dc35c0c91310701481534fb0a141,0x21243b46f0820c1154b338db8a203,0x39613a04d5020f618832a4aa0a211,0x39613a04d5020f618832a4ab4a290,0x39613a04d6020f518832a4ab8a301,0x10a112c061a8e87b930634e58b090,0x1431408f3adc943586094aacb210,0x1431408f3adc943586094ab4b300]),
(0x9261821123083546602428a83836c4,[0x1cc4b42730805,0x16e6b202280e6,0x2b21de013070,0x1226b20770566,0x6053e0448505,0x16a40cc583c04,0x1ac718e502d22,0xa7942933868,0x11a8f04b88f,0x57ad2c434c3,0xe0805ae22443,0xc339e9104ad,0x1f020c474056a,0xc4b9a6088a7,0x9639e50a8c7,0x16012186815a4,0x801ac30408ef,0x13b8904a84c,0x60228e17a608,0xe3244c505a5,0xa04986f6214e],[0x1aa40d6e289f038584498e000c2a,0x41ee6b16a1948911907004f540c54,0x41ee6b16a3082928d07010e641454,0x15674b5c33418a408207908e41c50,0x80e385692910d60df0518d884c0a,0x26037a147590a1138066b0e584c14,0x1dcc6a4b0429e418820598bc04c22,0x144e09d6a22190181ed498e7c4c28,0x41ed72544600a3120c159cdd04c44,0x2d4d625e17004628d0481cdb44c48,0x41ee6b16a4a0e629062080fdc9444,0x2c41280c34a0ea791906b8f249490]),
(0x92078301250a614a60660a4803e0f8,[0x416b06073cc9,0x417354060d26,0x1a67320712c01,0x8d732064ace1,0x22639e96a806,0x10a1be0511001,0x1267342238d90,0x41635e030d2e,0x416b8604a8cc,0x10978c850ad42,0x10f50c850ac02,0x20f2a0eb1988a,0x189700223bda4,0x522d4f38d10,0x12853dc22b024,0x65b50338a0c,0xc08350370967,0x417314933c0d,0xe06348e5c126,0x91314f6902e,0x832a9684c1e7,0x2050903499ee,0xd3992e8098b,0x1a0639660c0e2,0x1e80296508c82,0x1cb6348734121,0x1602a0f01988f,0x1cf0a50a110ac,0x642be083ad49,0x1a6639670c002,0x1807348732d22,0x20032dc7191a8,0x1f02a12a1848b,0x41780684994c],[0x41ee6b16a4a0e629061008fb800a7,0x10683a4a2799506adc1030c2008a3,0x80d638880a8e91c1e532ce700ca1,0x218b4a8e4798b068dc100899c1027,0x41ee6b16a498a820c4101c0841107,0x2dcf0aa0c30103389a9290d301115,0x41ee6b16a4a0e629061008fd41150,0x196228cea721af83081024bac1154,0x140819dcb790306b0c9128a981425,0x350380889618aa5bdc101c8881550,0x1502819a960cea5bdc10108841950,0x14493a083799506adc1030c2020a3,0x35c7429827ad30218a100c4c42223,0x41ee6b16a4a0e629061008fe82283,0x41ee6b16a4a0e629062080fec2289,0x3526808a860cea5bdc10108843150,0x304a41dae7ad30218a100c4c44823,0x2d4c6ba0f4a0e629061008fe84883,0x2d4c6ba0f4a0e629062080fec4889,0x41ee6b16a4a0e629062080ffc4c01,0x41ee6b16a4a0e6290620810004c09,0x3409189ca7b0d0290283ac8144c21,0x41ee6b16a4a0e6290620810084c81,0x39671a0a0790306b0c9128a989025,0x112280da8618aa5bdc101c8889150,0x110e634400a8e91c1e532ce70a0a1,0x2d4c6ba0f4a0e629062080ffca201,0x2d4c6ba0f4a0e629062081000a209,0x39421a5a07b0d0290283ac814a221,0x2d4c6ba0f4a0e629062081008a281]),
(0x9261821123083506e60428a8383685,[0xa97182a63c0d,0x1282bdac1980a,0x617a9642c009,0x1011a9702808f,0xe06b9704844c,0x92b86161d4d,0x10e680c582982,0x20b391a20a003,0x9614ee305af,0x10012ccc83da4,0x1c869a0062845,0x6103e042a969,0xd639624c0e6,0x150dc921cb0,0x830c1ea5a007,0x190688a65a1c7,0x54bdc60b143,0x5718296bd4c],[0x300b0892d20d0f2c0ea33860002aa,0xc0b6904153925640e643cb0808aa,0x41ee6b16a4a0e629062004fc01494,0x25cb530e62050d28c0f808bfc1894,0x1cc852e0f4b0a4188206b87a4428a,0x40a191b04158b488ee33c8b042a2,0x30c8384a04b942834835bcc184494,0x1cca604a05b9026c0834bcb5048a8,0x1cca616005b90d20c414bcab84c90,0x86e3142403ce952d0c834d2c8294,0x41ee6b16a4a0e629062080ff882a0,0x400b0892d20d0f2b0ea33863c82a2,0x29621b028399cf21609034db082a8,0x2d4c6ba0f4a0e629062004fcc9094]),
(0x92618211230a3546e22428a8183685,[0x1450a50f0186e,0x10353e042ac20,0x2a1a125839e4,0x1ea0a12521860,0x640c1e83ad40,0x680be042ad40,0x2353e0449d05,0x1a0639624c0e6,0x125339ea6040d,0x901a0eb50801,0x1ac718e22ac09,0x235112081de8,0x2a196004b90f,0x125339e05058d,0x6823e0a59420,0xcc681255bdc2,0x180335c959ca2,0x14f2a12301026,0x18d03962498e5,0x262bdcc50928,0x1ac018e24b965,0x1411be0428109,0x201a8f04b88f,0x1804b5e672ca7,0x204020eb08c4a,0x141190a9839e8,0x1f050cc80aca4],[0x102910dcb436007958651cc0c02aa,0x41ee6b16a30c4929107004f800945,0x1ccc52d2e6c1e428c08088a681115,0x20e3124a0641ee6996a204ef41145,0x2dc42b0686c1e63a42a0089381314,0x41e7234a8625cb5082030c304408b,0x41e323405619cb520470a42f8428a,0xe91050552dc37c0cd2300704328,0x8ec805a852ca07b8c34903a44891,0x184a7956463520838271a037c4894,0x2c41638c583da04a0871a87ac4909,0x2c45638c483da04a0271a87a8490c,0xc4929907641ee6916a004fc84c14,0x14411910d8314b3980f724f8c4d04,0x102910dcb436007958651cc1082a2,0x4505a1ee00ca43a5866a8d689015,0xcb8214c0b8623a4a46bcd289091,0x1d2881005534430b1cb33cd549094,0x1d2b8114d01443099c863cd409214,0x1d285982c7b48503870128d5c9290,0x44b8214d238c03a46563cdb092a0,0x4d05a1ed114803a583728de09304,0x41ca7a4043882830dac2ac348a203,0x39613a04d6020f518832a4abca301]),
(0x92618241218a194365041859181b89,[0xa67242c03daa,0x12e610a63a9a0,0xac685265bdc0,0xcc6a42503dc4,0x1ae21ccc80520,0x121614ee781a6,0x1cd618e42c121,0x2a400a61b9f0,0x60141e83a964,0xa4639e66a921,0x1266148e7a9a0,0x1c6694890a980,0x21a8e44260f,0xe6a6042a8ec,0x853e0332c45],[0x182410dcb7a0054a8ed8309b020b1,0xc8a819095b0e2081c56bc2542845,0x4c54a20f61c046b963508548b011]),
(0x9261824120ca0d41e5044849180ee6,[0xce694891a980,0x1ac28d2e59cc0,0x1cd21ccc80d20,0x69635e572cc7,0x1141e83a964,0x18d718e428123,0x85be022a823,0x1c9610a63a9a0,0xa078d465b90c,0x75c18d11061],[0x100e6b16a2a0263a4437c0de40929,0x100e6356a2a0263a4437c0de01129])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_25 : OK 16 L17.flatten (d16_1_25.map (fun x => x.1)) := bat_ok (by decide) d16_1_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_26 : List (ℕ × List ℕ × List ℕ) := [
(0x92618241218a194365041859181789,[0x1c9610a63a9a0,0xc96148e029af,0x8e4b5403c0cc,0x18d2b96149c06,0x472607309aa,0x81ad4f81441,0x1ac4b80728486,0x1a77320122c09,0x401a8e47a608,0x8b384436be0c,0x1607844361d05,0x50b10f7196d,0x92b146691ee,0xf2a12658941,0x2082dcd194e8,0xca0250f208ae,0x2962dcd194ef,0x2030082b220ea,0x124301cc51da2,0x62041e822967,0x12e690a63a980,0xc6b961214e6,0x1ae4b005204c7,0x19009d037116d,0xc094ee7a5ab,0x608082b53ce8,0x43041e822d47,0xa12126195f0,0x853e0330445,0x2030082b21d0a,0x130718e4289aa],[0x29641852011d8d741e541835c094a,0x3962090e02b60f525033309d0094c,0x253248b609c37b607520e5c0d42,0x214c4ace02986473e0d08869c112a,0x31a8498a038d4b73e01208350114a,0x254988b609c37b607520e581542,0x39623a0a04b60f50cc12309f8214c,0x41ed724a41ac22600c83a8f002291,0x3e0663481721271154302ce10230c,0x1d2b8214c1148d081e61b81bc2845,0x25a20ae0020d057b98751863c3091,0x3e062b9043882d0306b524d7c4542,0x4074256e2b5f0190465307d04942,0x2003130c16948e49d707a8dc44944,0x41ed70d4b1140c490c809cf704d02,0xd442b0264bc08839676886804d10,0x1da84b0222bc04839635186784d40,0x34e24aca86280373e012186cc902a,0x67105ae311f052d282b0bb8a211,0x3963124814360f01cac328c10b011,0xa3130c16a88e49d107acdd0b0a0]),
(0x92618241218a1942e5040869181789,[0x16a784432c100,0x12e610a63a9a0,0x1478102e1a402,0xc12a50f7014d,0x1804b5e53acc4,0x2082dcd414e3,0xe02418d1adc2,0x1203148e7a9ac,0x411ad48381f0,0x1ae62405204c7,0x21ac877b208,0x85725860bdaa,0x1ae010ac3a4d0],[0x35f00292b189c820586394ecc2291,0x41ed7188060c4549d680a8df42305,0x62399ae091f052d282b0bc4a211]),
(0x92618241218a1942e5040869189b89,[0x1aa0b8c9810a0,0xc96148e029af,0xa9339e16814c,0x1c62b5490102c,0x1c9610a6029a7,0x1403048e4412f,0x202a1ca7c0cb,0xc96b02523dc0,0x1ae498e42c181],[0x392062c2250ca8792063b49e82225,0x41ed7188060c4549d680a8dec2305]),
(0x92618211230a2544e62428a818b286,[0xa64b9e16014d,0x1450a50f00cce,0xc92b9e16014d,0xc32bdac4012a,0xa97186c0bdaa,0x14f0a12500cc4,0x14285033885,0xe6892680587,0x1c34b5403c0ac,0xa93298d78dc1,0xa953dc61b020,0x6153e0428109,0x90020eb08c4a,0x62b9016894c,0xa6701416a12c,0xd6396734045,0x282dcd430e4,0xd0285ae4092a],[0x82b2160069cca60dc97a0a7c4344,0x260e581e56b0e21a8282183504894,0x260e621e5500663b42222c6dc490c,0x2ca01290c4986e205f069cfb04c14]),
(0x920d82492c0ac158e0a48a88031b81,[0x1ae1912c01c41,0x1cd6248300447,0x16181d05680c4,0x1c31248d0058a,0x18d1112e59c60,0x1241b98d51c41,0x181d45724cd,0xd02a0eb51001,0x1821b5e072d24],[0x30c740c048342b2bd22538b14102d,0x30c74256e8014d2bc62090aa8108d,0x30c838c048342b2bd22538b1c202d,0x30c74256e8014d2bc62090ab0208d]),
(0x920d82092c0ac158e0a48a88031b89,[0x437248c03daa,0x89635e370047,0x18d1112e59c60,0x181d456a4ce,0x14440043839e6,0x62a0f05056f,0x18d708e01ad24,0x69101cd5058f,0xd732044ace2,0xa68010a5bc27,0x81801ae30ce8,0xa43c251a4c2,0xc54020179d4b,0x1cd1a48c09c40,0x31250a705ec,0x5305ea3a510,0xe6a601628e3,0x31250a605ed,0x1c06a601128ec,0x1068148b53c01],[0x41ee6b16a4a0e3200c5088e40142a,0x1028124c07b9656c0e3628acc148a,0xcc97910a5b4ae3b0410402442868,0x34a20910058cce3b12f540244482c,0x41ee6b16a4a0e62906208100c808e,0x2d4c6ba0f4a0e3104a6010ec8908c,0x39671a4cc790256c102028acc940a,0x20e533a004ad431058d790ec8a08a,0x3147599ee82482080656a0ee0a08c,0x20e3131614c1e6291cd50100cb088]),
(0x92618211034a3106e60428a8383685,[0x287a9632c080,0x10953dc61b0a0,0x1454bdc60a003,0x2059de36a490,0x1a061ca9585c2,0x7834611256e,0x1a8008ac5b8d0,0xe882dc223003,0x1017a9632c086,0x6f0a9642a009,0xd71ca980582,0xc5639e84a80d,0x75c18d23841,0x830c1ea3a00b,0xe05b46162602,0x16e11d0468d90,0x181d435a48d,0x973545384cc,0x12503dc61a981,0xc54b14f7200d,0x190688a63a16e],[0x41ee6b16a4a0e62906208100400aa,0x2c0c424ed204d02bc6a1385f402aa,0x340348881439703958653ca7004aa,0xc0d5904153925640e643ca7008aa,0x8245b46053925640e643ca7020aa,0x405530e65b90d20a034bcc1c2294,0x21cf09e096296531003134190288a,0x25cb530e62050d28c0f808bf42894,0x1da943160204d02bc6a1385f440aa,0x41ee1358b520e629060484164428a,0x39f03b1ab4a044198a050416442a2,0x30c7404a04b942834835bcc1c4494,0x1ccc514205b90d20a034bcc1c4894,0x41ee6b16a4a0e6290620810104c80,0x1da9441e0204cc2ac6a1386804c82,0x30c7440a04b943134815bcaa04c84,0x30c7440204b945209a35bcb704c88,0x1ccc516005b90d20c414bcaa04c90,0x1ccc506005b902694834bcb704ca0,0x102248da0439703958653ca7080aa,0x140141d864b942834835bcc1c8294,0x2dc941d8680543034af208bf48494,0x3dc85c0e912824014c363419084a2,0x2d4c6ba0f4a0e629062081010a280,0x3c10424ed204cc2ac6a138680a282,0x141041d864b943134815bcaa0a284,0x41041d864b945209a35bcb70a288,0x4005530e65b90d20c414bcaa0a290,0x4001530e65b902694834bcb70a2a0]),
(0x920780612c0ac15a60e48a88038ec0,[0x8a1a1c280026,0x416248d00dcf,0x1c20b5492006c,0x4120d8e425a0,0x1ae6248100c47,0x8082dc7331a8,0x1ae1248c19c20],[0x41ee6a5072900b188266281c8102d,0x2d4d614624901041c2673cd18202d]),
(0x92198019140b812861803e0266701e,[0x14c23dc849860,0x16e141860202d,0x18e48064121a1,0xae6a60220023,0x4b8040d3b0a6,0x222ad2d3b010],[]),
(0x9231832120ca0d43e2860a080c0cf8,[0x1cd2992c19c80,0x18d2192e59ca0,0x1cd624c500c87,0xc9694ee2006c,0x6b81d0268026,0x414007059d4f,0x10053e012ac44],[0xc90519cf5b0ed100254a01e81115,0xc492b160341e17354441cf681145]),
(0x920782612c0ac15a40e48ac8018ec0,[0x1cd1112c19c20,0x163819a4280e8,0x1ac4b96709002,0x8963441381cb,0x4e0b54060d24,0x41639e92280d,0x62a0f050d6f],[0x30c740c248340b2bd424b8a24102d,0x2dc848c248340c2bd423989f4202d]),
(0x9219818120ca0d49e3860a080e0c1e,[0x1c44958d0186a,0xa782dcd124c1,0x642992d431c0,0x834b0ad799c0,0x1266b88339590,0x64714064a1aa,0xd3396724183,0x1ae6192439460,0xcd0320723963],[0x41ee6b16a4a007098a4188d541115,0x2d4c6ba0f4a04718406290d6c3111]),
(0x9219838120ca0d49c3860b08060c1e,[0x125029ae10c81,0xcd7158438070,0xc963483381cb,0x1097a96220403,0x1120f07acaa,0x836b805628c9,0x1cd230a649c60],[]),
(0x9231832120ca0d43c2860a480c0cf8,[0x1ae2992c19c80,0xc9235cc59ca0,0x1ac724c43aca0,0x16a4088f82401,0x6b81d023002d,0x22041e81ad47],[0x4aa69d0973cd000c4462c2441509,0x82b235c829cc05312383ca981541,0x214259cce80d8f2b5210108701d40])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_26 : OK 16 L17.flatten (d16_1_26.map (fun x => x.1)) := bat_ok (by decide) d16_1_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_27 : List (ℕ × List ℕ × List ℕ) := [
(0x92618219230a3146642428a83832c6,[0xed7320202c29,0x1c6684a902982,0x1ac3892e59820,0x1c13244d51d80,0x1ae09ccc80920,0x1cd618e100925,0x470c18d22dc0,0xc96142e029af,0x1ae3892c81820,0x1ae104ac824c7,0xce684a912990,0x1c6604a9129a0,0x4d0b20702dc6,0x1cd498e100985,0xed0b2024adc0,0x1cc0b409114e6,0x18a3250f70ca1,0x1cd384ac11930,0x1c16892682987,0x2e69cc982982,0x18d718e22ac29,0x18d7244732c25,0x1c9684a63a990],[0x1c814a14b73dac180d0114134082b,0x41ee6b16a4a0e629062004f8808a3,0x41ee6b16a30c4929107004f880945,0x1c814a14b61a0e181ed1141340949,0x41a83bc0553923618820acc1c10a3,0x41a83bc051904a619c90acc1c1145,0x30c8384a04b942834837acc1818a2,0x30c8384a011069835ca7acc181944,0x41a743c0553923618820acc1820a3,0x41a743c051904a619c90acc182145,0x30c7404a04b942834837acc1c28a2,0x30c7404a011069835ca7acc1c2944,0x4853384303ce952d0c6c0d2c30a2,0x485338434a18052de76c0d2c3144,0xc090896a6bdd0390cc4141344823,0xc090896a8198d391ee4141344941,0x1482399097b96a0359008c09cb010,0x20e62a462641ee6916a004fdcb014,0x20e62a46272d4c6920f004fdcb090]),
(0x9249824121ca0d41e5044839180fc0,[0x189698e42806e,0x18d718e400d25,0x43c12e0a9a2,0xc96148e7a9a0,0x16438e026802c,0x12c6b864298e0,0x1266b0051bdc4,0x1a071cac22d30,0x1437804149106,0x189234ce39460],[0x67105ae311f052d89414bb8012d,0x62399ae091f052d89414bc4082d,0x2189284e01360f191465b8b28102d]),
(0x9219830120ca0d51e585083a06431e,[0x12e2198d51c60,0xa75c18d0b802,0x837240c33daa,0x53ad2c0bda2,0x22441eb3140a,0x69239e03298d,0x12d730c3290e0,0x1cd4b0c428067,0xd63967240a9,0x1e65212408062,0x83500ce4352f,0x112d482be07,0x2282d483bc05,0x640250a619ed,0xc6a5651bce4,0x2202d482c1e7],[0x41ee6b16a120e302426290d0c0165,0x41ee6a50730c41015845a81c41065,0x12066a9672b9ec40c410248a010ac,0x21a28192c728a32040f3acb681161,0x41ed7250030c27115845a8d1c2065,0x2d4d624a4720e31040683ce302161,0x2d4c6ba0f4a0e1018a4188e509025,0xa046a9671b9ec414c10248a490a4,0x41ee6b16a4a0e620c41015014a260,0x2c2c6ba0f5250731483100ee8b060]),
(0x92c18029260a614c68206980cf5409,[0x1ac48cc202dc1,0xcc688e903dcb,0x1ae6044304127,0x12c139e619c0d,0x1c9604c7029a3,0x12e6982712980,0xa45c1e812803,0x1a270ccc22d30,0x12e684c71a980,0xa482d481bc02],[0x2dc848ccc3b430201e25147e0112a,0x3e042a46641d4d105cc02c57c1c22,0x2dc848ccc3b430201e25147e4212a,0xd69291f041d400898e698518b022]),
(0x92618219230a3104e62428a8383286,[0x12e2858d51cc0,0x1cd3302901ca2,0x1c62858d0092a,0x18a2a50f70066,0x10391c11a84b,0x1cd4b026388a0,0x2c6b80931ca2,0x1cd3058901ca2,0x1e3021255b144,0xc97140a63c2d,0x200111c15a8e8,0x853e0432c65,0x12c281cd79cc3],[0x1029141ca1b0c7415a07ac8001d20,0x3500308e352dcf2060c494d382894,0x30c7440a04b943134817acaa028a2,0x1ccc52d2e2050d28e0f008a0c28b0,0x1ccc52d2e6c1e428c28008a0c2914,0x30c7440a019029135ca7acaa02944,0x18620114183dc8594e96b01904d20]),
(0x9239830124ca0d51e585083806401e,[0xcf428a312481,0x644b0ce281af,0x644b5e53018e,0x644b546281cc,0x891b8ac501a6,0x1120f07acca],[]),
(0x920f8301250a615c646449880190f8,[0x414b5ec3006e,0x12c10dcd79c20,0xcf4286122445,0x2248cc07a1ac,0x1c91198d51c20,0x226240e199af,0x416240f7286d,0x224b546601c3,0x1e65212220025,0x1836a56013ce1,0xa04106b51df0,0x414b5e33218e],[0x39e78194c0082d1a50b214ee40331]),
(0x9229830121ca0d51e70448380c10f8,[0x1e65212510c81,0x1a92b0ce19c80,0x8e2b5460412c,0x12e2198d01caa,0x1a061c8e1c12b,0x12e2998d51c80,0x125239e06a986,0x603ad2c13da1,0x20120eb7c06a,0x1c04b5443c0a6,0x414406b31c0a,0x225810f82867,0xf5212510c81,0x4102d481c1e7],[0xd696a8ee2040c414c27c05280329,0x1d666a92e2040c195027c05140331,0x54d3b06032dc82144983c95c1161,0x5476b06032dc82144983c9642161,0x1696384a2986d4102783c5282231,0x1666384a2a0ed1902983c5142321,0x2c2c299074c1e073544188e3c9029,0x39e74152c18a062356102899890a8]),
(0x9239830124ca0d51e58108380e401e,[0x12e2198d01c6a,0x834b5ec700a6,0x1241b8ac301aa,0x834b0ce781a5,0x1a9230ce01c65,0x834b54e280cc,0x1e64154412461,0x1457a12408062],[0x41ee6b16a4a0e628c4101101402ac,0x20441a4c0641e50b9a75a8ef80325]),
(0x9261824120ca0d45e5044848180ee6,[0x18d28d2e59cc0,0x123635e571967,0x69614ed781c6,0x1120f05116f,0x1005be021a825,0x103ac821a02d,0xa30196f7310d,0xa67246c53da0,0x1a3701853acd0,0x578d465b90c,0x6d732072ac06,0x533dc91a988,0x9510ae134c1,0x6724ac23daa,0x1c04b546390ac],[0x1069389cb794080aa0d618a141129,0x3409089ca7b0c83ae0520c7fc1941,0x1408089ca790693ae0d618a142311,0x3409189ca7b0c83ae052048142941,0x30c8389cb7b4090aa0520c7fc4911,0x30c8389cb7b4091aa052048144921,0x194113c092a1a321d6c8385f04941]),
(0x9261824120c81d45e5040838981ee0,[0x14b10d0f01430,0xa7a126110a1,0x37ad2c09ca2,0xea0106274029,0x14d339044c005,0x6d639674c005,0xc04948d7a1cc,0x1031296f81401,0x418006b23ce8,0xd710a682127,0x10391617204d,0xc4b5e53acce],[0x41ee6b16a4a0e628024188e802215,0x41ee6b16a4a0e310406290ed02305,0x30c74256e105438008d2bca484215,0x30c74256e801431048d2bcaa84305,0x8246ba0f2accc4814819ce048215,0x35e180cca3adc84b004288838a205,0x41ee6b16a4a0e629061009018a214]),
(0xc980405a85330c80610c3302941ee0,[0x4160d0702570,0x10209c89581cc,0x6e480e17ac4d,0x224b86742c04,0x2242d2700dcc],[]),
(0x9261824101ca0d45e5044838981ee0,[0x1854b5e332c0e,0x418010a3bc83,0x1482002233e0e,0x10391617204d,0x6b3802263e0d,0x12d700ac20cc7,0xc54b9ea6200d,0xc02a50a791cc,0x208086b43cea,0x1141eb20d0a,0x1806a56333ce5,0xe02412d08dc2,0x1c62812d51188,0xac035e372566,0x1aa410ae824c1,0x805385049d06,0x1c33ad2c815a1,0x18d494e372c06,0x1ac014e33256e,0x607ad2c11ca1,0xa7a126090a2,0x64b9e56a184,0x224020459d4f,0xc2a56369dee,0x62a9ae79128,0xce4948a6a00c,0x415c1e03a903,0xa2212613dc1,0x33ad2c13da1,0x200585a741062,0x1c0690a63a130,0x1c90354661487,0x1804b5e53acce],[0x2dc42a46611de18280d6209b40169,0x3e042a460708e85182b6348500869,0x2dc5204e010d4983ccd6209b40949,0x2dc940803091e7828ad618a181069,0x2d4c6a460720e62882483cf7c1149,0x3146594e243870235e10241801c60,0x2d4d6190170c4929c0483cf7c2149,0x2dc849c850814283c6d618a182849,0x314b341cf41da520c4102418028a8,0x41ed724a41ac2c1014641cef44115,0x2dc941d86105438008d2bca004215,0x30c74256e801431048d2bcab04305,0x41ee6b16a194091048641cef44311,0x14411900d5b9e782506628f804321,0x41ee6b16a4a0e6290620810284821,0x25cb5104161905680e383c9f448a1,0x144309dc85812483da6628f804905,0x35f0028ab105c341c8c498fe44921,0x25ca594c7608046a02383c9f44c21,0x41ee6b16a4a0e62906208102c8215,0x41ee6b16a4a0e6290610090349490,0x41ed719034ac8c29d41009034a490,0x2027331654c1ee6a883101020b048,0x29e41b0e2416096b8c102cbc8b090,0x29e3224a641dcc6c04102cbc8b410,0x41ee6b16a4a0e629061009038b480])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_27 : OK 16 L17.flatten (d16_1_27.map (fun x => x.1)) := bat_ok (by decide) d16_1_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_28 : List (ℕ × List ℕ × List ℕ) := [
(0x92618219230a31666e0038c0603fc0,[0x417340c3ad30,0x1cd384c583122,0x225c18d1b804,0x271412e229a3,0x1c74b545140c1,0xa67250a6bcec,0x1ae3a60230025,0xa67240c53da7,0x20321d624342a,0x227347062ce9],[0x41ee6b16a4a0e520c4101901ca240]),
(0x92618201230a31666e0038c061bfc0,[0x1cd4b0e6080a2,0x1ee4b146080a2,0x2282dcd23003,0xef52126180a4,0xe4b547140c1,0xc6a56133c45,0xa97182c3bdaa,0x7329ae2c128,0xc97140a63ced,0x227ad2c23403,0x20f1916250028,0x220418d1adc4,0x8382d4813c01],[0x21e9530cd5ba0520c4101c8b44c30]),
(0x92198099380b816863803e0066701e,[0x8970c0c2bdaa,0x41634cb4c00e,0x1c92158d0086a,0x2282dcd330a7,0x417340c82d25,0x412b4e04ae0e,0xae6a60122843,0x12e19581209aa,0x20f31c414156a,0x1854b841541a3,0x647240c2bdaa,0x22834cb2b0ee,0xac72422201a3,0x1c54b54314081,0x644a9a57a1c0],[]),
(0x92618219230a31606e0038c0663fc0,[0x1ae11d8981820,0x14c03dc9214c3,0x226348b74009,0xc97140a63ced,0x12773546100a1,0xa601dea6a50e,0x83041e80ad42,0x417346c3ad30],[]),
(0x92c18099230a314e6a0038c067fc00,[0x1658090468061,0x412c12e201a3,0x415c18d1b804,0x227340c82d25,0x12e6b0a238026,0xc4b5e612ce1,0x251412e1a9a4,0x1a27040c82d25,0x6022d4813e01,0x1cd1158981c20,0x412c12d201c3,0x702156153448,0x417347062ca9,0x8302d48141e1],[0x39641a4a27a0c753581040e540117,0x2dc42a46611c30535807a09dc0155,0x39f02312d314eb5040312089030d0,0x41ee6b16a4a0e628c41011020a250,0x2cce4b1ea3910d80c410148c4b090]),
(0x92c18039260a614a688039806ddc20,[0x1cd10d8981c20,0x1a97306238026,0x416348b74009,0x12e6b06238026,0x6c7260d50827,0x1a1708cc1ad30,0xa482d480bc02,0x4d7040c82d23,0x417340c82d23,0x411b4b04ac0e,0xa402d48141e1,0x1ae6240710cc1,0x41041232b5c4,0x1407a12720cc5,0x63bdac42d2a,0x18088b730ad,0xe9701861bdaa,0x2202c70634a4,0x855c1e80a802,0x1c112603229ac,0x1f02142250d68],[0x3d26589cd815481b0e10105540117,0x3ca24814e834c40b0683aca940315,0x10ad7254b618e243c61040e30090b,0x248c439f0598e3129a10144bc0913,0x3122719a883ca452c6101cb68280b,0xd46639ab29122821e101c22030c4,0x2d4c6ba0f4a04131c0520cf0c4115,0xc492b80432d8d441e151ce24a205,0x41ee6b16a4a0e62906100903cb084,0x9096356a73ce629061040f98b0a0]),
(0x92618219230a3166680038c0783fc0,[0x1c96b0e230025,0xeb8090468061,0xe20c12e181a4,0xc5b5e50a4c2,0x415c18d23803,0x853e0432c65,0x9639e6128a1],[0x290c23a0569de312d210189800c07,0x220a5bda74b1c1014831186481c03,0x21e9530cd5b8e520c410408b44c03,0x41ee6b16a4a0e520c410190249403]),
(0x92618219230a31266e0038c8603fc0,[0x1a27040c82d27,0x225c18d1b804,0x223c12e181a4,0x1ae09d8511930,0xee4b5450c0c2,0xee03546124b0,0x187724c513da1,0xec724a6081a2,0xc56250f6a80e,0xc57240c3bdaa,0x4169d7071069],[]),
(0x92198099380b812863803e0266701e,[0x12e2158d50860,0x416957071c09,0x12d6384119404,0x1c54b54408062,0x1905802d33848,0x18572441201a3,0x14c7806933888,0x1257354410061,0xae6a60220023,0x41634cb4c00e],[]),
(0x92c18099230a310e6a0038c267fc00,[0x22815647006d,0x1cd1158901c30,0x1c96b0a230027,0x412c12e201a3,0x41734704acac,0x1a27040c2ad30,0x415c18d1b804,0x8382d480bc02,0x222b4834ae0e,0x2d708cc2ad30,0x1c92b54711801,0xc76250f7280d,0xc76012e7a9a8,0x12e694c70a982,0x6402d480c1e2,0x1ae62407114c1],[0x2570e0f3092a62c876a0d840155,0x1d6e189e4328ad82121030af00907,0x19286c1853a96e78c41010b7c1c03,0x2d4c6ba0f4a04101cc520cf104115,0x3da7311458316848c41038e90a250]),
(0x9231812120ca0d53e68408381c00f8,[0xa650c8e03528,0x1c54998d50083,0x125539e433003,0x1c52354600d2c,0x14d3392500c90,0x897140c53da6,0x645192e0b4a8,0xd1b925830c7,0xa419e51a481,0x1252354e00ccc],[]),
(0x9119880104c90d09d19003cc0e0c1e,[0x14503c8311901,0x1f059ca132840,0x832a9a0438cf,0x646b0a833c0e,0x83520cf030ae,0x1af1b0a602c88],[]),
(0x92318301218a15136704086c0c05a9,[0x812bdca60128,0xa46250f6a80e,0xa47240c53da6,0x125639e16a804,0x2280d485bc07,0x12e2198051da5,0x14d7120648805,0x12e694ec30404,0x81495ea6200e,0x62041e83a966,0x1ae0198582487],[0x1dac5be00104ce1a54541070c2291,0x41ee6a44128c073310b510d702305,0x1ccc52d2e6c1e0290620a0a0c4311,0x194580daf3adc44a041030830a211,0x1046035815212b3c0af70c28ca281]),
(0x92518201218a394365040858189b89,[0x20f404432ad40,0xa47a989438c0,0xc57052c03daa,0x1cf4980c204aa,0x1ee32981200a9],[]),
(0x92818019230a3146680038c8783fc0,[0x14b441e6180a4,0x18e6a44730025,0x1900344133965,0x209038c50b542,0x18d0a56071447,0x1012dcd19424],[0x19a8525ec3ba010148312c8a89403]),
(0x2466487943d533381010c80e01b300,[0xc55a92278027,0xca2b5617804e,0xc5534ee101e1,0x414806c32085,0xc57a80b684ee,0xd0a98833845,0xe15a54619404],[]),
(0x910788011509611c507002769180f8,[0x1f030c8501d6a,0x18a408e008dee,0xc72c1e41814b,0x14b29070780c7,0x20f1ad45010e6],[0x41eb520e62a5ac20c4103879c4234]),
(0x92e18019230b31466e0038c061bfc0,[0xef52126180a4,0x18e4b4e6100a1,0xc53a50a601ee,0xa753dc9430c3,0xa653dc9430e0,0xc562507729ed,0xc72a989401cf,0xa64b1476b9e0,0x12e634e6128a1,0x8382d480bc02,0xa6639e76a920,0x835c1e80a802,0xe64940a7a1cc,0xa67250763d4d,0xe532989039e8,0xe533dc902988,0x83041e80ad42,0x225c18d1b804,0x4182dcd23003,0x220418d22dc3,0xc579dac53928,0x4102dcd24183,0x8302d480c1e2],[0x41ee6b16a4a0e520c4101903010b0,0x352a61a075b9052040313cb6414b0,0x41ee6b16a4a0c520c4101d0244c30,0x19a8525ec3b961014831408a884b0,0x40e6629a95b9052040313cb6490b0,0x192c735e85a8e100c452408a89430,0x2d4c6ba0f4a0c520c4101d024a230]),
(0x92a18019230a71466a0038c067fc00,[0xc549c0a7a1cc,0x415c18d1b804,0x4182dcd1b004,0x12c734a238026,0x1a0608ce0c12b,0x3241e80ad42,0x14f2a12721803,0x63a9ae4412f,0x18d700223ad26,0x12e614c70a9a2,0xa63bdcc4012a,0x63bdac42d2a,0x1c961c060a9a5,0x60810224156a,0xb02002253868,0x1804b5e60ace2,0x835c1e80a802,0x112dcd24183,0x6482d480bc02],[0x41ee6b16a4a08311cc1014f080117,0x3e0c2b94b68c203090449c1940155,0x39671a4cc79102515a1040ac80315,0x447511ac30dc05bd302a07180855,0x358451c2230dc05bd302a07182055,0x2600791032b1a77044a598ba82215,0x39f03b1ab4a0c520c410281b028d0,0x198919dcb79102515a1040ac84115,0x2064781302b1a77044a598ba84815])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_28 : OK 16 L17.flatten (d16_1_28.map (fun x => x.1)) := bat_ok (by decide) d16_1_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_29 : List (ℕ × List ℕ × List ℕ) := [
(0x92898019260a514c688039806ddc20,[0x1897346238026,0xc33bdcc4012a,0x12e6346230027,0x1896b9e708cc2,0x1cc4b46230027,0x12e6b14710cc1,0x1ae600223c126,0x9731430bce2,0x14f0212721865,0x1270314f70ccd,0x55c1e812881,0xa4041e812d41,0x220418d23965,0x4182dcd2b004,0x8502d480c1e2],[0x39f01b1ab4a0a231c8102816028e0,0x41ee50ce222cad619210208789460]),
(0x92818019230b3146680038c0783fc0,[0x14b441e6180a4,0x1c9634e228026,0x20c6b966080a2,0x12b030c50b5e2,0x209038a60b542,0x1f05a0c522803,0x1012dcd19824],[0x192c735e85aa0100c4521c8a89403,0x2565310471a14c8040f6b829c9411,0x41ee50ce222d056b0c10248789414,0x41eb639096a8e520c410188c09430]),
(0x92a18019230871466a0038c267fc00,[0x12c734a230027,0x12e634a230027,0x225c18d23803,0x1c96b147094c2,0x12c6b9e7094c2,0x127339ea6940c,0x4182dcd23003,0x12c714c70bda2,0x35c1e812881,0xe93314f6940e,0x1cc4b4a230027,0xe0518a97b1c8,0x125039e713141,0x14c3bdc540d26,0x1ae600223c126,0x460b46b74189,0x835c1e80a802,0x8382d480bc02,0x8302d48141e1,0x12c734a1008e6,0x1a0732014ac46,0x83041e80ad42,0x466b96160e09,0x1896b82239406,0x1c92b14711801,0xa9031470b9e2],[0x3e0c4b94b694e232061010fb80117,0x41ee0250730caa62c226901a00155,0x26007a0a758483139a6628fd00315,0x2d4c0ba0f30ca74a0026901c80855,0x41ee6b16a4a0e628c4101104010e0,0x3dd05a928314e26b08100c2501107,0x41ee3b16a1a04449401698d201145,0x96453a0f19da5430c102488414c4,0x41ee6b16a4a0c520c4101cfa014e0,0x25a46190583ceb5040313889018e0,0x3e042a46641d4d1040e62c5541c21,0x14e6810481bd897040d52c4301c41,0x41ee0b16a30ca74a0026901c82055,0x32007a54e20ca73044b6a0b702215,0x20a66112d83ceb5040313889030e0,0x14e87813058483139a6628fd04115,0x29c97819020ca73044b6a0b704815,0x41ee5104b19da5430c102488490c4,0x2d4c6ba0f4a0c520c4101cfa090e0,0xcc9291f041d4d1040e62c554b021,0x904818a71bd897040d52c430b041]),
(0x920f8241290ac15461644b08018fc0,[0x490b08d78dc0,0x2219189039a8,0x1220b54e1808c,0x8f10d4849820,0x224b5ec2006e,0x226240e1a9af,0x1a96386201027,0x1841b4415b927,0x1007a9660c0a2,0x1c36918980447],[0x302302c825212e2b4d03bc28c012d,0x2d4c6a4413209019c0573cd7c102d]),
(0x920f8241250ac15461644b08019ee0,[0x1220b5e32018e,0x1c91118d01c2a,0x490b86c23daa,0x224b86d2018a,0x224b5ec2006e,0x18910dcd79c20,0x18468dc93844b,0x490b86d2018a,0x414b5e322d8e,0x414b544601c3,0x853e0512cc1,0x1c36918238530,0x12c08dcd29c4f,0x1c90918d51c46,0xe0634ab4c06e,0x414b5e32018e,0x222250a6bc0e,0x224b5e372184,0x226a6041a9cc,0x12d7308238c20,0x416240e7a9a3,0x1c46a600128e1],[0x106a341ab124057b9013b069c3c01,0x1ccc52d2e6c1e520c41020a3c4303,0x3570328831240f2a1c13b069cb801]),
(0x920f82412d0ac15461604b08038ee0,[0x414b86d2018a,0x12d1308e01c23,0x227a50a1900c,0x1aa7118282427,0x224b5ec70064,0x1437a12230025,0x414b08e181af,0x68296543ce4,0x224b08d181cf,0x121608af7286d,0x414b9e06a984,0x8e6a6070a802,0xab301e383107],[0x2dc8789b039943224a1030c40028b,0x20262a46272d5021c0c6bcde80329,0x298681dcf58ca24a1a0204ee44321]),
(0x92518201214a394365041868181b89,[0xa133dac02d28,0xa7685c958190,0x12c305cd01caf,0x20f42d4208c05,0x1862a40e091af,0xa00a12f828cb,0x12c698ee09005],[0x2600791032b14d3b82232cba840b1,0x35e180cca3adc8480851308444c11]),
(0x9239830104ca0d11e585083e06001e,[0x64730c9415a0,0x64495cd0198f,0x12d638a301887,0x12e2198d01c6a],[0x2d47680413208c4b8a37c0d7c0135,0x1046035815212b19e057b828c1035]),
(0xc8604e028333c001c19c3301863fc0,[0x12812e070302e,0x223a4107110b,0x1075b986080a2,0x12f08883581ae],[0x21ea63930684031148732ccf43103]),
(0x901788011c0ac13841700479602de0,[0x107514707acc0,0x6051c22335f0],[0x31aa49d0659070289e10387704264]),
(0xc860460282f2a082407c4300659ee0,[0x67424ae83560,0x1c34adaf41407,0x1653986e63d00,0x226c1e90106a,0x1f04882d22860,0x1075b985480c3],[]),
(0x9186a186f0003e18618333379e0000,[0x1c3110c57c020,0x1883bdaa08122,0xa61116e1c020],[0x360f72d4941cc520c410306d8480f]),
(0xc860460283b2a080c0bc0300c71b89,[0x1f01a54468041,0xa13394f3b408,0x2743a0933405,0x1072ac2e624c0,0x20f1a9220808d,0x2035082d2240c],[]),
(0xc806446298303c884a18c03267fc00,[0x6412cae62420,0x831398b2a020,0x1641b98240029,0x1c458c0911501,0xed341ea41409,0x2222cae03c6c,0x20062147234c3],[0x41ee6b16a4a0e628c41011044811c]),
(0xc860460a83328880413c0311853286,[0xa60b1c702d0a,0xc872c25030e2,0x283b1c6008b0],[]),
(0xc818458290f1f080407b04c9800cde,[0xc5231cb3a060,0xc522c0e3a46c,0x8b28c0e3bccc,0xcb231c53a060,0xc55b98448068,0xcb1940e62487],[0xc0a484cb41c45731a483c5e00855,0x21ea639303b56100c45218cf40a4c,0x144a48dcb41c81031a683c5dc0c45,0x8ca3a46c6950e2040b7c08700c51,0x1d6e4b4cf8298520c41020b988870]),
(0xc8064162b0303c885610c231ff8000,[0x6412cae0242c,0x441b98b30025,0x830b98b30045,0x51b8224bcc4,0x41230a60286b,0x225b9840186f],[]),
(0xc860462282f2a08040fc0340658ee0,[0xa61b1c852ce0,0x10772c65030c9,0xa672c687b0e0,0xe860d66838a0,0xb71928790e5,0xe59de54b4c8,0x16331d4c440ae],[0x31b07b94941cc52016310470c0855,0x31b07b94941cc4281631047100865,0x25107b94c690a7301631047100895,0x31aa02e09418e42bdc310470c08a5]),
(0xd0c00c1907e54e06700630c3867000,[0x41494c782d80,0x273098959500,0x22498a702d88,0x18649c0e13d01,0x1093300e0a8e2,0x10c3240e0a8e2],[]),
(0x21f04638f1cc1d9c7f000000001df8,[0xc5429a44bce0,0x430b148580f0,0xc53900d4b90a,0x61488e803150],[0x2dac4a14310407340a47b875003c9]),
(0xcc008c0204e04c3004e4b279622300,[0x20f0886430187,0x4123e0339980,0x222c1e600cec,0xc01c1cd09d02,0x222be0600cec,0x7241cd11921,0x221be0c31480],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_29 : OK 16 L17.flatten (d16_1_29.map (fun x => x.1)) := bat_ok (by decide) d16_1_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_30 : List (ℕ × List ℕ × List ℕ) := [
(0x90f18c0111c81d43d7140388001df8,[0x430a5503810b,0xc5235ec400ee,0x411c1e042d49,0xc5238ec401aa,0xa6238ed0218a],[]),
(0xc380918183e43f6026100001e7bfc0,[0x43091ec8012b,0x6412d81541e0,0x648096163d40,0x830ad8f8004a],[]),
(0xc700838103e03fc00e00f0f1e7bfc0,[0x1a7514064412e,0x10a3b8092bccd,0xc72b92a621a0,0x1286a8a65b8e0,0xe67140d4c148,0xce494076b148,0x1c96a00a33ce5,0xe5534064412e,0xed2992a83900,0x149438e57b4c0],[0x41ee6b167328a4188204a104c00f1,0x41eb520ec31524188206b905001b1,0x3e0d72d8520ce6508204a104c0391,0x20ea5c1e62b1241882073504810b1,0x41eb520ec31483488206b90481191,0x41eb520e62b1241882073504820b1,0x20ea5c1ec31483488206b90482191,0x3e0d72d8520d473082042504c3031,0x41eb520e62b083488207350503091,0x41ee6b16a398a41882042504c3181]),
(0x9e000787300cc00781e0f0f1e7bfc0,[0xa861c064c14b,0x14962ce579900,0x10c32c072b549,0xa831d2b02990,0xaa32568730e0,0x10b61d2a694c0,0x14c4240b3bcc5,0x1465a40543987,0x10659c054c18a,0x18a32c093bd05,0x10c4ac0733545,0xc7494085c14c],[0x41ee698ac5a9241882041d0480171,0x41ee698ac5906a4882041d05001d1,0x39b0798a41b16a4882041d0500351,0x41ee6a928398a41882062d05403c1,0x41ed731662a9241882041d0500471,0x41ed731662906a4882041d04804d1,0x35d07b16a498a41882041d0500531,0x41ee6b16a4a0e62882020d0580551,0x35d07ad89518a4188203a105005c1,0x35d07b164198aa4882041d0480711,0x41ed72d862a544188203a10500741,0x41ee6a928398a4188205b10540c31,0x39b0798a41ad89508203a10500c51,0x41ee698ab61069508203a10500d11,0x35cf8106c5a9262882041d0480d41]),
(0xc98008728c331884e1045302341781,[0xe312d2e60500,0x44424ca74003,0x1671b98803c41,0x4819c89629cb,0x1021b98b218e9,0x10171c895806f,0x6e3a56209100,0x891ba0013428,0x110128693008c],[0xcc20a58a801af2a1643b8e1000ae]),
(0xc980085a8c330c0661007346960ec0,[0x1027256723020,0x415b9871a500,0x2262568038f0,0x6c580a60c1e2,0x4141c8e5812c,0xe85b9820242f,0x83b1c27a56a,0x801c1c16a446,0x1cc0ad2343c47,0x414256c740e4],[0x1dcb6960c78449019432208e40951,0x204931dcb1b1a483d41014d6c0c23,0x200921d900b9a25a9e530cd540ca1]),
(0xc980085a8c330c86618c33061412c6,[0x1020b98b480e4,0x4809c89601cb,0x4142c80399cc,0x414398720169,0x413b98801169,0x2242580740e4,0x904814d11861,0x225a0c071187,0x1aa1c1e521809,0x4141c895c1cc,0x140341e568d84,0x2241c8e6012b,0xc298eb509f0,0x1401b6042992f,0xe85b9810244f,0x14d80cc04bc85,0x414398b480e4,0xd20cca4be0e,0x614ba0d39488,0x224a20073087,0x1c849c821ac20,0x1aa80cc523c09,0x1cc3a0221ad2f,0x34b94d3bc88,0x10d71c895846f,0x224398b498e4,0xc0831aa13ca1,0x412010e82d26,0x226010732570,0x1051924609a5,0xe80398b185e9,0x1e06150730d6a],[0x284659c6c2ba0f434800a4a680389,0x41e64052b3b0a41880e6a8de40a89,0x2d4140130389c530c8c6bcd340b41,0x2d42405303b8653008c6bcd480b81,0x204931dcb1b1a483ca1028d6c0bc0,0x24ef6c104514ce0316110c2f82451,0x2962019cf805a83b0a322437c3141,0x14c202dec8050a3a5c32347a83409]),
(0x80f8841c2cd032478e0bffc0018000,[0x106291a238023,0x85198223810f,0x10410cc559c20,0xc521c480346f,0xc81146469c20,0x68310413aca0,0x4140da55a4c4,0x65221e70a8c2,0x222a00d1c0c4,0x222200b2c066,0xc519c487b48c,0x83408e6580a1,0x83415613b846],[]),
(0xc980085a85330c84610c3302941ee0,[0x2260d0782560,0xe81398b4bc20,0x1020b98b480e4,0x662be0d5814c,0x2712d2060dc8,0x10b71ccf13001],[0x4823300d49d4e28d687c09ec0a45]),
(0xc980085a89330c84610c3246160fc0,[0x168131c71bc20,0x1020ad2e180ec,0x4141c8e5812c,0x224398b200e9,0xa3331b05814f,0xc58c413410f,0x4809c8e6012b,0x1c75a0a00a5e2],[0x2dc96220d78867028c52049580a85]),
(0xd30010e118e63f083186360a0670c0,[0x2c408643012f,0x884b14e10061,0x128209cc03c61,0x109605c41286f,0x1282382c03c6a,0x2c13c893a006,0x891b14e10101,0x2f1192c020eb,0x188124cf18024],[]),
(0xc980085a8d321c84610c3346160ec0,[0x10b131c703c23,0x224398748164,0x4809c8e6012b,0x4141c6c70169,0xc51be0a0358b,0x2241c8e6012b,0x22438604ac87,0x4142d27181cc,0x8c1c1023002a],[0x41e64012b3b0a41882e6a8de80a85,0x19885944349de46c1c1028c408807]),
(0xc8180d8280f0f0c0501700c8660cde,[0xc522d0e62460,0xa62398b41c60,0x74c0222b1a6,0x643398b43ca0,0x416c1ea3b009],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_30 : OK 16 L17.flatten (d16_1_30.map (fun x => x.1)) := bat_ok (by decide) d16_1_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_31 : List (ℕ × List ℕ × List ℕ) := [
(0xc8300f0281b1e0c0d0360180c315a9,[0xc72ad0e0248c,0xa43398b43ce0,0x164331c513ce0,0x1c72a1660a480,0xe65912e2a00c,0x1845944f32807,0x107718292c004,0x8c0144f3ad46,0xe8301c548490,0xa472d06030ef,0x168218ee124ac,0xc14b4ee81503,0x1642b1c6788e0,0xee3216548480,0x1cc3948b43cc1,0xd4844373e08,0xc772d044b0a0,0x1a7324ae80568,0x14063e0323445,0x1472a1860c08e,0x60141ea4858d,0x2004a061329a7,0x853b98b33c08,0x607882d5a54c,0x74248e0acd0,0xa0710285a8ef,0x659c4c74089,0x1a733a082052b,0xa63e0328444,0x125721660b0ef,0x2004254d30827,0x903144c42967,0x802ad4c709e7],[0x39ab2260c53ca60890019c31400aa,0x41ee6b16a4a0e62906208105c0298,0x102f6c12e5810238ca6628a5c02aa,0x2c6d3b980329044944f80452002b8,0x2c6d3b980329044944f80451c02d8,0x20e9291907a8627340b098f640455,0x140f6c0441a8e1425c662cc240564,0x315043d6e6a4413148301c3140851,0x20e9291907a8436b960304f640855,0x35cb4aa0563ce610483020bc00a51,0x400e2bc4322d2151ccd62072c0c34,0x41ec129cb4b50720cc50043100c51,0x182f6c12702844195c862c9d80c54,0x400e2bc4322ce14a9a643071c0c64,0x206d132090388629dea5843400d60,0x41ec5a928391cd188a6004f6410aa,0x41ee6b16a4a0e6290620810601298,0x1807425cf811a1608aa58cdc012a8,0x2d2e335907a8643a04028431020aa,0x2c6d3b980329044944f8045002298,0x20eb129ed6386429a000a4134242a,0x358f839683a8c520c410241342451,0x2d413004521dac7250f80cec42506,0xc0410607339855a1ed5247382522,0x41ee6b16a4a0e6290620810682524,0x3dd0530e128d6033489408fec2544,0x41ec02928391ae10ca1598f64302a,0xc826add003d4909ca833071c3098,0x1c09729e60c0a3209ac42c9d830a8,0xc8232dd003cea0a4ac6a072c30b0,0x2d461012821dac7146f804dac3502,0x320a72d07311e010da1494ed44298,0x24107b9a81b0e53104b5043406098,0x390f3416a62401190e22b4de86218,0x208919ccb500ae63450784dac6405,0x1cd07b8830050b2b04a6a47386411,0x9a430de70396c2a6085046946500,0x25107b94c680a4398620ac6c86501,0x31aa18209438c7215e112c6c86502,0x198a240202bd2341dae5887e46504,0x1062729e50412809dac32cc247018,0x148241c2b5012e634d078cec47401,0x4a720e0f731a602d48488fec7408,0x292b1a1d07b08531da11010687410,0xa16bd46640e81a48b7087e47500,0x159023d6d7282231d201a0bc080aa,0x56041c645092e634d0794ec48298,0x1807425cf811a1608aa58cdb882a8,0x1807425cf811a260caa584ddc82b0,0x110d83c6a3b92c2984102ce5882c8,0x298b3a5ee44083080c5134de88560,0x3969281e40c067121ac328a5c8851,0x3e0e290e60244c0b50b50cdc08854,0x292b1a1d07b08531da110105c8860,0x292b1a1d07b08531da11010608864,0xcc129ab1b8a9220f078451c8868,0xcc129ab1b8a9220f07845208870,0x1cc86914c82c6203dc9094ed48960,0x3e0e290e60246c1350b504ddc8a30,0x28e3139a443cc5626000ace588a48,0x3e0e290e60244c0b50b50cdb88a50,0x11433080159dac7250f814ec48a60,0xcc129ab1b8a9220f07845008c60]),
(0xc8060c6298303cc85210c03c07cf00,[0x412398b43c60,0x6412d0e62420,0x645892e0a00c,0xa63e07114c1,0x2004254d198a4,0x8362e000a4c2,0x22721e0228a3,0x41711eb43003,0x96c1c8390a6,0x1e03a96c688c5,0x20e4a0c32a88d,0x41021e51b944,0x830312612e01,0x14b63e07114c1,0x8372d0203029,0x322e061312e,0xe41ae0672581,0xd3a9307a0a6,0x113945221eb,0x1ca0a1e523443,0x2272d030308f,0x1702312611c61],[0x2ced4b9824288f814c100c5040287,0x400e2bc4322ccd61c2952071c0c45,0x1870388a94354f72c81030f982544,0xc8232dd003cac6a5470a071c3085,0x19a849dea23a0b60c410145e46500,0x14cb641046bcee504031249406540,0x250553606188ee7840b230f987401,0x11a83bd653418a70c410249407500,0x110d83c6a3b8410312532ce5c8285,0x90c229ab3b9307840530c504880d,0x28e3139a443e00094cc4ace5c8a05]),
(0xc8c00c1a86378003c31831828ddc20,[0x22835002b883,0x10b4b986100e1,0x685a422641c7,0x68125cb81c20,0x2270d096c160,0x411c1696a005,0x410416928d04,0x20428022521ac,0x12872c07130c1,0x6e580227b527,0xa06c1e413143,0x180510e6821e5,0x684ba013b44b],[0x14504bd071a88b335c10302a82344,0xc0a488cb2b98d241e74045e07005]),
(0xc980087a8c333081e06cc30611b3c0,[0x2223a0943460,0x83125c881c20,0x830a56881dc2,0x8e4256708062,0x1c81a5670bc82,0x414c1046806a,0x22724646c100,0x6941041641c7,0x22824cd23943,0x834398b480e1,0x837256709502,0x64484e8131d0,0x647256708102,0x224c1c46806a,0xca03585141e1],[0x24cd60ce8829ee58405208cc43103]),
(0xc8c00c1a83378009c19830c207cf00,[0x41021a47406b,0x418352523803,0x12802ce613981,0x22715096c160,0x1054ba015b447,0x1054ba023840b,0xae580223b52f,0x1684984138dcc,0x836c1ea0b002,0x167325e071588,0x1e03296719584],[0x8a9711465bce3835810209740487,0x25329023bc6c835644b8b500c85,0x2d42404656352e7c004398db020a5,0x41ee6b16a4a0e6284041890648981]),
(0xc8c00c1a86378003c31071828ddc20,[0x221c1692a00d,0x4170d090416d,0x1674b9861bd00,0x12b4384138c06,0x1031256e81c20,0x1e8331cb500e4,0x1034ba025b427,0x8240cc0a542,0x10b49841391cc,0x22835232b804,0x10f31c8a5b00e,0x1a5241e008d42,0xeb325e070d88],[0x1d664b06a708ad43e01010a54048b,0x102f6c12e408e32994b030a300c89,0x25c11918652cad100e87c0c1020a9,0x30254994b691e743a03100cd48183,0x41ee6b16a4a0e62906208106c8981]),
(0xc8060362e0303c286206c0f3e1cc00,[0x18e591e218026,0xab711e238023,0x1878186442c09,0x641398b01825,0x8312cae61c20],[]),
(0xc8180d8280f0f0a0481b00c9818cde,[0xc522cee62460,0xc52398b3a060,0x643398b03ca7,0x8332cee03cac,0x12c820c512c01,0x120820e56b8c2,0x226c1ea4b008],[0x320a72d073148f0086d0a4ed40c15]),
(0xc8600c1a8336c021c81830c8063fc0,[0x102584834c00e,0x41835271b804,0x64809886ac01,0x10b4944160dc6,0x170411211804c,0xeb038c50a5e2],[]),
(0xc8060c6294303cc05210c13c07fc00,[0x41231cb2bc60,0x222398b03c68,0x622040c42cae,0x181288ef1ad44,0x6412d0e0a40c],[0x41ee6b16a4a0e628c41011070881c]),
(0xc8c00c1a86378003c29831828ddc20,[0x1285b987100c1,0x22725a35c008,0x895a041641c6,0x22241686a405,0x16943987080c2,0x64694415020f,0x8e580223350f,0x10b49841611c7,0x642b4507802a,0xad1c1ea11001,0x221c1c92a00d,0x12e4002238d66,0x2010d092ba0d],[0x320a72d077804368526290ed40c19,0xd8b43881019a53c1e9128abc8889]),
(0xc8060962a4303c905610c131ff8000,[0x8360a0559801,0x411b98b33c80],[]),
(0xd18018610cef0e18618303079e001e,[0x48385495818f,0x1493b00e09102,0x10c51c0e0bd22,0x2259507325f0,0x10c51c2203d2e,0x413b16f51509,0xe80b16f50049],[]),
(0xc8180d8290e1f0c0581304c0600cde,[0xa622d0e62460,0x64419472b00e],[]),
(0xc8060962b4207c905610c131f78000,[0x412156c03c66,0x64130c50402b,0x5128866402f,0x641196e02425],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_31 : OK 16 L17.flatten (d16_1_31.map (fun x => x.1)) := bat_ok (by decide) d16_1_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_32 : List (ℕ × List ℕ × List ℕ) := [
(0xc8060ce294303cc05210c03c07fc00,[0x64115c80242c,0x41221850286e,0x644a16e80805,0x10c2060502862,0x641218574020],[0x208919ccb50202095cc6bcdac0855,0x15683bc8a7418d4840311897c881c]),
(0xc8c00c3a86378003c31871830ffc00,[0x434ba015b500,0x43484107150b,0x1095b987100c1,0x430c1c928104,0x43805a4400a9,0x12b3202e60c47,0x1838082822d25,0x438040d438a9,0x1a48144153c60,0x128598413c1cc],[0x3170729ed20cc541c41024cf03007,0x21ea62d3008062291a7338cf47003,0x41ee6b16a398a4188204a10788981]),
(0xc818039ae030f021e80333cf80001e,[0x4133a07034ab,0xc522cee60860,0xc511d6e01030,0x643398b3bca0,0xeb31483131c1,0x300092d31d05,0x2281d09281a6,0xc509d6e11070,0x223c1a932005,0x128041ea0b582,0x1090358a0c1e2],[0x3d2a5b1ae41cc10148314059c8270]),
(0xc8600e1a8333c081e00c30c1863fc0,[0xe81256e01430,0x2243a095b4e0,0xc54398b4bce0,0xe832d2e008ac,0x2282d271b904,0x418350923803,0x10759441325cc,0x226c1c921c03,0x836c1ea0b002,0x1693b84133505,0x648358a0bc02,0x12b3b8c510101],[0x41ee6b16a49483120e10190742407]),
(0xc988085a8c330c86610c3306140ec6,[0x480b98b480e4,0x4809c89601cb,0x224398720169,0xe812d2e60c20,0x10e59c811a44f,0x1c742d2278023,0x1c81256700c24,0x414398b200e9,0xa60296f80d8d,0x10e19c897882b,0x33b8af4b568,0x10b71ccf13061,0x1c75a0a3125e1,0x224a2003b08e],[0x19885944349de46c141038c403144,0x1c507b9a86114b324610143fc608c]),
(0xc988085a8c330c82610c3306140ee6,[0x1c81256720c20,0x1c742d2278023,0x18e409eb080e4,0x1837950750166,0x413b98801169,0xee5a0030a5e2,0x22490e8831c0,0x1837ad45400c7,0x41622045a407,0x1023b98149160,0x10e59c03125e1,0x16a61cc508de8],[0x44b438c7510101b12d2bcabc0ca1,0x39e2235838250b514c101c8d08c03]),
(0xc988085a8c330c86610c3306140f06,[0x1c742d2278023,0xe20a0ac4816e,0x480b98b480e4,0xe872d221b02f,0x22720a723169,0x10e1256720c20,0xeb131c803c25,0x1c83ad2279023,0x10b71c0f0b062,0xee5a003125e1,0x414398b200e9,0x223a0ac70169,0x10111c895a9cc,0x4141c8e5812c,0x223ad2e60105,0x2712d2e63505,0x10b71ccf0b062,0x5831a613d41,0x4824ca10da1],[0x280e4c06f3344161d642a03480ca1,0x2963099cf809a93b0042a03483141]),
(0x9286a0666c0902064e1830c9803fc0,[0x416ad8818124,0x1877a54611401,0x4b0b5c440069,0xe84bc4128186],[]),
(0xc8180f8290e1f0c0581300c0600cde,[0x83331cb03ca7,0x10629dc480069,0x83615eb33807],[]),
(0xc988085a8c330c86610c33061412c6,[0x1020b98b480e4,0x10209c89581cc,0xee42d221802f,0x1c83ad221902f,0xe85b9811a44f,0x1c81256700c24,0x10712d2e00c2c,0x1677200f0b062,0x224398b498e4,0x167720af13061,0x414398b480e4,0x225a0c03918e,0x16a3bc2c19905,0x1c859c030a5e2,0x6831a50bd42,0x101709eb230e9,0x10b71c0f0b062,0x4141c8e6012b,0x10e19c897840b,0x46a4d070943,0x1c75a1a3125e1,0x412010e82d26,0x416010782566],[0x2963099cf809a93b0042a03503141]),
(0xc8980d8280f0f0e0501300c0780cde,[0x16871126380a3,0x645b986380af,0x64715eb430e6,0xe07a9c41206d,0x14b3bc221b1a4,0xa63e0123443,0xc540064831c9],[0x41ee6b16a4a083104073150702541,0x15683bc8a740c100c4c6a497c6441,0x1d6a4b8cf8350520c410305386540]),
(0xc8380c1a98363009cc18360a06701e,[0x1641b9882812f,0x16e2150978860,0x169220ae0086c,0x834b98b2bd00,0x1095b98410061,0xac7806b3a48a,0x16e4950413c61,0x200119286b027,0xe03358a13e01,0x645a5e5429cc,0x1055b84120123,0x1055a422181c4,0xc78358a0bc02,0x1055a441241c3],[]),
(0xc8e00c1a8336c021c19830c8063fc0,[0xcb4b98503d07,0x107725e60aca2,0xc53bd2b031ca,0x169320ee608a0,0x1694144e31c2c,0x1075a4a6081c2,0x22402047346b,0x167725e6100a1,0xa63bd2b531cd,0xee5a5e6100a1,0x1cb31d09004af,0x36c1ea13081],[]),
(0xc8880c1a86378003c31831828ddc20,[0x1697206238026,0x168725e7130c1,0x12b4398710cc1,0x1095b986100e1,0x1c95a06230027,0x1cb4a06238026,0x10b4b986080e2,0x12859841641c7,0x22725a05c068,0xeb4b9861bd00,0x10932e0070987,0x186381095416f,0x9028022621aa,0x16943986080e2,0x10b4b986110e1,0x85041ea13581,0x1c558c227b527,0xa02344178e0a,0x856c1ea0b002,0x802c1ea0b1a2,0x1e06296720cc5,0x1ac510e6821e5],[0x41e931588734833ac41028f08048b,0x31097116653ce3136010149740493,0x396f6c12438d02299400b0ac80c89,0x8d02246f038aa605676a0da80c91,0x41e930d886b84159c042a8f0c0d11,0x39832892869c9032de10286b02344,0x30f04bc624288b335c10142a82360,0x1cc96414b138a3235e1020d9830a8,0x41ea5b1a972062290e10185a488d0,0x282e6b170399282906078906c8981,0x1d7073d0c20d2a31441034ae089a0]),
(0xca60061a8333c081c18c3c01863fc0,[0x1662b988780e9,0x1075b986080a2,0x1a41a6027802a,0x90b56e1bc44,0x836a6015004f,0x838358a0bc02,0x10702cc50b982,0xc562d4f42407,0x3241ea131a1,0x1cb480a6121e1],[0x20ec5993020c4e6840f2a90143111,0x41ee6b16a41cc520c410250784330,0x3d4e4b4c780c452040b430b987101,0x250e81d4b3148c68c4103cee87110]),
(0xc8980d8280f0f0a0407b00c9980cde,[0x18e599e440065,0xab719e44b068,0x6b711067b0a7,0x1cb2806449cc8,0x16e200a67a467,0xec7a96408062,0xa662e081a404,0x1601b8c53a48f,0x226c1ea4b008,0x1602b88349cc8,0x1cc59106780a3,0x1a00a5e783848,0x418358a43c09,0x226a9103b00f,0x8b70ca63b00f,0xd09d095384f],[0x41ee6b16a4a0e62906208107c0815,0x41ee6b16a20c4941cc10150640817,0x41ee6b16a1040941cc520d06c0a15,0x41ee6b16a4a0e6290620810800c15,0x2c6a315c91208c6840783ce540c91,0x41ee6b16a0a507314831010784a0c,0x250a315cb20c41031a783ce544c05,0x2dcc4a1b0798e3114810289204c80,0x408e6b16a4a1e3104073150444c81,0x282e6b17003c473250520d06c8815,0x292e6b17043c2521cc310107888b0,0x38ea5b1af3250520c410405908a0c,0x384f6c10660d672a481028a3c8a14,0x3d2a5b1ae41cc3114810405908a30]),
(0xc0980d8280f0f0e0581300c0780cde,[0x643398b43ca0,0x64719eb43005,0x16829883801c9,0x14f38022231a3,0xc543a091ac04,0xf3a841231a3,0x642b98b43cc7,0x77a9c46a062,0x201292d7c0ec,0x83021e72b946,0x16033130188a4,0x22681ea830e9],[0xcc129ab1b8254910783c5000c15,0x19ac4412a73ce100c4522c5946403,0x99023d6d7286101cc9414bc86405,0x214f6c08710d89284065b8b246411,0x150e3b08a5b4c100c4f4c03e06501]),
(0xca00061a8333c081c19c3301863fc0,[0x1c83ac4930025,0xc5431cb03cf0,0x130089a438068,0xe832e0070985,0xa6431cb53cf0,0x1201388d43c2b,0x1d03802233505,0x10759441641c6,0x1683b986100a9],[0x286f7416c6840732505208c9480c3,0x38ea5b1af81483104064a059088c1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_32 : OK 16 L17.flatten (d16_1_32.map (fun x => x.1)) := bat_ok (by decide) d16_1_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_33 : List (ℕ × List ℕ × List ℕ) := [
(0xc8a00c1a83378009c19130c387fc00,[0x1c95a0a238026,0x41016045b469,0x12b43986080e2,0x12b43987094c2,0x226960372480,0xeb4b9860bd05,0xe6431cb53d20,0x128598413c1cc,0xa00b56e1bc44,0x38358a13c81,0x410160470da9,0xeb4b9862bd00,0x838358a13c01,0x10932e0070987,0x1095b986100e1,0xe65a1e04a9cc,0x10b4b986080e2,0x836c1ea0b002,0xcc381095416f,0x12b4382239406],[0x3c864b1ca188ad820e102ca540487,0x2d49105c8634c520e003bce480c85,0x41e930d886b84101d642a8f100d05,0x3c663a1aa5b1c980405208ae88183,0x384f6c106395245040c1aca3c8981]),
(0x6609304208d06e4a040d0a8073c020,[0x224ade50406a,0x702890f59801,0xac0c12f21c40,0x41819646280f],[]),
(0x640730821310f2d8081a00f99180c0,[0x641198f0402b,0x411994b0388f,0xc0591012bc43],[]),
(0x6c21301a1300bcd1b41401c99800c0,[0x64098f053c40,0x8309cd003c4b],[]),
(0x2219384209d04e4c048d4a0075c000,[0x412154b1c120,0x418196a7900c,0xb05810713dc1],[]),
(0x8f8001fe71d8e31c00e073871c0000,[0x2248dac440e0,0x1884b4e10086f,0x1a34882c040e8],[]),
(0x81f0983cce30006398ec0c00001df8,[0xa65116c6bd20,0x1aa4802230e05,0xa66100f52169,0xc44956c6bc0a],[]),
(0x84ce2cc661d1e13c40f8060c0001f8,[0x43784c76814c,0x430bd2d50186,0x620b4ea401ec,0x430b5095018f,0x1e3088c76014d,0x6d0b14f40049,0xa402d47819c9,0x430bd0d33147,0x236b14f49848,0x411b4ea491e8,0x221bce66ad4c],[]),
(0x838e31c7f000fc1f80e073871c0000,[0x1093bc436802c,0x1093bd6d10181,0x10979c436802c,0xa62002e80c4b,0x2218085799c9,0x12861d4b081a2,0x1074b061591ed],[0x414c1896e48405220e66bccf402c9,0x41ee6b0415a928398a41810846007]),
(0xc058e004c40301a84262c0f7878c00,[0x221bd8e02085,0x6d610413140b,0x1ec238011a046],[]),
(0xa1f0183cce30006398ec0c00001df8,[0xc45158b6bd20,0xc5625e40356a,0xa66100f49d6a],[]),
(0xc40663044631810193098e308c50e6,[0x223290e03ceb,0x1683ba0c100c1,0xe643a0c0ac02,0x4e3840a33d68,0x60824eb6a985,0x10b31c22801cc,0x10a089c7680cf,0x22439af3a806,0x8d03e0512121,0xce12d070302a,0x1c2504c77a160],[0x10ed10d4b33989441e10142fc10c3,0x27125ac3390b541e321428480e1]),
(0xc058e004c04309e05220a1c58ecc04,[0x2e2886443d80,0x1f00a84929d00,0x6c235c628161,0x142441e9284e0,0x1af184ca22405],[]),
(0xc058e00cc00309e05200a1558e480d,[0x1830b9ab290c0,0x24635c628163,0x6c6902b038c5,0x165239a300582,0xc2010ef6392b],[]),
(0xc43063044171810c10c86f802315a9,[0x1c622d07030aa,0x3135904052f,0xc72ad0e0308a,0x1c7298085308b,0xee2ad0653080,0x10431a338446,0x206a4aa1adf0,0x10a214e6781cd,0xce59ca40214c,0x8e514e60216f,0x1824eb1a98d,0xa43380a3bd68,0xe622d0e030aa,0x1c62ad0753080,0x8e3a9055bcc0],[0x8e30054b33989691107942f810b8,0x4043a18d5b8a3324507a82ac10d8,0xc0e104e65a8a9221b07b085020d4,0x2311d6a339a4625107942f880e8,0x1d04081ac5b8c928c507a82ac80f0]),
(0xc40663044631810193118e006c50e6,[0x16860cc702a0e,0x2272de03a546,0x64694084b1f0,0x12d23e0508c02,0x16733a0c10c01,0x10969065031f0,0x6661ca85aa0e,0x4a081c76996f,0xcb01d4263830],[0xc4b7c1c66b0aa2250101c6c412c4,0x8864a1ca83ced2b16100c1444894,0x41e6189c56b16a2250101c6b06284,0x8864a1ca83ced2b16100c1606884,0x212a189c583ccd2316101c15c82c4,0x212a209c683ced2b16100c1589284]),
(0xc4606604433301182070cf01860cde,[0xea720cb100a1,0x1c83a98228026,0xe81314e82c20,0xe853a012b04b,0x14e3a0a608162,0xe80ba0c2ac4a,0x414314e480f0,0xee520a610161,0xc55814e23d03,0x10372c2c2c0e6,0x10a71cc510161,0xd23e0930865,0x1e0335ca204a3,0x1ae3a82233d05],[0x34c87ae0a71d23114810308a81270,0x10a732da954103131c103c2382c44,0x2daa7b91049cc100c452306e86203,0x3d28599c760c50694810288b484d0]),
(0xc4c0601c46300d301311883c0c50e6,[0x646a125031f0,0x227198051167,0x12828c8d03e0c,0x1282358500e0f,0xc7501c26ac2f,0x83814096bd88,0x220314e82d04,0x41581c78194c,0x204031a50a122],[0xc8b4a1ca6b0462be0101c65c4894,0x25061114783d6e2b58100c6846884]),
(0xc406630446318101b09186336c5026,[0x415a880734c7,0x4172de031547,0xee3298810c0b,0x12080c8d43cac,0x1a523e0908c02,0x160098a473047,0x1815c1c720cc5,0x1ca119e03a02b,0x1a5790690c002,0x74314e82c66,0x3620a93be0e,0x200431a939066,0xe65ba0c52001,0x1d03298758d01,0x7599ca62050,0x6659dca8202c,0x1a0790650c122,0xcb1388053027,0xc53ac41611d0,0x4814cb4898d,0x2250166790ed,0xf1b5ca28909,0xe0718685a982,0x1c75186813001,0x16861d2332a0e,0x225814e2bce4,0x16d118a454027,0x41581ca23ce5,0xc702d0c53a02,0x14c41d3072c66,0x1c70298859862],[0x41ee6b10a30ceb488a101029c0453,0x144b48d48330ee6be0101029c1243,0x120100de25b9ac4a0a63a88b01245,0x41e6191672a44a431a103865c4988,0x150c4b84f58da1040863a88b08451,0x1c821c18f53565424c10388688644]),
(0xc430630441b1810c10d05e030315a9,[0x411a12f801ac,0x802a92d309eb,0x1824eb1958d,0x208031a330447,0x1417150f3b40b,0x166381c58288c,0x144299e0589c7,0x1098082d03c6c,0xc172d0c040e5],[0x3e0b104ea6b128700652186d04885,0x41e9081c86b16a3984520c6e06881]),
(0xc4066064583031019c1508c267cf00,[0x8e52d030b002,0x415b9251bc0a,0x206431a71a404,0x1a903e07114c1,0x6b201c18284c,0x22539af59403,0x76a506831e5,0x141008647b96d,0x20509cb7948d,0x190300644ad07,0x1430102233968,0x1a9014c70be02,0x1c152de221403,0x605116e33048,0x35ba0452182,0x1a92be0711801,0x83538c05b102,0x3611065aa0e,0x1ed48022328a7,0x2b009434b885,0x645ba0c1200a,0x1788a972daa,0x172de552444],[0x30a7729e9241a01990112c8b81225,0x10ac7356a41ccf80c4102476c48d0,0x14c87c1cb21d2c68c410288186890,0x672412f729ac2990112c8b88505])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_33 : OK 16 L17.flatten (d16_1_33.map (fun x => x.1)) := bat_ok (by decide) d16_1_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_34 : List (ℕ × List ℕ × List ℕ) := [
(0xc430630441b1810c10b06e030315a9,[0x221a50c6820f,0x16639180509c5,0xa87282f33407,0xa472de032547,0x2268c08831e9,0x9688a482de3,0x12868c02831e1,0x221c1ed62120,0x50031a33212b,0x144281c77accd,0x16601c8a838ac],[0x409635c483c685a8473147a012c1,0x41e6180457358b524883847804885,0x3e0100cae6350952c463907886881,0x31a9081433988b438507947a082c1]),
(0xc46066044333011801f0cc31863fc0,[0x22831a438068,0x10e3a966080a2,0x107728c510161,0xee520a608162,0x2280d076a984,0xe8538cb080a2],[0x35cb6292f3a0c1014831405cc1243,0x41eb4a1ca69cc5204031308606203]),
(0xc418618410f0c106180437c1e00cc0,[0xe4181a1289e6,0x6402ca613941,0xd13e0119d24,0xa61ace07408a],[]),
(0xc4c0601c46300d301291483c0c50f8,[0x646a1307b0a0,0x1071b9af0a802,0x1092906d63e00,0x4b00546838ec,0x1463ade0111c1,0x6b6092009e0e,0xc03a92d091eb],[0x10434254e7c1a72ad810181444894,0x8a37c1cd5b147221210181886884]),
(0xc04ce004c20305e053026154cf6009,[0x6e6044603d65,0x1f0428043a4a1,0x6e3082c0156f,0xd12c8c34069,0xe00be0a3250e,0x242810a63e03,0x1821b5c628164,0x4160da62bd6e],[0x2030708893bd4502c6d6183486015]),
(0xc43063044171810c10d06e030315a9,[0x411a12f801ac,0x1c63918050965,0x1824eb69583,0x1c1029877ad05,0xa452de03a5c6,0x8141c669d83,0x12868c100b04f,0x1a903e0328444,0x411c1ed62120],[0x4044254683ca35b84d61c68c12c1,0x4464a1ca6b1670106f8146544885,0x18ea081236b08b4385079479882c1]),
(0xc406606454303109b21600fc667000,[0x22228055b46e,0xc569c414adf0,0x415156369c8f,0x64138a05202b],[]),
(0xc4c0601c45300d301291883c0c50f8,[0x6e120ea63c20,0x10980c856bd80,0x1cb1198051027,0xe6029617b84d,0x70031a512121,0x12d03e0530c87,0xc772de012541],[0x408635c483d6a11cc91947a41285,0x3e0e20ceb4a1422b58101865c4894]),
(0xc4066064543031019a1508c067fc00,[0x128694c7831e0,0xae2002263c68,0x14e0ade019844,0xa63c1ed60109,0x168710c01c14c,0xc581c096bd88,0x1601ba0c1188a,0x20289af22923],[0x148b6b14e4a0d078c4101c68848d0]),
(0xc046e004c30301a253023134ede100,[0x41335cc19560,0x1eb30dc138049,0x4d6040458ca6,0x12a190ef6a010],[]),
(0x8478c21e0cc832c0478433f9f80000,[0xa6611a21802a,0x64618e250025,0x836054513cc7,0x2c208c503467,0x41214ec03466,0x222b00d1c0c4,0xc42b1ea10061,0xa3331ea12481,0x41230072c066,0x4c2840d1c0c4,0x416b16728e06,0x41611a6180a7,0x832b1ea100c1],[]),
(0xc4066064543031099a1608c067fc00,[0x1283b590280cf,0x22238aa5bc60,0x22228055b46e,0x1c5228080bc62,0x1a903e07094c2,0x222a92d181e4],[]),
(0xc418638450f0c106301433c9e00cc0,[0x832ac07708ca,0x18459dc6080a2,0xab3988363950,0x1661b8e553080],[]),
(0xc40620e454303109b01600fc667000,[0x4122c0571c6a,0x830b8aa02162,0x837284b41420],[]),
(0xc058e00cc08301e04242c1c54e404d,[0x6c335c409560,0x1ae62ca408066,0x10659c6e4bc20,0x1a88016150d25,0x6c239ab004c5],[]),
(0xc0b0c01d810603c00b638547100c26,[0x185139a4098e0,0x4121c0d728ac,0x41710a703589,0x85639a231c20],[]),
(0xc430630441a3810c10a86f800315a9,[0x221c1ed60128,0x1c551cc402161,0x1c522147784c0,0x1483902503dc6,0x1c53290403ceb],[]),
(0x804ee004c30301e2530231346de100,[0x12a190e86c1e0,0x41339ac0156f,0x1836852613d64,0x20131e53388d,0x20f40144724a7],[]),
(0xc43063044171810c20d0680f0315a9,[0x1281844f601b0,0x812a92d581e7,0x16e32980220e5,0x20820eb6a983,0x9808e669183,0x8e299e03894b],[0x41ee6b16a48907314830042980151,0xc0e105287c0e53116d6288500155,0x40e31d4b7c0682244d6147901151,0x31ae4a1607c0c7214611286604905,0x18ee0816a7c0891a04d6147908151]),
(0xc406630445318101a311480c6c50f8,[0x10928c8c7820d,0x411a5676980f,0x6649c4162c10,0x14e0ade03a046,0xc05ba0c510e2,0x109690657b200,0x1cb3a980120c1],[0x41ee6b16a491073144100c29c0147,0x106b7c1476b04e2a12101866c4914,0x2122181c17c0cd2316a29c1648145]),
(0xc460660403f3011801e0ff31863300,[0x22831a438068,0xc53a16a101c1,0x10629d4e10161,0xe0320225b0ae,0x226be0428066,0x4168cc521df0,0x10759980289ca,0xd13ca61a824],[]),
(0xc40663044623810193118e006c50e6,[0x10b70cc70418a,0x16860cce828e5,0x41519e0591c7,0xeb0194263830,0x1900212538c86,0x1a903e0508c82,0x1407046b7b4e2,0xc33a16e83140],[0xc4d72d2683cac220e10282cc1644,0x106912d07634ce2c1e10288882d04,0x1dc2499854356f50e010108688644,0x2c44635093146e3c1e10288849604]),
(0xc430630441a3810c10d05e030315a9,[0x1eb2b5ca08089,0x224c1e3021ac,0xc13ba0c2a160,0x14e219e03a0ab,0x1824eb1958d,0x26be0352124,0xc03a08a609d0,0x10b3b146081d0,0x16e315872040a],[0x30a77290102ccf489a480c8b80551,0x40b7246c83daa21c462a03181451,0x120100da62a98f11d697208b02511,0x825024875b1a6538707a0cf82d01,0x141414ec4b84d33d6480c8b08451]),
(0xc430630441a3810c10b06e030315a9,[0x10b3314e100f0,0x221c1ed60128,0x10b31c507018a,0xc75ba0c2a004,0x221a5006bd90,0x13a0aa63dd0,0x1eb214495340e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_34 : OK 16 L17.flatten (d16_1_34.map (fun x => x.1)) := bat_ok (by decide) d16_1_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_35 : List (ℕ × List ℕ × List ℕ) := [
(0xc430630441a3810c10b06c130315a9,[0xcb239203b0aa,0x1a65a54581002,0x10b3314e11c10,0x1ca29de15a004,0x1457102f3340b,0x16138145835cc,0x8604433be0e,0x1a9008a41adf0,0x14c3a166089d0,0x263a0ae60150],[0x25cc2a0e1029e6689701908b0062a,0x360872d872a5ea080c4188b080d30,0x30a77290102de6125b01908b8242a,0x1061495475b80c43ccd808a702c22,0x1061495475b80c43ccd808b082d20,0x4062580c1539283bdac2908b88470,0x360872d872a5ea080c4188a708530,0x406d500c14144763d697108b08660]),
(0xc40663044623810192914e006c50f8,[0x642c1ed60128,0x663ba0c10101,0x16f1292d71020,0x16a099a071047,0x12d1be0509002,0x64825056bd80,0x1ca099e03a04b],[]),
(0xc428630440f1110c10703e03019cf8,[0x1091040383d8d,0xee328ab00c88,0x8b31600524ee,0x128104101b1af,0x1cb2986703144,0x8372de502547,0x802b5667c149],[0x41ee6b16a225073144100c2bc22c4]),
(0xc460660443230d1801f0cc31863fc0,[0x10e3a98230025,0xe81314e02c30,0x1c7520ab0b0c2,0xe853a0233025,0x60810414bd8d,0x147720a610161,0x1820c1c8180e4,0x1483b9a612ca1,0x1ca3944133d0b,0x1ca321e0588a7,0x20e61c225a069,0xe80b14e1ac50,0xa65814e6bd09,0xee520a610161],[0x356e498ef81181028a312054c2c44,0x29097adcc80c4731481034be82cc0,0x35cb3a92f81901014831305602d40,0x292b7b91068c4520407330c586203,0x41ac4990b50c4f394810388d484d0,0x402f7358b525073148310109c8cc0]),
(0xc4c0601c4632013022894e006c50f8,[0x1ac8242228064,0xe60a80d73c4b,0x223ada0740ca,0x415a9803a5c6],[0x20ed7298983cc520c4102c2cc1047]),
(0xc406630446320101a289483c0c50f8,[0x14609c0d7244b,0x1e6535c248024,0x413b5ca03cc3,0x1ab02a0611c81],[]),
(0xc4c0601c46221d301291483c0c50f8,[0x4143a0c52c60,0x163130e0825c1,0xe09d0333c4a,0xa04906c6a20f,0x1901a12509002,0x1ca389e00a0cb,0x10b6088072a01,0x16601d424b82d,0x19040c8512401,0xe10cc743c2c,0x46be0552126,0x1eb51c8d72406,0x2010d4e820ec,0x6b6092009e0e,0xe120ea1bc2c,0x2001a12509182,0x1eb398ad7112a,0x96be0530c87,0xca71c2b0344f],[0x41ea4a0c51048d1b00e3accf80c29,0x41ea4a0c4600ad1882e3accf80d21,0x41e75a9c920d062b4410308882c28,0x41e75a9c868926290610308882d20,0x418b414ea4b9e620c410348bc8423,0x2dc72a54120c0c334487c0a708429,0x408f324ee6ac4c5150100c4fc8443,0x2dc72a5406882c310687c0a708521,0x41af2880a7242c310683aca708541,0x408f324e22a1cc5356100c4fc8603,0x41af2880120d4c339283aca708609,0x406f324ee6ac8c5150100854c8c03,0x5402ad8e7c12619d026901909421,0x1412ad893a1c61be026901a49441,0x1412ad8e7c12619d026901a49601]),
(0xc41861846030c106300c04c0780cde,[0xb5386611481,0x1ae3bc830a802,0x3510a67a1cd],[]),
(0xc4c0601c05220d301291887c0c50f8,[0x1cb389200b0ca,0x1eb3254d200ee,0x16f498ad72887,0x1ca100e60bd68,0x411a0ea63810,0x6b101478342c,0x1c3120ea63c20,0x20040c8513581,0x1a04be0530c87],[0x120100da62a8e25b90f6248b02429,0x21a5325823b9eb5408100c8682628,0x10611140f835073396a624a702c09,0x827030c54254e1c1e46accfc2d01,0x148d5b8e353110488c103c2142d40]),
(0xc4066064542231019a1508c067fc00,[0xa64c1e7621a0,0x16f135ca49820,0x1902a12719804,0x221a8a07348b,0x1ca209000bc6b,0x1ca111e01a02b,0x22581ca4906d],[]),
(0xc41861845022c10618140b01818cde,[0xa67118301d6a,0x1eb1a92d70881,0x10b6144132a0e,0x830292d73d65,0x64519a501d6e],[0x41ee6b16a4a027314831010882603]),
(0xc43063044172010c20c8698c0315a9,[0xea594c4035c1,0xea3356500489,0x41825006bd83,0x1ac82406088e3],[]),
(0xc406630445320101a309483c0c50f8,[0x413b5ca1bcc0,0x146680e14ac44],[]),
(0xc460660440f3011820703f0186331e,[0xc53a16a101c1,0x107299cb10141,0x1e7335ca08ca2,0x22281af424c7,0x2000b1a939048,0xa64384153ceb,0xd13e0931025,0xa641d6a135c1,0x1853c1cb08d02,0xa831d4b0c1c2,0xa6100e86b82f,0x1ca5986503ce8,0xe00a0c582c4c,0x72a0225b0ce,0x22380a683d0c,0xc3c1cb11101,0x10629d4e10161,0x1e0335ca090a2],[0x314d7412f4040520c4732d08803c0,0x3a0d629e94148100c4732d0880530,0x29ed3260e61d031148102c8b41270,0x41ee6b16a49cc520c410210881530,0x3a09435ea61cc31148102c8c01630,0x3a0d629e95948100c4732108823c0,0x314d7412f5840520c473210882530,0x358e83d4b4948730c4102108883c0,0x192d53dd060c474148102c8b484d0,0x21a97414f60c473148102c8c086c0]),
(0xc418618410e2c12618703f01800cde,[0x83728c501d6f,0xca238e50206b,0x6451d66780ad,0x6432cea034ae,0xe96be0218024,0x1c73288343d65,0x645b9a953c05,0xa672d001c14c,0x643280773cab],[0x106912d07635467040583c888005d,0x18a96b1045894100dc783c8840075,0x825024875b10d329c383ccf80255,0x15a82312e7c143118e102c8ac8074]),
(0xc4066064142231099a1609c067fc00,[0x142238a15bc60,0x64128055a02e,0x142204055b46e,0x8a10c055a02e,0xe0341ed4152c,0x105b1a919cc4,0xd4be07114c1],[0x825024875b06f419ae540cf82425,0x18a96b10e790eb50c410408902503,0x18a96b104588ef5040e1c08842621,0x106912d07634af538c10408882624]),
(0xc418638450e2c10610743b09800cde,[0xc522c075406e,0x7824cb69182,0x1276ac5023023,0x8359dc6480ad,0x1ca311001bcab,0x835a92d33cee,0xc559d4363890,0x12d3806413d70,0xab219a77406a],[]),
(0xc04ce00cc20301a452025165cb4209,[0xcb1b40112584,0x806a44653d70,0xab0b5cc80860,0x6c139a600565],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_35 : OK 16 L17.flatten (d16_1_35.map (fun x => x.1)) := bat_ok (by decide) d16_1_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_36 : List (ℕ × List ℕ × List ℕ) := [
(0xc428630440e3810c10f03c43019cf8,[0x8b316095340e,0xee518682300b,0x14559da030c8e,0x85519e05a5c7,0x16639580525c4,0x16621d302b00e,0x184341c74a161,0x1eb2b5ca49061,0x1cd2bd640a923,0x14e395035bc06,0x14c3a1661c1c1,0x553d641a5cd,0x8c31d3070568,0x16f5142d2246e,0xe95c0ad60486,0x1ae2142f58d2a,0xcd290295c1ea,0x12a234d078565,0xa022dea339a9,0xa0228ee78d6d,0xc061d2b4160e,0xe0330ae40d70,0x659d24740ac,0xa053cc41a5cd,0x45960651d2d,0xb219a582547,0xa2b8e61a08f,0xa0234ea48d6f,0x73394540d6c,0x77216664143,0x161224e66b0b0,0xc08308b3b928,0x1c13a08a1bccc,0x1c140cc75158f,0x160225c6830ad,0xa70c85434ef,0x816a545819eb,0x25234ea48d6f,0x812b4eb7c149,0x805a5456bcd0,0xaa239af58c06,0x2055a4e66b081,0xef50c85435c1,0x1c041dea3106c,0x1c050d677b0a8,0x161225c66b0b0,0x1417950369dc4,0xe1720861c14c,0xe50cc72b10f,0x244ade5839a6,0xc13b08b825c8,0x2a1b9a542de7,0x1d05982c22127,0x160340a4634e9,0x256bd641b92a,0xe13314e80d0b,0xa452de0325ae,0xc75ba0c2a004,0x1a62254583d61],[0x39686c02f288e05312620ca700139,0x9a15c10c4b80753ca620ca700255,0x2e01135e04958a3a1c620ca7002e1,0x360872d872a5ea0044620ca700531,0x36062b167721ea20c410248d00538,0xd24830e273cad3214102c9280d30,0x2868624877c0c2695c102c9281254,0x2dc72a5406890f0b20620ca701609,0x41af2880a725076056620ca701611,0x2465728cd83c823a18102c9281614,0x41af7088a2a0c758d810248d01618,0x25cc82d011354f01ca620ca702055,0x20ab830c31354f21dc10248d02254,0x416c4b8ea114207a1a620ca7022a1,0x3203135e44396a398a10248d022e0,0x3e074b08850da5309c102c9282854,0x3440495475b82c43e0620ca702c21,0x392a1140f8358141d6620ca702c41,0x41ed538c548ce82098102c9282c44,0x150a1388f8356331d810248d02c60,0xd467b9a2641072152102c9282d20,0x41841a5057284669de102c9284138,0x24a0689e15c0e8629c620ca706019,0x3dc61a8a8624443b60102c9286118,0x8aa724ec82de8081a620ca706209,0x21c4689e3640e65a8a10248d06218,0x29cd83c474b0a44186102c9286288,0x25877c04d539062906102c92862a0,0x144f8342872d4c3812620ca708069,0x394548d04831a7119e102c92880e8,0x312850ca67b8ed1120102c92882e0,0x15275b9886c0017a84620ca708449,0x3907615666c0837a8410248d08468,0x39e2640e41a4c82b54102c9289448,0x320273da61a88541d2102c9289608]),
(0xc038630440f141062071380d81cc1e,[0x12e214c77b060,0x8e5a8a303ce6,0x1281040d2be0c,0x8730dcb01549,0x64538eb794c0,0x14b3ba001a0c4],[0x41ee6b16a4990720c410142e8015c]),
(0xc058e014c04301e05202a1c4ae408d,[0x1835b5c4094c0,0xd05844961da0,0x8c70c4603565,0x1660b4e960803,0x162680c483989],[]),
(0xc058e014c04301e05200a1c5ae4845,[0x184335c301561,0x225c08c381a9,0x166005cc38c89,0x18470c455b406],[]),
(0xc058e014c04301a0d202a1c5ae4085,[0x16468c4603981,0x8c70c4603565,0x1eb098644b807,0x14994f68ceb],[]),
(0x6609384208d06e4a040d0b0173a020,[0x4179590010c3,0xa922c2238c0e,0x418180f20d85,0x35954271828],[0x41ee6b16a4a0e62906100908c0417]),
(0xc41886070004c047f80330f619b300,[0x222396f01868,0x41590cf1b80d,0x1036902253807],[]),
(0xc430860700041c5a788233807180f8,[0x1c540c8a33ce0,0x8353905798e0,0x1e82b803524c4,0x14722180725a5,0x1e7728801b0a9],[]),
(0xc406860700047059ba03c23196001e,[0x414154e33ce0,0x22539a8018ef],[]),
(0xc40c860700446053780382631881a9,[0x1f00ad2531180,0x242ad2c33e00,0x186595b078024,0x20f2848958186,0x411994e6a1eb,0x1ed1ad4033041,0x1f02ad2c01026,0xe04092e1914d,0x1ae50928798e3],[0x41e93ad0c039aa20cc5104d404425]),
(0xc406860701046051f80382329c10f8,[0x22535c8018e3,0x4169cc853803,0x1c303ce24a825,0x20f59404624c3,0x1413898343dae,0x20f62564198ad,0x41539a8018ef],[0x304f82da6728a9410e100c4f44207,0x41e93ad0c039aa31483104dc44215,0x2dc3490c763d022b601028c444407,0x41e93ad0c039aa31483104d8c4415]),
(0xc406860701046051f80382729c00f8,[0x2250d0d018ef,0x22335e342960,0x1ed12d4303026,0x413a06d0194e],[]),
(0xc4308c0701018dcc706606088c50f8,[0x2278ccc040ea,0x418186c43ce0,0x221c1e701989,0xef1186c02c2e,0xec8186203c2b],[]),
(0xc406868700043059ba03c23196001e,[0x10111547339a0,0x1a24040a32ce5,0x282b9a23a8c0,0x22535c8014eb],[]),
(0xc4c080e704060d3641f806cb81cc00,[0x222c14460069,0x83539a6100e1,0x414bca072988,0x414b1cf2a910],[]),
(0xc41886070084c166780300c231168d,[0x12b2c1ec088c0,0xc12b1cf5a410,0x12b33e0c104a0,0x92c1c73202c,0x169641e22b4c1,0x1e71a8a12240e,0x1e85384019924,0x8050c4d3ad0e],[0x41ee6b16a4a0e6290620810904b01,0x44b6b00a19cb0498887b85c86111,0x2dd07b589410a6388600a89d86301]),
(0xc41886070084c166780310d6313285,[0x20f5944602581,0x64539a778500,0x2262c0d3120f,0x1862c1eb00829,0x14821c401a5ae,0x293140e81dec,0x60390a16adc8,0x10a3808d4886e,0x1e71b80552424],[0x3e0a60829014875b5033385206029]),
(0xc40686070204c161f80140b2941ee0,[0xef1b8414a805,0x22435c700d44,0x10f7280249026,0x1e058cc50b982,0x851cc96c1c2,0x605b4b011d81,0x1a0090e85c142,0x200619a42a169],[0x2dc2494c7621e46c061028c284407,0x41ec019093b9a55a883104f006015]),
(0x980606600fcd0d985600c8c0780000,[0x6521a0d0a002,0x40298291a9e4,0x811896c280e6],[]),
(0xc41886070084c566782300c611328d,[0xc90be0c008ae,0x6e3848a03d05,0x20f3256208185,0xe14246e81540,0x1c740d2121540,0xcc2c1e90082b],[]),
(0x8426860704043051f802c23396401e,[0x41539a8018ef,0x20f20c0b730c9,0x223b5c829940],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_36 : OK 16 L17.flatten (d16_1_36.map (fun x => x.1)) := bat_ok (by decide) d16_1_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_37 : List (ℕ × List ℕ × List ℕ) := [
(0xc41886070084c466f80310c6113285,[0x20f32d21600a2,0x612396f41407,0x2743a0921403,0x2a721e438869,0x1f06256d28446],[0x2dd07b5894148730c41028b106300]),
(0x804ee044c30301e2528231346de000,[0x222156c039a3,0x225b5cc014c4,0x1a20b0653008b,0x41291cc6ac03,0x22339ac0156f],[]),
(0xc418860700c4c166780300c601968c,[0x16913e0c014c1,0x266144f02570,0x1a91414861c20,0x265be0c124a0,0x895384f41807],[0x2dd07b5894148730c41028b344303,0x82700e05790c86394d4ac6644903]),
(0xc418860700c4c166780300c231168c,[0x1690944c019f0,0x1f06144102566,0x816a9621bc07,0xa26182b03e09,0xc162d222c1e0,0x12b331e228410],[0x2dd07b5894148730c41028b3c4303,0x41e900da862961218e51386ac4903]),
(0xc406858700053079e60cc83000331e,[0xc5128ee6a420,0x224396733c05,0x41334e802caa],[]),
(0xc40c86070244c163780300e2341781,[0xc163e0428169,0x1ed20d811016a,0x806ad028186c,0x6a11c8d0050e,0x1e850920199c4,0x286aa001a487,0x1ed22d4260061,0xc12b1eb81009],[0x40a609e9821ab3b8a4198520420d,0x2dc3490c7621e56c041028c1c440d,0x41ec09109039a25a8a619cd544a09]),
(0xc418860f0084c166780110d6113685,[0x670b9a42a900,0x88535c3104e0,0x64685475b900,0x107539a300489,0xe86854483860,0x64539a8784e0,0x205b4b021d83,0x14072488308ef,0x1ae1a0a752424,0xe5246779506,0x3090ae6bceb,0x119d6d74085,0x8068c4a0bd0b,0x1c038d2a2bd01,0x206c0676150b,0x141221ee6a467,0x1ae2282779503,0xa73d0430869,0x2a2216d74067,0xe53ce349486],[0x212f834aa30c870044e5b00881254,0x2d4c69cd02882f490607203b013c0,0x296e83cad31067488206203b0160c,0x212e805ab618e3010af50870c1845,0x212e805ab618e30148f5087101849,0x358e8050b49483018ef5087101885,0x212b505ae61cc37948080870c1889,0x212a5b4af3106770820830088208b,0x2d5071ccc2844f00c896a03b021c1,0x31aa58d30418e1010af70870c2264,0x251070d8a690a179cc05887102268,0x31b070d2a41cc1790a058871022a4,0x31b070d2a41cc17948058870c22a8,0x296d63cae30c87004498203b0240d,0x18ac69d705106f488207203b0520c,0x18b071d6c50c8f004496a03b0600d,0x14ce83d4d58827490606203b092c0,0x14cd63d4e5844700c898203b0a0c1]),
(0xc418860f0084c166782300c611328d,[0x147439a348480,0xee40d2101544,0x6a239a8784e0,0xe80b5c381140,0x148235c710460,0x14819c01225ae,0x9285e63b990],[0x41e93ad0c039a4198a20a8d400b41,0x41e20accc035c8224653a8d480b81,0x2dc3490c763d0d28820540c1c21a1,0x50638c8c2b5cf5080b4c0f882321]),
(0xc418860f0084c166782300c611328e,[0x224c1483340c,0x1213ba0551808,0x12d088e862a00,0xe8728044b461,0xcc814495bc20,0x2f3240e628a2,0xea439a308089,0x4752121241cd],[]),
(0xc40686270204c161f80140b6141ee0,[0x486a861238e0,0x41728670350f,0x224340322cea,0x1077286203429,0x1434092e6bce1,0x2268d470390b,0x645b4018204c,0x45b5e262830,0x41435c322cea],[0x358b5050e490a3782063887181845,0x358b5050e49483782063887141885]),
(0xc418860f0084c066f80310d6113285,[0x83685470390b,0xe8539a300489,0xe80b5c402870,0x83539a778500,0xe37054403505,0x1046a82713860,0x674054d0148e,0x881a82e688e0,0x2a3b5c91bd04,0x1685120d1844e,0x60090ae5bced,0x119d6d74085,0x41a1ea089cd,0x1cd51c8348505,0xe38d2a0bd05,0xa41a82d72cef,0x4740544835c9,0x43239a152d0f,0x2a40c443bdae,0x1cd50c88784e5,0x2a19d0d74085,0xa2341e90b98b],[0x41ee6b16a4a0e62906200509000ab,0x256d719e081d0c10c855050900a54,0x296c698ee40c8f004458241301055,0x296e83cec41066288206a4130108b,0x296d719e981d0200c856043281254,0x140b5408f0a4e36a0cc7083c813c0,0xae7c02a220c36a4ec5883c8160c,0x256d715e0820ec090665090901854,0x41ee6b16a4a0e6290620810981a04,0x342b6204432407815ee1a82901a0c,0x256d719e88044c0148750d0941a14,0x2d2e6b20a790662a0e20810981a40,0x1c0f838c90946d6104852cb3c1a44,0x140f838830a4ed6090652cbf81a48,0x3e0d719285948c0044750d0941a50,0x102f838a30090d624e652cbf81a84,0x8cb621a4095e78240e1a82901ac0,0x41e93ad0c039a4198a20a8d541b40,0x3e0162c07418a41b9a24a8d541e04,0x256d719e181d0c10c855010982029,0x41ee6b16a48826390a040d094202b,0x184c59c236812873cb0228290202d,0xb07b42a2204e31d2c1acbf82069,0x41ee6896c520e629060484328208b,0x3e0d7192158c8c11d0550109820a1,0x2d2e6b20a790a63882040d09420a3,0x4907b40a29d2e3204c1acbf820a5,0x4d07b40a38cae4088c4acb3c20a9,0x41ee6b16a49d0530c8100909020aa,0x5ac59cc313ca87013022829020e1,0x41ec09109035cb114c33a8d5421a1,0x140f70c8b09d306190d5083c821c1,0x20f07196d50c8f004456241302254,0x20ed63d705106628820724130228a,0xaa58c2e2191061d2d7883c8240d,0x3e0749001414cb135c3628d542429,0x102b540af020c36a4ec7083c8520c,0x20093ae0c798a41b9a20a8d545a04,0x102f70cab0191061d2d5083c8600d,0x200c09209794cb135c33a8d546029,0x48e7c00a2a4e36a0cc5883c892c0,0x10162de7839a4198a24a8d549a40,0x107491e1835cb114c3628d54a0a1,0x48a58c0e29d306190d7883c8a0c1]),
(0xc40686270204c161f8014076141ee0,[0x22435c3200ea,0x480a867681c4,0x28135c702864,0xe868d4183840,0x225200e68ce4,0xd5907012181,0x2240d4d02cee,0x107728624b420,0x414340322cea],[0x251070d8a694817816638870402a9,0x2d421a510291af3b1c10183681388,0x358b5050e49483782063887041889,0x150e83d43591a93b0410183689288]),
(0xc430841f0105804de06e09808ddc20,[0x22539a54a080,0x416a14583880,0x85435c20282b,0x412a80e1a48d,0x14228403225ae,0x22535c51a089,0x6e024a13a84f,0x222906a701a8,0x85729027b420,0x1471a4a26382f,0x41694881b80a],[0x41ee6b16a4a0e6290620810940055,0x296e83ca340927235810183d01614,0x396a19829200ad43e07130a481a05,0x396a4a064308ed2be010309d41a14,0x20a21bd7053927235810183d05214]),
(0xc406846704058047e18e083207f0c0,[0x417214303486,0x646a90103845,0x416a1440386b,0x837290103449,0x64435c202830,0x22539a40206f,0x831280d71428,0x92c1e719984,0x20121e623963,0x6022a0513521,0x160798a714181,0x1c0111ea42423,0x2002a56c198e4,0x1e0598ac0a4e2],[0x1c8f838c92a9ac40c4102cb301a03,0x8cb639a408cea43ca04c02901a05,0x296374047424c52040c6bcd6c1e01,0x184c59c23691c85012f2c029020c5,0x10f07b4aa325c86040312cb3020cc,0x2d4e1990911e042b1a103cd6c21c4,0x20493c16e50cc52040c6bcd6c5a01,0x907499435ba042b1a103cd6ca0c4]),
(0xc4c0846704040c7661883e0201c0de,[0x8372906034e9,0x64435c7028d0,0xe46a903038c5,0x643a80e2a4cd,0xa495c361c8f,0xd21e0532c68,0xa0525a46406f,0x646aa0c3a4a6,0x67235c650105,0xd8150361c8b],[0x3e074a0802b1cd5086b098d0810a5,0x41ee6b16a4a0a41844601d0941225,0x296e83d25390cd604031203c41660,0x148c0220979dcd5086b098d082225,0x1d242bd70538cd604031203c45260])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_37 : OK 16 L17.flatten (d16_1_37.map (fun x => x.1)) := bat_ok (by decide) d16_1_37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_38 : List (ℕ × List ℕ × List ℕ) := [
(0xc406846704058107f185013267fc00,[0x83135ca02025,0x8a1b9a248028,0x64539a249428,0x1263a1ee62810,0x109800c723983,0x8a1b9a100909,0x41511e0195cd,0x640b5ca82045,0x12e521e619c04,0xec341eb49408,0x1450b5eb23043,0x187341e04152b,0x7831262bd0b,0x222b5e01a964,0x8825a33a88c,0xc59db07a0a6,0x22280647b9ab,0x640204a4b5d0,0x102b4ec1a164],[0x41ee6b16a4a0e628c410110a012a0,0x3e0d7288c498e2184055a04b812a1,0x20b07256d519e720c410303e016a0,0x358b5050e481e3810a63886f41885,0x28a230dcf4a1648040d3b0b4c1a21,0x41ee6b16a4a0e628c410110a41a80,0x396a48d0f608ed804042989d41a81,0x10624accf628ad81d01038a501a84,0x29c87b0a432ced48c4104097c1aa0,0x50638c8c2a54f835c202cf8820c5,0x50638c8c2a54f835c202cf8c2145,0x41ee6b16a4a0e628c410110ac811c,0x402f7358b52507314831010b0908c]),
(0xc40686270204c063f80140b6141ee0,[0x221b5c75a900,0xe870d424b420,0x14073d0149046,0x102535c720c20,0x224340322cea,0x1434092e6bce1,0xe81b5c202830,0x14341c224b5d0,0xe303a09120a1,0x14371c482b429,0x14309c0e6a448],[0x296132087038b01892c6bcdd802a9,0x218a481cf5948d30e0111cb281a41,0x218a489cf5948d30e0101cb241ac0,0x2d450a0890358f188ee340d182261,0x41e908c85039aa41c4c32c1c822a1]),
(0xc40c860f0244c163780300e6141b41,[0x226a16350087,0x10a19c01725a2,0x6d4082402d47,0x8742a0d18022,0x890818643e0a,0x14240c0e6bce4,0x14311c8d0050e,0x1071a80e6a441,0x22534833ad00],[0x18e40b1a37a909138102acecc00ad,0x20ec01a0978c45585cd510f00022d,0x41ec019093b9a55a862090f0002a9]),
(0xc40c860f0244c163780300e6141781,[0x1033882d71140,0x874044d82860,0x1a3504443ad00,0x4a40c043bdae,0xe46aa0812423,0x10a11c83005ae,0x1802c1e659121,0x10d51c8114060,0x41190e87b54b,0x1471a00e6a441],[]),
(0xc40e86070204c161f80300b2941ee0,[0x41539a77a060,0x4a09c8d1810e,0x41539a778103,0x2251c88701a3,0x14311dee6a420,0x1ca10d077a420,0x411b9aa7a0e0,0xea439a200c29],[0x20093ae0c798a41882e6a8dd44a05]),
(0xc01666044c330085c610bc06122f06,[0x2221d204156e,0x4123ce0695c9,0x656980a831e9,0xe803a0c0ad42,0x1a07a5450c0c2,0xe34308b501d0,0x1c4408600bd67,0x3541ed424cc,0x47046b7a502,0x150031a640ca7,0x12d03e0608ca2,0x222012f415a7,0x1c801c4b5102c,0x10702c22611d0,0x1a502546141e1,0x4088eb4b90f],[0x8c87a9ab640e928c81038214128c,0x3e0e4a1ab61cc520c410281444924,0x9f0329ab620e928c81038220620c,0x3dd030d6a61105488e10341b4828c,0x2d8d32a027a0e928c81038220850c,0x2d8d7a902340e928c81038214908c]),
(0xc046606470303091d81230c5e9c300,[0x22498af5b9a0,0x41798a902dae,0x835998011dc1,0x22494cf5b9a0,0x20a031a8194e4,0xc57850972da2,0xc57892172da0,0xe08292d23d03],[0x1d8a43cab4b4c4804031386502c90,0x250d2194c59e0e784031141504990,0x316720da91160e7840a320d006211,0x244d20cec5960e7840a320d008511]),
(0xc046606470303091d81230c5f803c0,[0xc7089ed18124,0x1cb2198011461,0x60b92f2144b,0xeb1802262490,0x20a3b1a821403,0x100541ed624e5,0x12d03e0831ca2,0x46005637b88d,0x22301c468d69,0x1ed0254831ca2],[0x41ee6b1673212a094831002a4004f,0x25ca2a1e31120b698e10308bc1047,0x8275b0c900dee8348a2a0cfc1245,0x3e0e4a1ab61cc520c4102814c49c0,0x24065b0e208dee8348a2a0cfc9045]),
(0xc01666044c330085c6107c06122de0,[0x4170c8b0250f,0x162404041a4ee,0x1681ba0c11c01,0x227106b3a500,0x4e5840323d07,0x4148c8f5b9a0],[]),
(0xc046606470303091d81130c5e9c300,[0x22794c972da0,0x41498af5b9a0,0x16e2098009466,0x1ed019070a542,0x1256802282de8,0x103b1a821543,0x41325cb7946d,0xc57890972da1,0x22494cf5b9a0,0xc5489e15b9a0],[0x1502598e44a86f831c10344fc1027,0x10614940d1196f83147438a701065,0x10614940b119af83147438b081225,0x194d1306e5a4a72041043c2186221]),
(0xc01666044c330085c490bc06122de0,[0x224906f5b9a0,0x65341e9501ac,0x411bd0e4900d,0x1677118011501,0x647840e6a049,0xa3698105312f,0xa0541e6625a7,0x1a903e0610ca4,0x81008e86b96f,0x2005150c32ced,0x1af0254610ca4,0x20e3a02260d6a],[0x1502499cd59d8a1be010104fc1087,0x10611154e481866be083acb081285,0x212a62dcf818e510c810341444924,0x316720c4903425839ea320d046205,0x3dd04a16a6148730823034f948285,0x31a75948102462839e64288989085]),
(0xc00e6604c2330087e10c7306141fc0,[0x430a5c72010d,0x6223d016b920,0x62439215bce0,0x10311c895802e,0x433b92103d0b,0x23121a959c8e,0x4123d036b926,0x224bd036b885],[0x1ccf7146882d4d62441010b9c1407,0x120e7b58b525073144100cce06007]),
(0xc40c81c70807010f630a0262bf0409,[0x145239a348440,0x284be0c72ce0,0x143139a578480,0xa3135ca00486,0xc06c0445a0ac,0x2f381ca58d2c,0x66ac828206c,0xe524443a0af,0xa3235ca30440,0x1ae515e320449,0x20c02d2768506,0xe53c824a067],[0x392f640281186d0114b3947bc0b11,0xc4a591af6060e4a0e62803a01215,0x41e301cc42ad027352c504f601241,0x31107b56971c6a104a40189b41245,0x2dd07b58941c6a290410189b41251,0x2d4c69cd02a5ee104830203841311,0x296e83cad324ec20c4102035c1605,0x30c2534af0388141d235c07e41641,0x212b505ae63c70398a40086f81815,0x41ee6b16a4a0e6290620810a81a01,0x396a48d0f61db0104a40189d01a05,0x218a48dcf59db0290410189d01a11,0x212e3bdab60050298640a86c01a41,0x212e2bdab600d0190223a86b81b01,0x212a5b4af338f020c410300882035,0x41e9011050ac62734cc51cf8c4605,0x44f641c84986d52c043947bc4a05,0x18ac69d70525ee20c410203845205,0x358e2bd0b480d0088643a86b85a01,0x149063d070a8666b8405a4f886405,0x2029012057ac62331cd51cf8c8311,0x14ce83d4d5a4ec1048302035c9211,0x14025358f3388148d075c07e49241,0x41ee33160484ed214434290a89601,0x2025012097ac62331cd51cf88a111]),
(0xc046606470303091d21231c5fe00c0,[0x642ba0c02d46,0x4132da921c0e,0x6472d4c34001,0x224bd606b8e6,0x1502b1a821c03,0x1a77a54814001,0x372ca434182,0xca139af21423,0xc0139af19424,0xe1994513c81,0x41798e902dae,0x869caa4b1f0,0x22698e922de3,0x2032de971c44,0x871ba0c0a962,0x6402d4c13a01,0x836156051a0e,0x202598e11b524,0x140614e873e04,0x602156e830ca,0x1a04be08314e2,0x2b008864b867,0x2033d6269dc9],[0x3e0e4a1ab61cc520c410281504990,0x41af20c22299ca4a0ec02cb048245,0x41ee6b16a4a0e6290620810c88445,0x392a1142419a0f6b0083acb049045]),
(0xc430811f0807010de0ea0382fd9020,[0x222906a039a6,0x41539a500c89,0xaa10c8e6bc20,0x22539a4480a3,0x145239a278c20,0x68350b11181,0xe0620697ba0b,0x23508e96c1c5,0x14570c827b427,0xa2684041b8ca,0x222a8c4701a3,0x642a8417b9ab,0x6a4b98f114e1],[0x358b5050e4bc70398042886fc1815,0x218a48dcf59db0104042989dc1a05,0x20a21a57051dee235810183a05214])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_38 : OK 16 L17.flatten (d16_1_38.map (fun x => x.1)) := bat_ok (by decide) d16_1_38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_39 : List (ℕ × List ℕ × List ℕ) := [
(0xc406816708070107e38a023397c0c0,[0x1441b9a248025,0x64135ca31420,0x83728c22b429,0x64728412b409,0x7620a97ba0b,0x9715071c1e4,0x837280513521,0xa64c1433b48c,0x8302a0573522,0x1cf50127120a1,0x125500643c1cf,0x18e4bc6a404a7,0x143710e50b522,0x1401b8222bc89,0x1e3538e90a0a2,0x120815071b984,0xe92be0c7200a,0x1203be0c720aa,0x646aa0512401,0x232092e6a146,0x2230064439ab,0x85be070a582,0x1a0218b013061,0xa1b92509c82,0x32342281945,0x1ae0a8643944f,0x22700644194f,0xf3a14e6052b,0x6472a050b522],[0x41ee6b16a4a0e628c410110b41250,0x296e83cad324ec20c410203581610,0x29647146741a091040c6bcd941641,0x18a959daf2398850c410409401650,0x41ee6b16a4a0e628c410110bc1a10,0x204c1a8a9311f03b5c102d03c1a14,0x118e3bd65429b030c41024c701a50,0x14ce63d48590f0484031343581e10,0x41ee6b16a4a0e628c410110c0218c,0x19c58086923d87429a00ac4ec2245,0x1c8d4a14e599f060c410149ac5210,0x3e0d41d262158e584031290c05250,0x18af81dc95358820c4102c9405610,0x20693c16e518a41040c6bcd985a01,0x21847b4aa338e958c41040a645a10,0x154f7250c3c16d304031104a46203,0x28ce2bda44317048c4101c64480ac,0x148e7acea6c10960c41018e90811c,0x41ee6b16a4a0e628c410110d4818c]),
(0xc40c81c70807010ae30a0263da8009,[0x8049caa609d0,0x250cef6adc4,0x10082d270bd86,0x411b5ca300ab,0x2428d2e68146,0x812b5ca30070,0x1ca195e112404,0x242a8c3481ae,0x2026916c29c06],[]),
(0xc40c81c70807010ae30a0262bf0409,[0x1e4709281b00a,0x202330ad4008b,0x8b3350c1c040,0x1ca28d2013c24,0x411814e5bcad,0x503116c2a1a0,0xaa239a300449,0x80695901a4ca,0x65535c201881,0x143708202b5e4],[0x688198e4bc822b4e152c79800ae,0x31288180e1bc82384ad52c79800ba,0x218a485cf59db0214430189d81a0a,0x2f219c848c4552d8d3c0c08208e,0x392f2180808c456354b3c0c08209a]),
(0xc40c81c70807000ae30a1263da8009,[0x164118ec1c00d,0xac6900a82446,0x1cc49c8a78808,0x262d4f68ce6,0x1a61956124002],[0x2dd07b58941cca29062004a2c086a,0x212b501ae63c50398a408c6bc182a,0x18e82b80118a045b54c7a48101a0a]),
(0xc430811f0807010be0ea0382fd9020,[0x221b5ca010b0,0xaa1b9a179040,0x2270c8a4b4a0,0x412906a339a0,0x83539a578449,0xaa10c8e03c2d,0x22539a4480a3,0x1ca10c854bc20,0xa20b5c320146,0x6e4a80f114e1,0x1434b80f114e1,0x2251404199cd],[0x208c1882d03d6a324ee2c0d842099]),
(0xc406816708064107e18b0231ff8000,[0x64128ae0242d,0x22234a652c60,0x41291ee32803,0xa2052e6bc62,0x1a5098646404b,0x53410c22563,0xb698f00a182],[0x41e301cc42ad020b9a9628f6000b5,0x1d0d62d4e3412f2040311445c0433,0x256651ded8218e014831050a82095,0x41ee6b16a4a0e628c410110b84413,0x28cd62cee4412f20c4101445c803c,0x2d2e6b20a7a0e6284031110b8811c]),
(0xc046606470304091d81230c5e9c300,[0x640980d59c4e,0x640b9a03284b,0xc21ada10248e,0x4172de0324a4],[0x18a95310269e0e7840322c884120d,0x9a85312629e0e7840322c884900d]),
(0xc406816708024107e18b0331ff8000,[0x64139aa2a420,0x41228ae6bc60,0xad30a0458061,0xa4b9a478467],[]),
(0xc40681c70802110de30a42737b8020,[0x452040e30d4d,0x1ae51041480a7,0x1cd228413bca9,0x1a332ca28002c,0x163301880be02,0x222156670daa,0x8d500a149847,0x2200d4e315eb,0x222994d02c83,0x110c85599cf,0x6b3010c13e01,0x12071ca47c148,0x188801633bcc9,0x1212298773da5,0x180441e732d23,0x222a86e6bc04,0x222140e30d4d,0x1e058ce813981],[0x35d0798a2024ec52c680902ac1249,0x2dd079482034ca4258708c7d41641,0x35282806e340ef5914113061c1829,0x35282806e340ef591411306141831,0x25d07882502c6831d4d230b581e01]),
(0xc406816708064107a38b0231ff8000,[0x83134a60402a,0x415116d1980e,0x222154e03c66,0x140088647b5cb,0xb3351009d82,0x64080ae3244d,0x103350c21d63,0x1e0729070ad22,0x22028cd70d6f],[0x18a959daf2398880c4102894000b3,0x30c2534af03881820e91ac7e400b5,0x358b5050e4bc70010a63886c80835,0x251059985681ee5044321c6b82095,0x20b07256d53ce460c410183e04033]),
(0xc016660449330085c6107c06122de0,[0x830a50b7c04d,0x227906902dae,0x10b138603b024,0x641250b7802d,0x1a91be0609402,0x68146d53d2c,0x412250b68cef,0x200531a640ca7,0x224bd602386d,0xe803a0c12d41,0x10559dc462830,0x221a50b6900f,0x7220aa0c1cb,0x10b3898020dc1],[0x25ca120ec299e46ae0100c8bc104b,0x10611154e4b00681d6f434a701059,0x356e418e44898a1be010144fc108b,0x827030885b4c3839e5524cfc1249,0x4046952a59c62839e83308981289,0x292b6b1d079068384061150c86019,0x41ee6b16a4a0e6290620810cc6209]),
(0xc40681670806400fe18b0231ff8000,[0x83134a60402a,0x22291ee1a806,0x8328a0673401,0x41234a652c60,0x1288645b5cf,0x12072907231e3,0x22291661b40e,0x52060672c62,0x5091ee32443,0x1603351009d82,0x103350b21d83,0xf5398712121],[0x212e3bdab60050514c32046c000b5,0x31b058927401ee514c32046c02095,0x292e61e0b234c54040313d0704413,0x408e61d4b4b4c540c4103d070811c]),
(0xc430811f0806100be06a43837b8020,[0x225152e68c04,0x8328022799cb,0x144680a263827,0xc080da24142b,0x1003be0b70d89,0x90698eb10181,0x66856510c90,0x1203be0850d8e,0x462d4f314ed,0x41301a51a890,0x2200da671609,0x412b460540c4,0x2005b0683a4cd],[0xc040c0ed309c8531eb2a47d81249,0x212b501ae63c90398611146b41829,0x18e86b80118a04531eb2a47d81a09,0x41ee6b16a4a0e6290231010c41a48,0x31b07112a43c0b398611146b42249,0x28a230dcf4ac9069d81020b4c4438,0x25d0790a652c6269d81020b4c6418]),
(0xc430811f0807110be0ea03837d9020,[0x2251523201cd,0x1420b9a4180a9,0x412906a325cd,0xa20906e68146,0x41728c44b4a3,0x1c91a90f100e1,0x1c34a90f114e1,0x251106a035c6,0x450a8cd70083,0x693ba005090f,0x41539a4180a9,0x14e08c853bc49,0x1c34a80f094e2,0x222906e3014d,0x412a8c4701a3,0xef0214e5a46c,0x1833ba097850a,0x1074be0c72c03,0x222906e3214d,0x22228c500dae,0x221aa0073525,0x14570c827b427,0xe8781235c1cc],[0x20a219d70525ee2358101838c5214,0x94332d9043d2e394810349cc6214,0xd4f7250c3c16d314810084806218,0x92332d0e63d506948101cca88107]),
(0xc406816704070107e18a023397c0c0,[0x41339a402868,0x836a8c103845,0x41699440386b,0x64728c14b440,0x64335c102850,0x41728c30348f,0x1007adc161847,0x5825a43a86c,0x61860d72c82,0x1202c1ec220e3,0xb43e0711581,0x22301c44286b,0x102a56c1a0e4,0xf5a0a712581],[0x212b505ae63c70018e42887081825,0x31b070d2a43c2b018e42887082245]),
(0xc00e60c468306093d4107183ff8000,[0x622b8c103c8b,0x62204065b4ae,0x881ccd63d2a,0x261892f221a5,0x12d03e08118e3,0x6258485019c9,0x1ed02548198e2],[0x1d8a43cab499ae0806224065000b9]),
(0xc00e6304603180c3d01076030c61f8,[0x623ad01024ce,0x620a1ed30127,0x62304085b4ee],[0x1d8a43cab4b8206c083118650240b])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_39 : OK 16 L17.flatten (d16_1_39.map (fun x => x.1)) := bat_ok (by decide) d16_1_39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_40 : List (ℕ × List ℕ × List ℕ) := [
(0xc40681e708070107e38a0231f780c0,[0x8a1b9a248025,0x83135ca01426,0x64128cd71420,0x83728c12b449,0x832a8cd4882e,0x1a41994228030,0x1a33118512a01,0x832814e30930,0x6a710e50b522,0x642b5ca80526,0x832a8cd4860e,0x8a70c0513521,0xe8031c9815eb],[0x41ee6b16a4a0e620c410150b81250,0x256651ded8218e20c410150b81a10,0x292e61e0b234c5784031210701a50,0x41ee6b16a4a0e628c410110d8811c]),
(0xc40681e708070107e38a02339780c0,[0x1441b9a248025,0x64281a648a0e,0x1a41994228030,0x64335c12a850,0x83135ca31420,0x64128cd71420,0x98150723983,0x1a33118512a01,0x143710e50b522,0x8a70c050b522,0x830a8cd71449,0x8d30c0512a01,0x1033085425ab,0x14e48064788a7,0x87ad2714181,0x830b5ca81446],[0x41ee6b16a4a0e628c410110d01250,0x256651ded8218e28c410110d01a10,0x2d4e831a9790e6404031150c41a50,0x3e0651d2d5a18e204031150d4218c,0x2d2e6b20a7a0e6204031150d480ac,0x298481dcb7a4c540c41035020811c,0x41ee6b16a4a0e628c410110e4818c]),
(0x6611384208d04e4c040d0b00f59120,[0x4180ccc5a9e0,0x83524226816e,0x227986c02a05],[0x34eb23d884b8a68284100cb4c8407]),
(0xc40681e708070107a38b0231f780c0,[0x1a41994280025,0x836994280025,0x190415663b409,0x64688a00b8ca,0x64728a00b522,0x836994183845,0x92b98723d03,0x64281a648a0e,0x41228cd02c6e,0x83539a101449,0x93ba057910a,0x1a32194183045,0x1003b1c983cab,0x331041839a5,0x1a0198412ac90,0x19029ccd42c69,0x1902810732d2d,0xca1b44162c90,0x836a8a913a01,0x1258010723983,0xe04be0872d8a,0x107481907acae,0x830b5c931542,0xb04b08d41867,0xc5c1e86a4e6,0x10619255910d,0x74a14f2adcc,0x83684b0524c2,0x41028cd7116f,0x1070256c741e5],[0x41e9011050ac623b9a6628f8c00b5,0x354f838676250659481008af4211c,0xccc8290d4bca409c025b8fc880a5,0x12055190d59d8e784031250ac830c,0x2d2e6b20a7a0e61148100d0e08344,0x28d07b4492156361d01038c449244,0x292e29e08219ac7840312d0709640,0x256651ded8218e20c410150e89e00]),
(0xc430813f0807010da0ea43837b8020,[0x41539a500c89,0x4509066701aa,0x1a209603500c4,0x855096d0980e,0x412160d70cca,0x2268c85838c0,0x4169065038ca,0x1442b96f09c02,0x2230c85839a0,0x10a7912e584e5,0x10c041e71a566,0xe04a14f82dcc,0x45235c100d46,0x4168c854b8d0,0x1616920c29cca,0x180441e732d23,0xe05be0c52504,0x1a209944800a3],[0x1067598088384d0bcaa624c1000b5,0x31107b56971c2a214021989b01249,0x24c510c0e43d705358409c4241829,0x41ee6b02b52507314831010dc2107,0x41ee6b16a4a0e6290610090e08303,0x14ce83d4d5a4ec20c410203709203]),
(0xc10663845330c0c1c194330980331e,[0x162320e1024ae,0x147831a430065,0xcb1140773028,0xc5138eb03028,0xa60ac0774048,0xab7184161d00,0x2242cc549dc0],[0x9f0329ab60dc83a4a10102200057,0x316720da9119010160a73cd000075,0x316720c490190d0960a73cd040455,0x2d4c7b5c78250520c41018cec0543,0x41e921dcc6a1453040312c8cc1053]),
(0xc10663845330c0c1c19c030181b31e,[0x1c23214103cab,0xea831a428066,0x1602a207124c1,0xce1140a4302b,0x1c65942262900,0x4e404c57a960,0x80a4cb79c4d,0xb31c48624b0],[0x98d32a0e78d683a4a10102180217,0x194d1306e5c1e1024a83902180235,0x15cb3a9f0610c848c410348a01213,0x41ee6b16a48808398a120d0cc2215,0x2d4c4c10f0b5c520c47300cf42a30,0x260c5a9af7202730c45200cf46203,0x1d4b2b89033d8100c484b48a08231]),
(0xc04660e464303091d81130c5efc000,[0x8b195c28002c,0xc0139af1a824,0x412ada919804,0x10531a8214e3,0x4b184053248e,0x4122c053246e,0x4b30464495c0,0xa612da924023,0x832ac0c0ba02,0x8b28c0c0ba02,0x41594c34b480],[0x316720c49015e6405ae540d042065,0x316720da9115e64040e540d002461,0x9f0329ab6248371d010142202464]),
(0xd030980428101e11980c3a329c10f8,[0x1c550c8c03d2b,0x1c56106a02d2f,0x1492316e00cad],[]),
(0xc430813f0807000ba0ea43837d8020,[0x4509066701aa,0x2230c85839a0,0x22539a548c80,0x1a5119441ac20,0x2269944180b0,0x1a111944830a3,0x1a43158b12801,0xe04256c1be0e,0x222b5ca32483,0x1a6800226106b,0x14623441640ab],[]),
(0x8878d01f0304c0e0207cc00679801e,[0x12b190a6401e7,0x549864131e1,0x4a60410339a5,0x223398a4c0a0,0x8342d2f018ed],[]),
(0xc40601e708034107e18b0331f78000,[0x83135ca32420,0x41234a602c6a,0x22239aa03c65,0x1cd091e052443],[]),
(0xc40601e708024107e18b0331ff8000,[0x22239aa2bc60,0x1cd0a8643a44f,0xad098645c04c,0x6468a060940a,0x10c041e72a566,0x12703e0c7350a,0x19042d272b406,0x1e70256c7350a],[0x41ee6b16a4a0e628c410110e85403,0x2d2e6b20a7a0e6284031110e8910c]),
(0xc00e66044c330085c6107c06122de0,[0x10b138033b024,0x4170c8b7a500,0x4b404033a5c4,0x10b09c6e23050,0x1c809c6b53044,0x20a015073118d,0x46a4222adf0,0x4e4040323d67,0x8372de142446],[0x298b4a20f710a7081a2198f940459,0x41af20c222a0e67016a624b040519,0x31a71ad48325d0289e1010760108b,0x3dd04a16a610a7081a2198f942059,0x3dd030d6a62085389a10241b42458,0x8a120df06a0e67016a624b046019]),
(0xc40601e708064107a38b0231ff8000,[0x41239aa2bc60,0x83128ae0242d,0x835092e69401,0x1a5199300b082,0xa08dee2244d,0x120814e81b984,0x75be0c6a50a,0xf729070ad22,0x415340b219e3],[0x20f07a5cb5188c68c41014564124c,0x358b5050e4bc70010a63886dc1825,0x14ce83d4d5a4ec204031203e0920c]),
(0xd180816444100e11e005cac271c01e,[0x8359cc8035c5,0x64620a772da0,0x18b38dee20505],[]),
(0xd0269804281032161a0dcbc071801e,[0xaf221c733060,0x41731692814f,0x1cd1300551c29,0xc7220051b5f0],[]),
(0x880e580326209c200c0b8788e001f8,[0x6273d4102ce6,0x620a9893816e,0x430b96938146],[]),
(0xb0e10c198c1832861818370181b31e,[0x480b8cc801a9,0x41434a64818e,0xc561c48781aa,0x1a24312e28026,0x1a62a1e708182,0x48684a670189,0x10d288ec4b8c1,0xac321e7129a1,0x10d138ac01c29,0xa61316043c2d,0x185321e710da1,0x1882b407138c1,0xad321e710d81,0xcc6940f428e2,0x10d1312e30025,0x281312e30da5,0x22438cd80189,0x1020b12e301a5,0x1853354740de2],[0x31aa8246e7ad073148100847038c0]),
(0xc098e0042c0c0099d600fcc079b300,[0x830b9ab7b040,0xc50c1e96a840,0x4102cd073524],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_40 : OK 16 L17.flatten (d16_1_40.map (fun x => x.1)) := bat_ok (by decide) d16_1_40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_41 : List (ℕ × List ℕ × List ℕ) := [
(0xc818478480e3c101b870c301860cde,[0x107341cc524a0,0xa66396438068,0x126730e81c004,0x1867148b40067,0xe88292230025,0x18e30d07224ab,0x1d0331071a4a4,0x1074c1cc11401,0x22541ed3a408],[]),
(0xc818478480e3c101d87003c1860cde,[0x1078292228026,0x1cc2988b38068,0xe8341cc524a0,0x1074c1cc09402,0xc560d075a9c4,0xa66386440167,0x2083a986080a2],[0x192b531f07040311d052348d48234]),
(0xc160e004118c048748ca8708c41789,[0x1ec2b8ea40026,0x10e5982523d80,0x1f01a88938041,0x10b639a6010a1,0x1055982e03d8d,0x1cd2ade83102c,0x1062b9ab79180],[0x20ec5086b038c96860523cf644095,0x86f7180b229a928607430fdc4185,0x20307088f5156d181276183e86091,0x25c57a970334e160043220c0c6181,0x25c57ad468300169c43220c106211]),
(0xc160e004118c048748ca8708a41b89,[0x1ec2b8ea30028,0x1eb7192428101,0xa66202e6bd60,0xac5980d71d01,0x17a8c51b8e9,0x1f04882321d40,0xb4118d4c0ce,0xc3142e6a967,0x81024ce1bd70,0x10b700c54b584,0x1865940d71d01],[0x40558d903a8cd23c49720a404071,0x20307104a7b4032ad276183f86031]),
(0xc118e0041c0c09984a28c4ce01168d,[0x188239a300562,0x10458c4e03d8d,0x1c860c4403d61,0xc12c1ea3812d,0x2629d2f68150,0x183235c838560,0xc12c1ea69d20,0x18f1b5c838881,0x18f7102301d02],[0x2d460b1a8014901b927788de04095,0xaa81d245a1c668c2f6087e06015,0x2d45031a3424f0138817981986045,0x1c041a56651502831ee68469c6085]),
(0xc118e0041c0c0988ce08c4ce01168d,[0x10458c4e6bd80,0x2629d2f8014d,0x10e5886403d89,0x68239ab0058f,0x10e58c4403d81,0xc69206588e3,0xc69206588e8,0x627b5c43b101,0xc03c08c509a5],[0x2d460b588014901b927788de44095,0x1c0a28c264890c7920e6ac6b86045]),
(0xc160e00c118c008748ca8708c41789,[0x10b339ac004a4,0x185404cd01d6e,0xac335c838560,0x206296e824a7,0x18b0b5c8018b0,0x105339ac0056f,0xc1431a571d60,0x185704cb3b50a,0x1ae42de661481],[0x41ee6a0e628c4a2056c0250901095,0x41e93b9a41944660568028d301415,0x3e074b068238a16814612cd601485,0x3e003158323827689484acd301885]),
(0xc818478480e70101b870c301860cde,[0x2083a92230025,0xae6188b38068,0xc57308340167,0xe88292230025,0xc572d0722983,0xa66386440167,0x1074c1cc09802,0x10782985138c1,0x8e5b1e332405],[]),
(0xc8184784c023c1807803c031860cde,[0xcc2b96438068,0x107341cc488a0,0x20e3b0a608d02,0xa660d07225cb,0x1877204134005,0x83719e02a56c],[]),
(0xc160e02410cc0085c86a8708661fc0,[0x10b335cc00ca4,0x8a10de983820,0x1c822de649403,0x2021840a21d2d,0x1cd5a0cc200a3,0x418288903c67,0x1062b9ab79180],[0x40558d903a8cd23d024b8a40108d]),
(0xc160e00c118c008748ca8708a41b41,[0x1017118b4b4c0,0x166435cc204a0,0x166639a8010a1,0x253300e6a967,0x1ae598a823d81,0xc82b9ab0118f,0x2280c0a21d2d],[0x20ec5086b038c9684b0790f64102d,0x156a61d24821ed3384100c8e41429]),
(0xc106e0241c0c21984e08343d020ee6,[0x225a08e03d8d,0x4c5840d21d0e,0x18b139a820c20,0x226208e03d6d,0x18b708680b404,0xca2a4ef19010,0xc5801496bc67,0x1040b9637a582,0xb62203125ae,0x838258b539a6,0x606c10b2a586,0x1a401d6233030,0x8812de00a5cc,0xa030de98214d,0xb7312324102,0x1462c1e719009],[0x34294088c5400b3bcc32b896c0529,0x820591833a8d04b90d2bcacc0869,0xc075850e2bcc46c189128a400a49,0x28c419d020c00b6bd854b88308429,0x29d07a50d60805205633988388509,0x28c209d0b240056bd834b88348609,0x2035b5853a8c44b9e1120a608849,0x2dd0790663a44d621410149788e08]),
(0xc10ce00c1c0c21984e08646d009789,[0x435a08e6bd80,0x6e6208203d61,0x6c135cb00507,0x16c1b9a800444,0x10b0b9a348980,0x1045b8624bd81,0x10412dee62460,0x16c0b5c300910,0x687082c0356f,0x16c1882d2410e,0x625b00441dcd,0x18b1b9a114104],[0x1028008e563cce6c12352ca100c2a,0x2d507044f020a621d2d60c134250a,0x35c2618e502c644a8307a0bc4260c,0x1c09504ae4118d30c4f82cb282a0c,0x35c76044502c644a8d07a0bb82e08]),
(0xc10ce00c1c0c21984e08546d009b89,[0x1836882b3b900,0x1687044c4b460,0x10458d2e13c2c,0x1835880441dcd,0x1041380b1a58f,0x6e620820bd60,0x18b1b9a114104,0x183525620cb,0x1037082b7b580,0x60620e20bdae,0x16c1882d2410e],[0x1825008885bdc76c0695309e0260a,0x1029009065bdc56c0e3530a0c2a0a]),
(0xc160600c118c048748ca8708c41789,[0x168639a6090a0,0x1eb410a6481ae,0xc82b9ab79180,0x1cd5982523d88,0x1f010c096a887,0xc85b5c503d84,0x16296e3a4b0,0xa44182e79d6d,0x1f018804525a7],[0x41ec535cb00cc91050521cf645094,0x102b5190d1a40f3b0b070836c50b0]),
(0xc160600c118c048748ca8708a41b89,[0x1662b9a809180,0x1cd2a16679180,0x1065b5c523d80,0x18f3140e3a90d,0xcb639a8090a0,0x16296e3a4b0,0x1f01880d490ea,0x1e1028c549dc3,0x16e400cc204a9],[0x1cc0231504adc56bc620a08045070,0x102b5190d1bc093b0b07083ec50b0]),
(0xc160e02411cc0085c86ac708640fc0,[0xcd40cac21d60,0x202184096a887,0xcc5946d01d0e,0x18b680c51b910,0xc82b9ab79180],[0x25c57ad468300169d02190c10102d]),
(0xc160e004138c058309ca8708c09b41,[0x14413e0938460,0xc8604ae23d60,0x20f1a8820a4e0,0x1065942e6bd80,0x1c8584a64bd80,0x20f4a88301c22,0x1441a4f078041,0x6281d2a23c0d],[0x35c2618e02851058c8953cbc4402d,0x41e63b5c85256c00c2229102c4069,0x18250088b425837b8ed8289e04189]),
(0xc160e02412cc0181896a8708621ee0,[0x16c1b5c581900,0x105339ab78d80,0x836820262428,0x670354164045,0xe46802233e0c,0x12a180225be0e,0x1c04152b7a866,0x2051b54261c2b,0xe8690a613d81],[0x41e63b5c85256c00c8111502c1015,0x41e63b5ca4006c4ac8111502c1085,0x2dd07948638c091054d620b341095,0x30c351d01008b0491ed5b8bf01415,0x30c351d000a490115ed5b8bf01485,0x30d07a0e5208234814d5b8bf01815,0x30d07a0e42a4031054d5b8bf01885])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_41 : OK 16 L17.flatten (d16_1_41.map (fun x => x.1)) := bat_ok (by decide) d16_1_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_42 : List (ℕ × List ℕ × List ℕ) := [
(0xc118e00c1c0c09984e08c4ce01168d,[0x18859023135c0,0x68239ab78580,0x183235c800567,0x1c862c0122462,0x10458c4e6bd80,0x16c7102303502,0x1887102b13460,0x10e588644bd80,0x227258b5410f,0x16c439a124062,0x509d2a6be03,0x10b639a112464],[0x4801a50d61cc573c4a82c7c02095,0x4801a4ed620c573c4a82c7c42415,0x35c2618e0285044c16a78cbc42605,0x3588398a41a40282dee5041302845,0x1c09514287096d33c83830b282a05,0x102351c4e325856a1f002ca042e01]),
(0xc160e00c138c018309ca8708a01b41,[0x9038443625a0,0x2219150024ed,0x1271a88203e01,0x1ac39a0102c85,0xcc435cb004a4,0x7020447029a9,0xe0835420946c],[]),
(0xc118e00c1c0c09984e08c4ce00b28d,[0x1c8588644bd80,0x62731e401d0b,0x18b434401c081,0x687102b7b580,0x10b0b9a301189,0x272c06d3300a,0x624100c71d6f,0x18b70c4803481,0x10458c4e03d8d],[]),
(0xc160e02412cc0181896a8748e00ee0,[0xc5635cb00d07,0x16c1b5c5820c0,0xcc6a06503964,0xa67206b0358f],[0x18250088b425837b9476c09e01055,0x10235204e3258f3ac056c0a0c1065]),
(0xc00e4f048627810c4cf80070ec61f8,[0x430a9c7780cd,0xc77304348028,0x18641c4e48c30,0x1873386248028,0xe663a0918101,0x12882cec23805,0xc7640624a828,0x433840a73ccc,0x62704c70298f,0x625040f3b9a6,0x620a987680cf,0x45c1ed428a9,0x1095c1cc29804,0xc7620414a9d0,0xa4041ed42d49],[0x2d507a58839820291a31390786403,0x3dca4a16c188a4080e66c08e08261]),
(0xc118e00c1c0c09984e08c4cc2132c6,[0x8e6086803d61,0x16c720241b440,0x8858c4e6bd80,0x224c1cb3300a,0x10159122681cc,0x8860c4e6bd60,0x8b639a308102],[0x2d460b1a8014901b92713cde0042b,0x2d460b588014901b92713cde4082b,0x5063b5cf50163230454c0f8c220b,0x52b715a878207190ca608abc8c03]),
(0xc118e00c1c0c09984e0854ce01168d,[0x10b0b9a301189,0x1836848803967,0x16861023135c0,0x18b0b5c301110,0x10e60c440bd60,0x6c5848d01d0e,0x2462ced74068,0x10c5b9a110064,0x1885b9a320022,0x811b5cb3a185,0x6c22ced4040e,0x24635c818167,0x2d00e075b0a8],[0x25687014278da764024298ecc08aa,0x14820b92b78e073340c520f000c2a,0x14874b1a8839ea308600acd6810ac,0x861339845b54f424a03c0d40142c,0x861638c44140f5a5aa3c0d5414a8,0xc47495a85b14f219c1040d2818a8,0x10a070c464302a825af3acd5c1c28,0x29a54ad860202f1408371c72c260c,0x250b5082d6140e3408379c07c284c,0x1cc54a16d0302f140837287282a0c,0x86f700c4594303a928634fdc2a48,0x1c0b5242468986821ee194340508c]),
(0xc106e0041e0c109c0f0a343a8010f8,[0xe953e0519880,0x225a06e6bd80,0xe01b0b00b542,0x18f138e302828,0x1eb1b82252009,0xa4819496bc07],[0x35c76044502c682254683cbb84055]),
(0xc160e00412cc1085c86a8708621ee0,[0x20f0892a20067,0xae60cc853d60,0x224c1ea01c64,0x224be0a21c60,0xd3308b3c105,0x1056186e03d6d,0x22541e901067,0x1aa09c65131f0,0x12d08c9042c4f],[0x2dcd514810186c3890983c93c4095,0x212a59cce23ca20806d6400804185,0x212a598e4704027946d6400804215]),
(0xc118e00c184c09984e08c4ce0132c6,[0x16c410030b9a2,0x1844046d01d62,0x8c58c2d71d00,0x10458c4e03d8d,0x16c409a10408e,0xca824e203c25,0x22382b4258f,0xca4c1e129c40,0x8860c4e6bd60],[0xaa81d045a5c668c2f1307e400ab,0xaa81d245a1c668c2f1307e0042b,0x3e0d010a11a5623a14c71857c0583,0x2dd05212601ca468c227b07e0060b,0x2dd05250601ca468c227b07e40a0b,0xd606a4a2792013a14e61857c8c03]),
(0xc160e02412cc0085c86a8708621ee0,[0xa87186c0356f,0x18b68cc8838a0,0xac698683b960,0x10b1b9a501989,0x6072d4c4c0a8,0xc8580ae6bd84,0x18570cc853560,0xd3308b3c105,0x41811496bc07,0x1aa08ce5131f0,0x640b5307ac48],[0x82c3348b7960e3a803424e041015,0x82c311af59d4e2c003424e041085,0x311078c47310292814d5b8b3c1095,0x2dd07a505208233814d618bf81415,0x41cc5bc026a424298675202901485,0x41cc581ed114c4484675202901815,0x2dd07a12429c031054d618bf81885]),
(0xc106e0841b0c00960d8a353b80401e,[0x1820950b035c7,0x2c689683b805,0x41439ab79580],[0x102351c4e3258b015a87c0a081055]),
(0xc106e0841f0c00960d8a353b80001e,[0x226150d01967,0xe06946411a01,0xca20c0783ca9,0x1672b041501b0],[]),
(0xc160e00c138c008748ca8708a01b41,[0x18469a074002b,0x12d810020a06b,0xe9541e201061,0xf000443511ac,0x203204474a9a0],[0x2dcd514810186c389307a093c1069]),
(0xc160e02413cc0085c86a8748e00ec0,[0x41191476be00,0xeb60da6010b0,0x14d38c4160205,0x41541e919007,0x16719a0d29180],[]),
(0xc106e1041608118c4b08347a901cf8,[0x18b139a819820,0x225a06e6bd80,0xa44a9b079cc0,0x22731e059d03,0xaa8106733c09,0x415a06e6bc0c,0xc98116d520a0,0x416206e3bd6d,0x168731260b402,0x145800893bcc3,0x1ae5a0613092c,0x1825840d19d0e,0xc92410d2ac0a,0x415b00369dc8],[0x29b07316f090093886541872c1431,0x15c67ad50100241a4ed6209d81511,0x1cd072d0f09009508656347281831,0x1ccb0b142481c81c0856bc8041849,0x25cc7ad50380c810da52048441851,0x24d07216f090075086563471c9411,0x25b07316f3900a188254187449501]),
(0xc106e104130841864b88353b904c1e,[0x1441c1e5480e6,0x1ae5a0224bd86,0x834a9b079cc0,0x1cd5b12610101,0x643c1ea6a4a0,0x41731e559c08,0x1cd42c4130189,0x20609c83bd65,0x1c8580224bd86,0x1cd5a04c30029,0x22620e073dab,0x22038e55b1e8],[0x155071ccf5a0441840c4b4638108d,0x38e64890a1b0a46840b7c0874140d,0x298f82ce508d00225a23384ec9405,0x396f8188d2a4e2604081a830c9501,0x3dca4b206110e32ad010343fc9844]),
(0xc11ae0041c0c0998ce28c4ce013285,[0x1af09d0430065,0x68239ab78181,0x8e40c4c78161,0x1e1515c030d27,0x88639a310560,0x10458c4e6bd80,0x1c85886403d89,0x83635c838560,0x1046886b0b98f],[0x52b715a878207190ca130abc4095,0x1cca58c4e4bc2c681042c0ed440a9,0xd606a4a2792013a14e33057c6015,0xcca71527821e11100d5b057c6205,0x446534a3811e74016e4b0abc6209]),
(0xc126e0041b0c409e0d8a343988001e,[0xa813d6e32420,0x224158b301cf,0xca79069040a7,0x1020acc0734ac,0x480b9ac2816f,0x41439ab2818f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_42 : OK 16 L17.flatten (d16_1_42.map (fun x => x.1)) := bat_ok (by decide) d16_1_42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_43 : List (ℕ × List ℕ × List ℕ) := [
(0xc118e0141c0c01984e0854cc40b28d,[0x1ae5b02810064,0x18b7102813460,0x103239ab78580,0x1030b5cc01165,0x241a18d7016f,0x1020b9ab4918f],[0x2d493b1a419450419c103cd241425,0x41e93b9a62b08b40c41028d4c14a1,0x202303046238ab825af3a8d4c1825,0x2967495c81306f205a0340d5818a1]),
(0x8237070181d98e71a3098e008c5020,[0x221a8a9381eb,0x832bc416812c,0x892bdcc081a2,0x2258d00794ea,0x4132c803bd0a,0xa9239e168c4c],[]),
(0xc160e04410cc1181c86a87086412e6,[0x1c858cc503d89,0x18b690a8838c0,0xc87148b7b580,0x18b714861b500,0x168614861b5c0,0x1887148603563,0x1c85986503d84,0xa0620e65bda3,0x1602312868dd0,0x1885948d700c3,0x2c32ced740a4,0xa85986e6bd80],[0x14874b1a8839e31040652cd4810b1,0x861331c4835e549c0852cd401431,0x14810358878a0e3a46652cd3420a9,0xc46034a87b20e3a42452cd282429,0x29a54ad86121e48386101c7342630,0x8693b8c47960d0b14b020d542829,0x2c4c6986f390aa8392102043050b0,0x10af71910625ab3894100c3dc60a8]),
(0xc118e0141c4c01984e0854cc40328d,[0x18d5848301d10,0x1ed29d0331020,0xeb6340120e02],[0x5063b5cf5016323049814f8c1055,0x35cf818a240c0c5a8893844d81845,0x29821920671de54ac080b4fc89841]),
(0xc0b0803ce030802dcb023577701020,[0xa111067339a0,0xae11cc41bc20,0x22239a730c05,0xa2239a100ce6,0xe5690610384a,0x22239a730ca0,0x2239404199ae,0x1c032ca260c2f,0x8339422535cf,0xe5710627b420],[0x48f8156e6984a380684b07c020c5,0x1023519cb2b5f04a007130a102815,0x35c7600a82256a341e110cbb82845,0x1c49521cb698832be01030b242854]),
(0xc08680e4e0308027c861c4f5f040c0,[0x83708a733401,0x8333a0b09402,0x4121cce03c6d,0xe608864535cf,0x18982d462bc08,0x10595091b584,0x640b9a73144b,0xe61394f1b024,0x9441ec6ad45,0x8338402719a5,0x9641e62a968,0x1004a8ad79e0c,0x1288018b53cad,0x83014475b9b0,0x18942d4f29810,0x223b94f19804],[0x28c4188205b60f61d054b87d08125,0x28c20ac802b60f61d034b87ec8825]),
(0xc10c6104160c818c4a28645b1019a9,[0x18f1a0e1701a2,0x62635c803d67,0x2b4300d3406e,0x485b9a303d89,0x4140c0f69dcc,0x20f29d2a0808d],[0x1caf8190d5a5ca20c410303085085,0x15c03ad491182480dac43c9d85091]),
(0xc130610410cc8083c86945887260f8,[0xa85b5c41bd80,0x20f1040a1a4ed,0xa8239ab00d8f,0x10b639a530c80,0x20f1040d49c6a,0x228286903cc7],[0x1cc0231504adc82b5e31048045085]),
(0xc0b0803ce030802dcb007577701020,[0xae11cc41bc20,0xa111067039a6,0x4168c85838e0,0x6438545719a2,0xa7235c100c4a,0xe629041539af,0x412906d340ee,0x4129cc4181cd,0x8509cce6bc40],[0x1c4f83588718832a54102cb24012b,0x1023519cb2b5f04a007130a042831]),
(0xc0b0803ce030802bcb023577701020,[0x221b9a7010ab,0x4509067039a6,0x1c22840322ce6,0xe51b5c151040,0x221b5c7010b0,0x8309cc5129cd,0x833894d740a1,0xe01950a73da2],[0x148d52ce87980c1882e4c0f000139,0x10a371902541af624e102cd6c110b,0x14874a16a799c31040d640d341119,0x14874a16a798607082d640d481149,0x29a54980178883441cb61c7282849]),
(0xc0b0803ce030802bcb0075b7701020,[0xae11cc41bc20,0xa209067335c0,0x221ba0b29807,0xa7235c150c40,0x2229cc4681c3,0xc7290417b9aa,0x221b5c5010f0,0x2010c875b5d0,0x8511cce6bc20,0x222906d340ee],[0x1023519cb2b5f042407130a082829]),
(0xc08680e4c4308027c862c4f7f80000,[0x83138a602c27,0x22218ee2bc60,0x7135ea1a024,0x653113013561,0x1895c1e82a806,0x66215c18304b,0x1895c1e5028c8],[0x11ab8314e29d0f48c410189400133,0x29d05948d61d0978c410189400833]),
(0xc08680e4e430800fc862c4f5f80000,[0x64138a602c27,0x41214ed32860,0xe60b94f1b044,0x64289666b801,0xe5135ea22023],[0x14c879dca23170484031349400133]),
(0xc128e10410cc0181c8e985487060f8,[0x864312b6c1c0,0x1cd2b16801883,0x168239ac498a0,0x1845960d71c08,0x70118ed0302a,0xa4431e069dcb],[0x29d07a50d6080b19cc520483810a5,0x18b07a8ec6a1c920c4102c4dc18a4]),
(0xc10661841308c1864988353b900c1e,[0x16c120ae0182d,0x41639a803d65,0x14480c092bcc7,0x1ae12de04242c,0x1825840541dcd,0x1a50404c19d64,0x225b9a82bd80,0x1441820679527],[]),
(0x811f380610c2f2460e0bc7c8000cc0,[0x6443d6230025,0x4179d046006d,0x18d38a0a0a40f,0x416a9e758d89,0x167081aa1c044],[]),
(0xc0b0811ce030002bcb0075b7701020,[0x22718e50348b,0xe510c8e03c2d,0xa43094d71c01],[]),
(0xc128610410cc8181c8e985487060f8,[0x1cd2218578d60,0x1ae614881bd60,0x642a0ec781ae,0x1ec29068039a7,0x164431206c1c5,0x1842aced74008,0x413be001a5aa],[0xf0730af691265a1431047445085,0x1caf8190d5a5ca20c4103030c5094]),
(0xc126e104130c418e49883439980c1e,[0x1c82ade230029,0x1020b9ac78165,0x4142dee680ac,0x149219e503870,0x168718414b585,0x1020ade5601cd,0x10b715824b426,0x10b130ae0182d],[]),
(0xc0b0811ce130002bcb0235b7701020,[0x4509cc41b5c0,0x4509cc4681c3,0x22339a559c80,0x450b5c401cc3,0x8329c22501af,0xa471cc20342f],[0x2dc25180523469385887c0c1810c5,0x2d49398a48204170c0c6bcd681115]),
(0xc2c0846480f040766c08c83201c0de,[0x871a5062b5c0,0x83721265b4e0,0x836a126038f0,0x642ba0b3a009,0x1a0320640c0e2,0x8e38c0532d28,0x63b5ea18924,0x20141ec6ad48],[0x14874a16a105c3035867c0d681125,0x10a93994b0398d788700a0d5c20a5,0x10a93994b1b98d78410120d6c20e1,0x213073d4b290cd6040311c3c460e0]),
(0x821f05819018ce59a188cb0807b300,[0x417212430065,0x1cf190416012d,0x166514100a0e2,0x2243966228a3,0x831250e7b420,0x80b8a624043],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_43 : OK 16 L17.flatten (d16_1_43.map (fun x => x.1)) := bat_ok (by decide) d16_1_43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_44 : List (ℕ × List ℕ × List ℕ) := [
(0xc04e8c04963080a3c8f8038b1001f8,[0xe653c4328024,0x430b94f480c8,0xcd500622a024,0x6238409539af,0x1e8718625802c],[]),
(0xc2068584a3110079e0670cc000331e,[0x413212d028a7,0xa6134e84c020,0xa611da874020],[]),
(0x2078619c30f00180600cccc618001e,[0x45305aa5a40c,0xb130a683828],[]),
(0x80d9f00060c18c29b191c60a00401e,[0xe80182223d43,0xc979d0122843,0x188680838192a],[0x41ee6b16a4a0e6094831010ec0aa0]),
(0x80d9301e6018320e0c05063a60401e,[0xea7180123043,0xa5b90411870,0x22040ed730ab,0x14d03041440c9],[]),
(0x80373c0618180e0383014638ec5020,[0xce5a82281008,0x188235464c005,0x9440ad58d8e],[0x1de0315ae80589428821acefc02a9,0x384c040a169d4822d2f198da40a29,0x110f31d255320e5b4610089400aa8]),
(0x8361c0198318c2383014003866331e,[0x477041032da5,0xc53b9e90a002,0x2232dc7540a0,0x225396661cb0,0x1c23840d2b206,0x14d6410410061,0x227020c2a9a6],[0x10a93bd6e429ac30c410404b40a13]),
(0xb0310c19981e0282006076088c50f8,[0x224418671c09,0xc55100c5b50f,0x4169dc03406c],[0x1862628a923dab3a1c10407f408a3,0x304e041e32848b520cd3a4da408a9,0x384c22d482841078ccd3a4da40aa1]),
(0x8d81c0604cd8c298007030c79e001e,[0x414be06400a7,0x490bda8280e6,0x227a588334e5,0x223a58d2c10f,0x1803b54e09102,0x1a00a20c3b849,0x12013ca63ac28,0x1220be06400a7,0x223b5e964100,0x624c0ed2b026,0x608118e329a5,0x12a13cc53ac28,0x410258d31e05,0xa22d8e29c66,0x1602a92f220c3],[0x41ca3a4cf6040520c4b6a08a84231,0x1d8e834cf5148100c495a08b442c1,0x3dd0619093948a58c41034c808813,0x41ee6b16a48c41020e62911089105,0x1c864354f804031158972cb949805]),
(0xb0073180731b02e00190c036180cde,[0x834c1e8300e5,0x891c1a6380a8,0x832a58d3bcd0,0x20b500a6425c7,0xc5831247346a,0xc3354e188a4,0xa6825c023563,0x833258d83c05,0x891c1e8280e6,0x811bcad3b128,0x58194e1b164,0xc51b6090388c,0x83824e82bc06,0x14e580a613201],[0x254d63a0878403114cb21c2385105,0x41cf52d86694831212101cc808234,0x3dd04a96660c4101d0523462c82c4,0x41ee6b16a49cc520c410210f08530]),
(0xb0c13c0007c6308e0d85c03261cc00,[0x412bd6d23003,0x832c0e90a002,0x14e42ccc4b410,0x83041e149448,0x41780a36408d,0x10601d4e22583,0x228154b23403,0x64794c712401,0x201158d22df0,0x3214c713d30,0xf194c713481,0x15898d2bd50,0x14b60022741a8,0x6021509140ef,0x11154b241af,0x3225e7814c8,0x22800a353c8b,0x1c84a8e65b010,0x83780a13c046,0x1ac5002273d66,0xc83a58e22803,0xe428e65b52c],[0x3e0d7188c2ad0748c41028b301550,0x1d462260c4156f70c410341682cc0,0x1d465bd0583089704031341683320,0x29096988f2b20770c4102c8183540,0x3da92b822322005a98321c8b84825,0x41cf088aa680cb4a18321c6308285,0x292d2b9875988878c41040a20a510]),
(0x98070784c3300d98660c0c0061b31e,[0x2062b5c8480ea,0x12a6c1e430065,0xc5835c8500e9,0x836c1ea38128,0xe8835c6200a3,0x1a30112a3c1e8,0x11001cc51b5c4,0x1a902883341e5,0x206014e8535c9,0x14968cc52060f,0x147824a6205a3,0x1078148372da6,0x836a5077ae0a],[0x5ee0148b525073358314064cf000]),
(0xe0181e1b30330181e060c0c6183fc0,[0x413a20a18124,0x4a0a608680ee,0x271213022d43,0x83080e87304d,0x20708834a1aa,0x413a4838390a,0x1ae4802229146,0xee1352a19424,0x64400225b8ec,0x1cd0812a21843],[0x3e073148b535831250103864c43c0,0x3dc73148b535831250104064cc003]),
(0xc146e004160c109c0f0a343a8010f8,[0x1272a8cf80083,0x225a06e6bd80,0x2260d0e3bd60,0x1020b9ac3016f,0x415b9a819980],[0x2dd0790663a4456b1010289784047]),
(0xc146e004130840960d8a353b80401e,[0x416150e03d67,0xee13d8502826,0x415b9a801985,0x643c1ea6a4a0],[]),
(0xc168e04412cc008388eac708600ec0,[0x1a6410ac19d60,0x1a66148800d67,0x1021d216a84c,0x183320ed710a0],[0x3e0a614875a0696b84101853c106c]),
(0xc168e04412cc1183c86a8708620ee0,[0x10e2ade3024cc,0x1062ade3601cd,0xc5439ac78163,0x18d590a681d00,0x1e34a90e11401,0xc85948d1818e,0xcc5948d01d0e,0x41524f079003,0x1a43c0cc0ac02,0xc87148b1b58f,0x1864148d71d6f,0x1c32bd68524c0,0x2038a047a5aa,0x10b338802a583,0x20124f01a88f,0x1ac310ab3c100,0xc5431e069dcb,0x224a89019c0f,0xa8339ac78163,0x413c1ea2240d,0x1664306e680a4,0x41024f01a88f,0x6e43d65028c9,0x4138204525af],[0x3e02299845b54e024e30a0f8c00ad,0x19834882d29c087c1445b8c181035,0x19834882d2a0077c1445b8c1c1095,0x3e02499845b54e014e30a0f8810a5,0x2d493b1a4194467040883cd2c1415,0x360250de601ca80b1245b8c1c1425,0x360250de6020a70b1245b8c181485,0x29821920671de0585a54a0fc840a9,0x11263880f5396d640a30a0f8c50a1]),
(0xc02e8c049a3040c3c1f8068a03de00,[0x1af5104330027,0xa47a84360027,0x6228409535cf,0x221b8804a1e5,0x8553c2263867],[]),
(0xc166e004130c409e0d8a343988001e,[0x10570926081eb,0x41438af580cc,0x480b9ac78166,0x1eb714484802a],[]),
(0x830ee004b80460fc5c118000039df8,[0x1c84bc6220025,0x14943c6230027,0x620b5cc50168,0x16f7244328024],[]),
(0xc40e88c70803010de30a0232fd9020,[0x142095ee68064,0x4d2840332d44,0x412a80e1bc8d,0x4151404699c3,0x1ae1280322425,0x1cd50c8538921,0x160798ec0c102,0xaa239a148c40,0x2d28a061ac8a],[0x14820c16351900724ec6bcd8c1815,0x20093c16e518a41882c6bcd8c1a05]),
(0xc4988c1f0001c1c66863030e00331e,[0x12a139a801027,0x414ba003990a,0x10a4b5c408062,0x4171cc553009,0x4131e002a58e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_44 : OK 16 L17.flatten (d16_1_44.map (fun x => x.1)) := bat_ok (by decide) d16_1_44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_45 : List (ℕ × List ℕ × List ℕ) := [
(0xc40e88c70803110de28a02337d9020,[0x41515e3201cd,0x440b5ca580a6,0x4409566501ae,0x1ca10c850242f,0x222194e5bcad,0x22228cb2bdae,0x22539a41acaf,0x416906a338ab,0x22335e02a964,0x22539a4180af,0x14e08c857a447,0xb798e814181,0x22515e3699c4,0x1846956650609,0x861ccb1be09,0x145139a41a420,0x41311e02b96d,0x1666802263c90,0x2005b08d424c7],[0x1dcc5a204194c97a9a10089904423]),
(0xc40e88c70803110be30a02337d9020,[0x142095e3681c4,0x85135ca32420,0x412a8c41bdae,0x1420b9a4780a3,0x22515ee2006d,0x14e08c857a447,0x41515ee69864,0x14e10c857a420,0x22335e022965,0xa40b5ca32450,0xb33e0811d81,0x41515e36adc4,0x226956020cca,0x222a8cd72c83,0x1c353d270a002,0x1a8240264acac,0xaa7106103449,0x452054e30c0d,0x141139a500c8f,0x1a4315900a402,0x1805a1b03a4cf],[0x18ef2ba01008645b50a624c0c1a09,0xc8d40a0b038c70bcaa624c0c2095,0x41ee6b16a0a5073148310110c4423]),
(0x829f058190d9ce59a188cb08003300,[0x47784835012b,0x223a88f2812b,0x644b047681ee,0x891bdcd10181,0x223a889581e5],[]),
(0x9303810112896525702205471010a6,[0x141391022a5e0,0x147788a404028,0x1f03906512d40,0x14b3c1e511060],[]),
(0x930181091608692cf0220547511025,[0x14d0b8f040069,0x1e13a880424a3,0xe580c8a03c2b,0x140385e82a464,0x85588ef82806],[]),
(0x930181111609612d70421547309025,[0xc382dcd2b020,0x20f28c8b004ea,0x20f22d4508ce0,0xc30adcd04185,0x20032c4509c8d,0x41819446a4ae,0xa72296f10c10],[0x41ee6b16a1250731483004d0c8415,0x20c694c75046b125cf220aa09405,0x41ee6b16a4a0e6290620810f4a015]),
(0x930181111609612d7042155710102d,[0xc30c18d2b960,0x670be0542960,0x2d1b97061808,0xa75be0302824,0x30bdc82a98b,0x20f29c6152164],[0x1cc32204953d906b801594f789405,0x192343d802a9cb69c50091008a015,0x28e3130102342f299c84acf18a045]),
(0x9303810116086d2c70220547511424,[0x2a7952418047,0x1f05140322ce2,0x642be070a960,0xe22140f8056a],[]),
(0x9305810116096924f0420547101465,[0x1f01a965010e1,0x252296778e00,0x14b38c8f004b0,0x253ad43241e0],[]),
(0x9303810112c9612c70022547501464,[0x1e4104a74a960,0x20f594e402843],[]),
(0x930181111608652d70420547309025,[0x2780c855bd40,0x14620450038a9,0x8329c300296f,0x20f29c2a59060,0x832ad4f81c20],[0x3103140c12a40a6adcf390b3c8215,0x41ee6b16a4a0e6290620810f8a205]),
(0x930581011249692c70421547101065,[0x20f38c850ad40,0x1236200f7282d,0x2559cc41820f,0x43501e8730e5,0x6243dc051587,0x141780674c104,0x2a381e822470,0x52404a338eb],[0x3e0c4b94b69cc3400a4088f6c40c5,0x148c48cc0709015c1e7534d484445,0x41ee6b16a4a0e6290620050fc4c05]),
(0x930180191309312670003603883cc0,[0x20b10da039424,0x224818e1b504,0x1f0390cb1940a,0x6403e0b51ca9,0x14b390d079403],[]),
(0x930581091609692cf0620547101026,[0x8538a0179940,0x502840a338e4,0x8731426bd23],[0x20c694c75046b125c8790aa002c3,0x1cc32204953d906b8050acf78030b,0x41ee6b16a4a0e6290620810fc2213]),
(0x930180191309310e70003603883cc0,[0x19012dcd39820,0x9089ac1a1c4,0xa7241eb51860],[]),
(0x9301812110c90d05f08205016461e0,[0x41819435a4e0,0xee1a20a3140c,0x125439ea6900c,0x60499ae0a182,0x22399435a600],[]),
(0x9301810913093125f0220525904b44,[0x15009dc219404,0x62811475bc20,0xa11220e03547],[0x300f10ce6429cb234292c0eaca203]),
(0x930381111608652d70420547109025,[0x123439e16014d,0x14b38c8f804a0,0x607ad0c2b427,0x224a8c071488,0x1aa7087041cc9,0x4338150438ad,0x858014733c4b,0x10118e56ac8e],[0x41ee6b16a4a0e6290620811002215,0x296e331f069d0920c41014d544215]),
(0x930381111649612d70421547101025,[0x16509067341e0,0xa77906b54020,0x281944724ad,0xe558c8f82820,0x4b2c0261b487,0x1800b5e34a166,0x85800ea33c4b],[0x5257186a691003be0c12cb1c1415,0x5257186a690e043e0c12cb141445]),
(0x930381111649612d70421547101026,[0x8511cc152c10,0x403412e2a9a4,0xa77ad4324001,0x302ac461b487,0x132d2c2bda4,0x4f22827020a9,0x30595a620807,0x162566411af,0x272606511a8,0xa7541e322c02,0xe58296323c02,0x2a23c474a0a0],[0x1431256181d86695ee220aa8003b,0x29c848c0c141af2902b31c838005b,0x29664b0286888e1c1e0394e8000cb,0x2c10d472360f299cb424ed0014b,0x41ee6b16a4a0e62906208110401c3,0x12281c265b4a453dc81b0fbc1033,0x41ee6b16a4a0e6290620050f810c3]),
(0x930181811309312670030537900c1e,[0xa26857061c0e,0x4162dcd040af,0x2283965531a0],[]),
(0x930181091309292670021535b04b04,[0x625c1e4028e1,0x1a2095cc8200b,0xa48080b53c27],[]),
(0x9301812110c82d21f00241857441e0,[0xe612d2303430,0x2280d473240b,0x16930c2261c0d,0x12019d880bda2,0x6a0260241c2e],[]),
(0x9207820123087146606405ca103cc0,[0x10f0284331029,0x83128e04402f,0x4123ce053068,0x226b90962807],[]),
(0x9301810913093125f0620505904b44,[0x130091ca18046,0x1413910282403,0x14d1382880125,0x2a80864024ee],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_45 : OK 16 L17.flatten (d16_1_45.map (fun x => x.1)) := bat_ok (by decide) d16_1_45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_46 : List (ℕ × List ℕ × List ℕ) := [
(0x920782012608514c60640588906c26,[0x41791282b540,0x226a48863c0e,0x4152488035ee],[]),
(0x9601828123023c47e26a04ca11f000,[0x22241e829860,0x2223e080186a],[]),
(0x9301812112c90d23f08285057042e0,[0x41819432240b,0x4123e074a960,0xa97200a6bc6c,0x62418d0b962,0x80499e162c4d],[]),
(0x9301810912893124f0022535904306,[0x30114cd03967,0x2f1148702968,0x5105e75a90d],[]),
(0x9621820023d232460a6a34fa107000,[0x22216070346f,0x2221de583060,0xe0285cd14184,0x1e7189450b088],[0x41e732cac6a48850403138a644813]),
(0x9301810912893124f0222525904306,[0x85141e70a960,0x105009cd3858f,0x16114007690a6],[0x80e3b48a2846c83d2b418d9c8053,0x21af1802c490ea5b8b0118d9c9013]),
(0x93038101128931267002352590c344,[0x1e60918248163,0x4c0ad0f3140d,0x30598031388d,0x18d0990e1012b],[0x1dc42b40a1416f62501198b484c03]),
(0x93018111130931257042051590470d,[0x2082844e3b540,0x650be0762960,0x417410a01cad,0x14d2b8080a450,0x1ae620c008925],[0xcc7509cb010282b1af8250f4a211]),
(0x9303810112c9312670023525904344,[0x2b78864018ec,0x4b6802629190],[0x41ee6b16a4a0e6290620811104c03]),
(0x93018111130931257042151590430d,[0x1a12b97061808,0xa16216f69c0e,0xe0510b07ac43,0x10094ce589a7,0x1cd4304009925],[0x392c6acc77aa0028c41220aac9411,0x2c502a9ed7008133067424e74a051,0x190d2a9f00b04020d2e59c834b011]),
(0x9309810111c92d25f10245047042e0,[0x4123e0702d49,0x1e359d850a002,0x4450410798e9,0x127790624182a,0x470be041814b],[0x212b6b1c37aa02390a10189784107]),
(0x9301814110c90d25f1020500e252e0,[0x41399440260b,0xa91b9ea6a00c,0xc9201ae0b102,0x20f58ce12a840,0x208238e03154d],[]),
(0x9301814110c90d25f1024504f242e0,[0x209119441b820,0x4181c6b23cca,0x2003116169c4e,0x169199e26040d,0x332c226be0c,0xc01a5cd09182],[]),
(0x930181191309312570421515b04304,[0x2d814ce5b040,0x201118ad02dc4,0xc5805cd5b047,0x62811c63a42a],[0x30ab31d2a13e0e690604046188053]),
(0x9301806110c90d23f10205447452c0,[0x221a96723e00,0x16a141e701423,0x1a0741862ac83,0xa090e34a202],[0x96c398aa441ee6a461010638a20c]),
(0x92078221260a614a60e40588706c20,[0x4170d8d524e0,0xa4bc6241426,0x1200b14f6984e,0x1cd624e230c20],[]),
(0x930381111309352570620505904344,[0x141224ef02062,0x4c720c12812d,0xe953c4102083],[0x392c6acc77aa0028c41410aac030b]),
(0x9309814110c91d21f08285857041e0,[0x411a8c03c12f,0x90598ad13801,0x4178d60498ea,0x147780222c068,0x697a98813801,0x753e0242c25,0x223c06059944,0x18a78ca80b8e9,0x221bcc03ad2a,0x1c06346921905,0xe00c1ea59444,0x8724ac53da3,0xef500222ac68,0x1a0614cb4408e,0x65c1840b9a2,0x1243418d0adc2,0x70a8901944f,0x10214476a96e,0x14078ca84b8e2,0x10050caf730e9,0x600a8c93b84f,0x4e08e0731149,0xa66b96441e0c,0x8b0418d118a7,0x203096449e03,0xd73204494c8,0x18073469220c5],[0x21cb514e22360f1a4c1030824002f,0x29ac5a0e6241ee1a4410146ec004f,0x31653208a81dee1b5210089940127,0x31653204a81dee2352100c9740523,0x82642c60815247b0ee6a8f24082d,0xc0b41841815247b0ee6a8f24202d,0x14e3218487a60e6ad410304c44503,0x21a11180c2386f824aa59c80c4d01,0x360f42dcc2146611d210281585380,0x314b0c1cf40d2703446290d785501,0x9483158b81dee2352100c9748123,0x90620ca77a60e6ad410304c48303,0x10e260ca66bd684c1410385a484d0,0x39f00ad8a40d2703446290d789301,0x1861050d2386f824aa59c80ca301]),
(0x931181011181352371021514d04381,[0x8f50d0710409,0x16478443618e0,0x2a390a8039e3,0x18a424a023dae],[]),
(0x930381111249312570421505904306,[0x182685c901905,0x1254382d50980,0x1c16a0cc10125,0x200114cd52dc7],[]),
(0x9301806110c90d27f10205447052c0,[0x2219170518e0,0x20311c0b2142a,0x223ac900186f],[]),
(0x9309814111c90d25f10245047042e0,[0x12b199e26840c,0x413ac901980f,0x1256200f6a86e,0x71296f81424,0x1aa21dc809530,0x2038a047994b,0xe913c8a1a020,0x94308e799a3],[0x41ee6b16a4a0e6290610091140127,0x300f10ce6429cb2160d0a4eac0925,0x300f188e6429cb2160d0a4eb01125,0x11664b0e8796026a8610390344107,0x118a038cf2a03049dab10d1104185,0x2d4c6ba0f4a0e6284041891104905]),
(0x9309814111c90d25f10245047043c0,[0x4119cc47c00b,0x43412e0a9a2,0x12b30c0163c4d,0x6a0bc8012127,0xe07a9612c048,0x2259cd079003],[0x9ee6b02a00ce6441642a5104018d]),
(0x930181091609612cd0604567101832,[0xb009cc412d40,0x2087046251da0,0x1470888503e08],[0x2426215436b8eb43c10130a88a203]),
(0x930381011609652c50604567101832,[0x14708885441e0,0x61120a7701ec,0x20f3940220d4b,0x475150f80c20],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_46 : OK 16 L17.flatten (d16_1_46.map (fun x => x.1)) := bat_ok (by decide) d16_1_46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_47 : List (ℕ × List ℕ × List ℕ) := [
(0x930381011649612c50405567101831,[0xef095032080b,0x302ac03234e6,0x1e60a4a462960],[0x2426215436b8eb43c10608a884c05]),
(0x930181091609612970405557101838,[0x162195a13820f,0x2080880e1a9a7,0x4008ca743e0e,0x600ad0c2bda7],[]),
(0x930181091608692c70005547719024,[0xc17344c02d30,0x4582d400bcc4,0x4d6040b740c9],[]),
(0x9301810916096129f0604547101832,[0x2a2c002238e6,0x208138e168143],[0x125218436ad0e3c1ea6047fca203]),
(0x930381011609652970604547101832,[0x2a11d2f29100,0xe57906b54001],[]),
(0x930381011649612970405547101831,[0x1e138c8b430a0,0xb18605618ed,0xe57906b0402a,0xa43ad4079a01],[0xc820ad00698aa3be0e4b0b8c40c5,0x125218436ad0e3c1ea0b07fc4c05]),
(0x930181211609612a70803537100c38,[0x1cd08d8882440,0x20f394412016a,0x6c6b82230109],[]),
(0xc4188e044c300161b993003618331e,[0x107135ca81020,0x415be06700aa,0xe86a92410061,0x41835653a8c8,0x1ae3a84123d03],[]),
(0x9303810116096125704045471098a3,[0x121620ce7a9a0,0x1e6291813a56a,0x1404910209de6,0xc00a9ae2c124,0x14c081282b9e6,0x1ae6246830801],[0x3e05334887046c5880a3a4d9c4291,0x2d4c6ba0f124c33a080094f0c4309,0x19a41a4205be0e130ea4146044381]),
(0x9303810116096525706045471018a2,[0x10153dc93b040,0x4a21d21021f0,0x2f4a08a61c40,0xf384682b04a],[]),
(0x9303810112496125704045471018e2,[0x4a4a08101dee,0x1e121d2a0204b,0x4a3910f02430,0xa17ad44618e0],[]),
(0x9303810116496125704055471018a1,[0xab78c8764020,0x1e159d83220a0,0xe57906b0402a,0x6a008a743e0e,0x30580a769066,0x8559cd07a801,0x255bcc019187],[0x3ccd0a0a282560231c33a906840c5]),
(0x930381011649612570405547101ca0,[0x1e128c8760960,0x2a7910938805,0x123089886b9e0,0x1f03944a1900b],[]),
(0x960182212c02cc59a0eac708040318,[0x5008ca671d00,0xc1120f078ca0,0x22341e538103],[]),
(0xc4060b84433101582674c80860331e,[0xa611da90402e,0x41325c7030ad,0x1a74c026180a4],[]),
(0xc58088c441b0816c32305200d099a9,[0x1ca218e85bca0,0x1ca41cc47aca0,0x1e47298b408c7,0x1c8298ea03c81,0x5434c44c141,0x204c105619a3,0xf0690622ac09],[]),
(0x930181111609612c70006557511429,[0x6b095b078807,0x20f094eb51060,0xa75be0122860],[0x299022dee388c12a503034f7c9405]),
(0xc58088c440f0814a3b103240720cf8,[0x148195ee69cc0,0xc72390a03cac,0x882a92d700e6,0xce50c857810b,0x10a70c857b4c0,0x2076a404130a1,0x16078d8174046],[]),
(0xc4868984433101582670c80878331e,[0x41539a6380af,0x1e762c4e22803,0x4e0a987281e6,0xc5135ca02029,0x2271cc56254f,0x18079c6412561,0x4a0b9a6380af,0x413b9205198f,0x413292071da5,0x18a0b8ef32c45,0x1cd128c57a027,0x4e0a98f280e6,0x41700ec2a5e6,0xb43e037308a,0x4172987325e5,0x83580ec825e8,0xc49e030ac82,0x83041eb4b10d,0x3240ec42d2d,0x640310b4be07,0x12a098ee2a04d],[0x1d042a92f839a658c410305d00913,0x29a84b1d078d6101cc5208aec0943,0x1982491af80d4101567438c281245,0x116f819c83a8ac48c410350dc2690,0x1943495af8098101167438c4c5205]),
(0xc58088c440f0812a3b103240f00cf8,[0x1c8218ea63ca0,0x1ca298e803c83,0xa82292d700e6,0x882a92d700e6,0x1835be023002e,0x1206c104130a1,0x41041eb68d89,0x14e41cc578c80],[]),
(0xc580886440f0810e39903302780c1e,[0x64720aa034c7,0x833150a835c0,0xe6721447806c,0xa76814313881,0x1855be023002e],[]),
(0xc580881c46308103b87182429260f8,[0x2230d0a835c0,0x1420b9a718106,0x227206a034c7,0xf04b584100a1,0x2811cce6b149,0x103509e6681c1],[0x4804b8aa19c4c3416f4349ec20c9]),
(0x930181111609612d70405547309025,[0x2d3397048c0c,0x2093388a0804d,0x665c18d03825,0x8a289e0324f0,0x20f3956350404,0x102986153964,0xa4829613bcc2],[0x182c10d257a90b3ba04035060a031]),
(0xc580881c46309161b87142031260f8,[0x22439aa300e3,0x480a92d300ee,0x2241cca481cd,0x10e118ea1bc20,0x1020b9a71a926,0x1c65216f08c02,0x10111cca4b9a0,0x28388a970daa,0x4142927301ae,0x4809cce6a869,0x16c780662c1c4,0x41439a730143,0x1c61a16f0a982,0x4809cca481cd],[0x41ee6b16a4a0e62906100912c8027]),
(0xc580886440f0c16639910200780cde,[0x10438c09715aa,0x8341cca681c9,0x10e218ea2bc60,0x6441cca039a9,0x64428a6681c7,0xc07156c1c1e4,0x644a2053980d,0x833a009715aa,0x1493b48314101,0x67158b441e4,0x6851027325ae,0xce415437ac80,0x1c8311ea19c05,0x8372005524c7],[0x3449431c6591f028ce10287b01624,0x41e939065130c00b5c852cde82245,0x205073caa591ac48cc101c42c2644,0x54b6b1f072507314831004a462c0]),
(0x930181111609612970404547309033,[0x209338816a802,0x26040a46a96e,0x1200a98f3208e],[0xd220ad00698ac3be0e510b80a221])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_47 : OK 16 L17.flatten (d16_1_47.map (fun x => x.1)) := bat_ok (by decide) d16_1_47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_48 : List (ℕ × List ℕ × List ℕ) := [
(0x9301811116096124d0404567101471,[0x20f3942b2006a,0x2080b8ea68803,0x14b241e701426,0x14338202438af,0x1681bdac0a407],[]),
(0x930381111649612c70007547511420,[0xab09067141e0,0xab38c81809e0,0xc40d2d789c1],[0x44d2916e330684c1e051c95c0417]),
(0x960182202cd2c258016ac738040306,[0xc20c1e839480,0x20f3204158085,0x2203cea31588],[]),
(0x9305810116096924f0404547101465,[0x41524e4701e8,0x143380282b9f0,0x1cf4a00160d42,0x1e6215225b140,0x225208f01d2e,0x14b810e12bc06],[0x198919dcb7a0a02360a088a104249,0x3e0c4b94b69c6502081118e7042c1,0x299022dee11d282980d08cfcc4309,0x11c058ca96342f50a0831d0fc4381]),
(0xc580886440e0c16633913200780c1e,[0x83439a728146,0xe54808313901,0x64439aa280e6,0x1c8198ea2bc80,0x881a927701a6,0xad4c10408c02],[]),
(0xc580881c46209161b0f142031260f8,[0x1c8118ea03c23,0x22439aa300e3,0x1020a92d700e6,0x4142866381cd,0x2811c60525cd,0xc7538417b10b,0x4172003524c7,0x201220973467,0x41322005346e,0x5241ec48d6d,0x106a5640b0a2],[0x3429430033160f3b94412c9582249,0x31b073c0659d482906112469c2641]),
(0x930381111609652c50604567101032,[0x2015088571cc0,0x14c0a44e0190f,0xe62a96410201,0xa77906054161],[0x198929dcb1a0201348f5408300233]),
(0x9305810916096924f0404547101065,[0x14c48806795c8,0x22524e071106,0xc00c12a591cd,0xc75142412e00,0xf29d8322162,0x1e6015245a84c,0x414a80821dc6],[0x41ee6b16a4a0e6290620811180329,0xc454b8803316a820277b4de48229]),
(0x930381111608652d70404547109025,[0x85518f00ac40,0x1aa7080881d26,0x14d7087041cc9,0xcf0918052565,0x153dc820d25,0x1a16010e5a466,0x14b214070c1e6,0xe5241eb50c02],[0x180a0a5c57ad0c3b6041889180239,0x200459422335f038d89728b200329,0x340a314e37a089732020acf642231]),
(0x930181111609612a70022567309033,[0x413418d02dc5,0x20f2a96700c81,0x1599e46a4ac,0x1903348b1002e,0x2232dcd28d90],[0x12c694c85046413e0e59c7e89421]),
(0x930181111609610af0022567309031,[0x645c1e50a8e0,0x20f2a96701061,0x20b115a618407,0x16a2be0338024],[0x290903e0e2304b385a33142908415,0x299022dee11d2829823034fbc9405]),
(0x930181111609610af0222567109031,[0x20870c0a11c2d,0x13412e229a5,0x401b4eb73208,0x20202dcd29867],[0x148d605f071d0932963100d6c8215,0x396a2bd901a049684e6010dfc9015,0x10a3805cf5a0c74b140134eaca205,0x1a312921441cf614e4598ec0b005]),
(0x930181091608692a70821597511025,[0x22241862b960,0x8b284463b200,0x1f029c4b1808a,0x8b288260320f,0x20b298e103482,0x20c598020b88d,0xa1bdc938905],[0x25a7308815be0e6154040c6808055,0x19f0705aa48d88214403ac95c9441,0x41ee6b16a4a0e62906208111ca015,0x242d02187829cf594c32086b4a029,0x86d028c97add009507610604a031]),
(0x930181091608692a60a20587719024,[0x442856653200,0x50299410388b,0x14d70c1049c28,0x400a48c73cca,0x1900980d22dc2],[0x5a382560118a8629cf390b20a203]),
(0x930181091608692af082058671102c,[0x4782d4403ca1,0x242c1663804a,0x62005ea71530],[0x25cb504e62b408140837b07d88213,0x348b43cc7188057260c0a8eb0a203]),
(0x930181091608690af0820587719024,[0x16a208e50c1e0,0x62502017b8a9,0x272c16053483,0x1f03940a58864],[0x11a563d0a0880971a071ac898a203]),
(0x930181091609292af08204a73010a5,[0x16a2c1e708880,0xa1bc25490e8,0xa28c870c1e9],[]),
(0x930381111649612a70023567101032,[0x23589e76a0a0,0x445958638030,0x20599e4624ad,0xe580c8a5bc02,0xa758c8f82822],[0x41ee6b16a3246222027014f900433,0x2dc941d861c0af6808a088ab00453,0x41ee6b16a4a0e62906208112004c3,0x10a3805cf5a0c74b140688eac0c43,0x314b0c1cf1a0c7490ad008eac1443]),
(0x9303810116086d2a60c20587519022,[0x18a0890903dc4,0x2353dc92a040],[0x39f03ad8a3152418820434f5c4303]),
(0x930381011648692a70820587511425,[0x1e40ad45608e0,0x14f08c85400e9,0xa43ad4f80820,0x80a9a37b8e9,0x16a214071402f],[0x2c480b984825e7500a61b49b84309]),
(0x930381011648692a70821587511025,[0x2079d8b1b488,0x2263ccb49480,0xa482d4733c02,0xc01320b4b48e,0xb20607334ac,0x20f2140a38c4b,0x472be040ad43,0x85808ea33c0b],[0x5a382540118a862dcf21cb1c40c9,0x41ee6b16a4a0e6290620811284115,0x5a382560118a8629cf21cb2044c1,0x348b43cc7188057260c504eb04889,0x11a563d0a0880971a0758c89848c1,0x348b43cc710c057260c504eac4909,0x563818af1254e6350021cab04c09]),
(0x930381011649292a708214a71010a5,[0x1af4840542c6c,0x41230ef32160,0xf094871a969,0x4402d4763e06],[0x254a14e2404f6b0c359cb804055,0x41ee6b16a4a0e6290620811244119]),
(0x9303810116486d2a60c20587511022,[0x1e122967020a2,0xaf09c4a58c80,0xe02a96f82083],[0x1c453280c7a0816b9691c0f704303])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_48 : OK 16 L17.flatten (d16_1_48.map (fun x => x.1)) := bat_ok (by decide) d16_1_48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_49 : List (ℕ × List ℕ × List ℕ) := [
(0xc580883c46308161b87142029260f8,[0x4d0a548180f0,0x4809cce68149,0x41439a950ce6,0x22539a040ce6,0x22698e81b950,0x1301b58509002,0x414292d740e6,0x4141cce68d49,0x285088d324ee,0x4172860434c7,0x2d1254781503,0x22181a972206,0x20968c850b002,0x416a07051927,0x416a548198f0,0x65ba037898a,0x226a20051927,0x10b51cce6bc24,0x2030948835c3,0x804950763db0,0x851cce6bc44,0x14c7216f390c1,0x60641c628969,0xf7298b390c8,0xe80292d7048f],[]),
(0x930181111609612a70822527309033,[0x1819446a4ae,0x1903044e581a4,0x102ac62234e6,0x4169870615cb,0x20c3348112d2e,0x2022d2c2b5e6,0x18d0396648448,0x3520a7489ee,0xe07950358944],[0x194381c0b404a223dae4b0810a029,0x2cce1b124835e2520a009cba0a031,0x1d0c4980b2bc6e804446a8eaca209,0x396053d22410e56b20130cf9ca211,0x20c10d47690c92856f720f18a221]),
(0x930181111609612a60a22527309031,[0x2070cd0495aa,0x1f02906a584e0,0x600a9ae7a205,0xc30b4b04880e,0x1ae6244808c06],[0x320f329cb410e56844900cea09015,0x3da62852481d8a10d60438f18a205,0x29a31012159dcf31604430ec8b005]),
(0x930181091489612a70822596501033,[0x850ad4703e06,0x4132c1069cac,0x1f029c0b50883,0xa39070438a1,0xef0150a1106b],[0x2c0a625cf80ca8209a609c600a209]),
(0x930181111449612a70823537101038,[0x20511ccb01023,0x4d0b20603968,0xe028c225220f,0xe582c6153c44],[0x96a485a82988e381e3640db09007]),
(0x930181090489610b70821517111038,[0x6b088e56be00,0x2a81c43720a0,0xc00adcc291b0,0x4e40d400c12d],[]),
(0x930181111609612a60c20497511461,[0xa1541e71ac80,0x6a780284b8e5,0x14b0be0741480,0x1f02a96718480],[0x3e032380151c46621256ac68c8245,0x2f31d8b2204d70d454c0ba4a205]),
(0x930181091489612af0a22586501038,[0x614b54e14100,0xe58284323c20,0x442ac063b20f],[0x169829ee62083288cd3846009007]),
(0x930181111609612a60c21517511029,[0x1f029c0152c64,0x2a38c107b8a8,0x2080d676a0ae,0x1804b48642c4e],[0x41e7095446004e1a56d418dc89015,0x470b9446c0657a56c418dbc9045,0x41e13b08a2804d1a50e598dc8a015,0x413b48a7406c7a505598dbca045,0x10a20ba004a8cd59dec40cee0b005]),
(0xc58080e440f0810e39903302780c1e,[0x833150a035d0,0x14821cce6bc60,0x14e218e803c65,0x833b5ca01509,0x6821cce6b149,0x1141ec6a565,0xc7438837a80c],[0x18074c1020b5c47b06552cdb01245]),
(0x930381011489652a70822527101033,[0x1e60b0ab48880,0xf3906a5a4a1,0x40a8ce2c127,0x20501ccb1904a,0x1e102967490a8],[0x96a485a82988e381ec80cdb04309,0x1227960e09d0a610cd1ac6184c09]),
(0xc58008e440e0c16633913200780c1e,[0x1c8218ea2bc60,0xe8235ca4bc60,0x64428ae380cd,0x6441cca681c9,0x1041a8a6681c7,0x8372005524c7],[]),
(0x930181111609610b70820517511429,[0x613a810438af,0x209709403106d,0x642a9e0824e2],[0x24ef32c62411a57002a640da8a205]),
(0x930181111609610b70820497511461,[0x20f3a96401423,0x20008c8a708ed,0x153dc823067],[0x396113c07229a940cd06149b48245,0xc8878190518a2734e15a4f0ca205]),
(0x9303810114c9612a70822527101438,[0x61120a7029ed,0x822ac0f830e6,0x4a08c077c105,0x34282f494ee,0x1e1289433a00b],[]),
(0x9303810114c9612a70823527101038,[0xe208d65041e8,0x1e60b0ab01049,0x120439ea6106d],[]),
(0x930181091609612af0a22527101031,[0xa780c8a03c22,0x302806a338e4,0x1f029c035a844],[]),
(0x930181111609610b70821517511029,[0x14138c10438af,0x16c10359dc6,0x5829643bc43,0x8502d47341e2],[0x4096356a33a031208f394e5c8055,0xcc170188815ed111474acdc49015,0x41ee6b16a4a0e6290620811309045,0x40353ca7209666b20e424e84a045]),
(0x930380111608652a708205871088a6,[0x12e105ac51900,0x6153dc901905,0xc84b0600b5ee,0x67ad2c23425,0x1aa4086e04127],[]),
(0x930181111609612b60a20527309031,[0x14d1b81048448,0x20f29c232014b,0x2050c8573e09],[0x408395cb48da41194c7c07d08215,0x3da62852481d8a10d60438f14a205]),
(0x930381111608652a70822527109033,[0x20501ccb1888a,0x12e020cc53423,0x36a2074a84e,0x2403ccc2a56a,0x50034ab198ee,0x1800a5667b488,0x14078c87440a9,0xa7041e412963,0x662dcd0c044,0x109039e16a983,0x1ae0092c81903,0x1401a0af704e9,0x1e00910a59d2c,0x4306054a96c,0x1603088569e0c,0x1e0204ea620ab,0xd10cce42607,0x4068cd0395c8,0x3429ae7c127,0xe4354364122,0xa7041ea59062,0x8502d4f31c30,0x1210314f72086,0xa0a4af70c88,0x1402152f80c27,0xe6892c19910,0x160619e469422,0x1603105061ca1,0x200395a22186a,0x8f004e562969,0x9638816a8c8,0x1a0141035b8e6,0x26b8e364106,0x10134a772c66,0x1cd0092c820c3,0xe0815a222c6a,0x20011dc35a9a5,0x1cd0092833070,0x1ee4244d08d8a],[0xcb8114c089c32a4e87b4d240c83,0x2cc04288c2b8430bcf04b4d241c48,0xdaf5020c4982459ca8138e882033,0x32002a92b405af208e61b8db42231,0x470b9446c0657a568330dbc44c2,0x41ee6b16a4a0e62906100913048c2,0x208e0806c3356a13cf0494d804c42,0x2d4d0a1e270cac202074991304c82,0x34853216053c413c12c1b8e9c4cc0,0x39f00ad8a29d064806d20913054c0,0x1c40429c478e05699614b0dbc58c0,0x354b3bd022146c726010191305c40,0x388880c0c12daa324e1794d805c80,0x20c3254b2342f40ce5138db48328,0x3da34400c584c4488aa3b8e889128,0x8ab835203854479903638dc8a230,0x2ca21a5a07a8243b110338dc8a320])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_49 : OK 16 L17.flatten (d16_1_49.map (fun x => x.1)) := bat_ok (by decide) d16_1_49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_50 : List (ℕ × List ℕ × List ℕ) := [
(0x930381110649612a70822527109033,[0x1ae0092c81903,0xe5041ea1106b,0x8103ccb4b0aa,0x18d0190e0892b,0x6a01d2883dc5,0x66044b495a4,0x160215863882f,0x238d70434ae,0x200395c22186a,0xf3950a58464,0x94382d51983,0x1004bdc361d41,0x603b9e882542,0xb14186291a7,0x10070d8913da7,0x1c800d8d3a44a,0x1210314f3208d,0xc485cd7a0c4,0x204bccc52c88,0x1a03092e8218b,0xa021ccb78a0a,0xe0815c358944,0x14038c8f724b0,0xa29c2f1a090,0x4306054a96c,0x805958183cc7,0xb001ccb50883,0x18d019091382b,0x1ac0190e5a441,0xcd032020adc9,0x1ae0092883066,0x1c040d8d52447],[0x10a382c060a1e74b1426b8e840cc2,0x14ef50c20111886ad26838e842328,0x41ee6b16a4a0e6290620811342848,0x413b48a7406c7a50b314dbc44c2,0x40353ca7209666b2084b8e8448c2,0x1d0c4bc413156480da0538e844c42,0x320978d6e509a0384c4414dbc4c82,0x184c6ad04381e150d25838e844cc0,0x114d384028392b78ccc414dbc8328,0xcb80c85405824bda7538e84a128,0x82f4b0e82986082d446b8e84a228,0x208b6b0c201c6553e014b8e84a308,0x2dc37a590128243b500314dbca320]),
(0x930181111609612b70c20497101471,[0xa153e071ac80,0x1c3129a800530,0x1034a9ae0044f,0x20f384aa0106b,0x10e4b5430044c],[0x563818af1254e63507010a74a205]),
(0x930381111649612b70821586501033,[0xef2150a08c0b,0x20511ccb51003,0x62829ae2a407,0x1417912c29907,0x18042481719ed,0xb098e4640ad,0x1a90382c19902,0x1307354360906,0x2a79d2320905,0x1471950f81002,0x180334814a16e,0x122d0c2b5e7,0xc00ad2d20985,0x853dc923067,0x625412e2b407,0x1c9035433090c,0x1c06a602628c8,0x823942b519f0,0x12d0382c120c3,0xe6a602428c3,0x1591ac3a0cf,0x1e4080a74296c,0x37090a69d30,0xc6a56173cc8,0xe05150f80464,0x21b8b069949,0x163cc441569,0xb299e483022,0x643be050a968,0x1403bc43424a4,0x800ad0f2b0e6,0x802bcc153167,0xa05904732a01,0x23412e2a9ab,0x80bda938d84],[0x1ccb1bc8d415c202430530eb00133,0x9a4524cb180ef0b2082b8d280332,0x348b43cc71880572601530eb010c5,0x3c8909cc27340542c6a830f6c1443,0x8c971c8f0950d02d43830f6c4115,0x1822591ee3c0a04a9ac1a0fd04314,0x2cc41a5a253c203b1102b8d2890c4,0x39e239026581302a98d1a0fd09442,0x9e68146d2254e601613a0b80a228,0x3466215e2839895002b3a0b80a288,0x3da4180a281d8a32568704e9caa08]),
(0x930381111449612b70821586501038,[0x6b286027b4e0,0x10248c0a09dcd,0x201595a038cc2,0xa78296413c03],[0x3e05638886846912960398ec80057,0x12181c451b8cb7b148234ea00117,0x144119d2082dee3310a234ea01047]),
(0x930181111609612b60c21517501029,[0xe580c8a0bc40,0x20f29c035a824,0x60838ea6a041,0x85382027994b],[0x2dc8488cc3c1af2906a0047d48055,0x2507684a482dee3284060ce949015,0x2d4d0a1e270cac202063a51309045,0x148140ded82d8a324ee008db4a015,0x320978d6e509a0384c5220dbca045]),
(0xc5a0886440f0816639903200704f1e,[0x881a92d700e6,0x10e51cc42806f,0xe8539a42a46f,0x412b1a95c0ef,0xa77810a135c1,0x1ca3a16f218a3,0x8539a479c66,0x1eb0314e114c1,0x646a20051927,0x834292d700e6,0x412a56c6c1e7],[0x41ee6b16a4a0e61040520d12c1251,0x358a59a0f7250720c410143e412d0]),
(0x860782222c12c384086b0748840e1e,[0x1ca6a46412c01,0x226a9804bcee,0xa863e060ac02,0x7134ac70c2a,0xd01948b62007,0x150735640a467,0x224814d41dcf,0x160790a648d0a,0x82bc413258b,0x1ae3814182443,0x642d8580de4,0xa724415bda4,0x1ca4b56410061,0xad71c2283143,0x2201d2a635c5,0x7831cd30865,0x14e481a221c2b,0x1020d067316d,0x16d72a0309c89,0x87b1660c0a2,0x1c06aa0311c89,0x244adae7c148,0x22535e03b12e,0xe5356410d27,0x871adae82546,0x413814d625c5,0x1c01b5643a60a,0x1487242223dab,0xc5602037ace8,0xd1398754029,0x692414e59da6,0x22481ae79d48,0xa139e93ac2d,0x1e05a14930885],[0x1d6313a0a79126435810146380654,0x86d2a4c7511ec441610388740664,0x3dc521870435623b1210285a0122c,0x3dc7320b0511824b56100c8781264,0x31a8388cb729f028d2101042c2053,0x2df02a587119c41814d0a07a42581,0xca43b8cb429a90bd80808db04611,0x148d63e077286640961024d6c4614,0x41eb73587310654a041028684482c,0x41ed388cc221c552c61024d989188,0x3967094487b40620e0a624a889881,0x186481c454b94d6216103cb249888,0xc89634487160f005463ac61ca051]),
(0x930381111608650b70820587519022,[0x302880a5b886,0x16a2141009c4f,0x14b14f71106,0x855c0223a8c0],[0xcc743d6e0880a6960c2247d4021b,0x41ee6b16a4a0e629062005130030b,0x8b03b9281858079964534e940313,0x25070806b819ee130ad228f54220b]),
(0x930381111649610b70821587511023,[0x164299e183002,0x8b39581819e0,0xef091005a985,0x201595a220cc7,0x61348b73209,0x169204467b4ac,0x2a7b0a4418e9,0x2051106a31c0b,0xd4b82c120c3,0x81a4ef6b14e,0xa0829641bc47,0xe503e0a0906b,0x2c581e73208d,0x2b6008f314ed,0xc3134ab70609,0x3829ae3a045,0x1ed09d2828d8b,0xe57906a5c001,0xb098e46c0ac,0x1804b5e132d0e,0x665090e83525,0xc0134ab4860e,0x582d4733c82,0xe4b54334102,0x472906a5c1e1,0x50300a47296d,0xe4b54364106,0x1e1030a741169,0x60520493b5cf,0xa83906a589e1,0xac584ef6a086,0xe6a602428cc,0x96b82c19902,0xac22d4733e01],[0x24ef32c62411a57002a830da8012b,0xc8878190518a2734e14acf0c0133,0x412b208057b1c80a8e61b4f00032a,0x2979db02ac434388c5185a80332,0x11a563d0a0880971a0359c89810c5,0x8a953ced1900682dc1430ef81431,0x41ee6b16a4a0e6290620811382a08,0x320f499a85156239023038d742a48,0x1c48635634ba012814f3111382b08,0x358a2b9283984078e015906f4421a,0x10a3805cf42d804984a69ceac430a,0x14103a18610c2a6adc47a4bf04416,0x8e92b54e0a0cf032035909b84b08,0xc056356a32501241e71381c48454,0x2c0c2bc6232507811a15381cc8c48,0x30ee48c25029e612d0d2411109444,0x190d7404b604607a4a43a87d89c40,0x202a338432a4875c1e06b0de4a248,0x35067058980de552c4401ca24a828,0x15a17acce1b0e80412a208e74a848]),
(0x930581011609292a708015871014ad,[0x22430ef72c09,0x1cf4a00a08c4c,0x1aa038b048cc8,0x1435ec72d23],[]),
(0x910381111609612b70821537101038,[0x1c3135500a408,0xa710d6183c0a],[]),
(0x930581011608692a70820497111465,[0x2553e041ace0,0x16a23e0129c02,0x1f0394241a960,0x2551c4f82c83,0x1aa1b8e104109],[0x3e0c3394b69d0919020114d284249]),
(0x930581011449292a708215871010ad,[0x2a19d28281f0,0x16b0ab4bcc8,0xc0639644c04d,0x200291a63b96a,0x1e662c0449441,0x1c04b14269106,0x1e051d2828c44],[0x1d092182053d6e834451b0e7c4115,0x3e034b5607050c31147288dd044c1,0xcc13ad8a821ed12405238dd048c1,0x40d4316531c6a139f0490b584c41,0x18ea4104e1c1af62420594e9c4c81])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_50 : OK 16 L17.flatten (d16_1_50.map (fun x => x.1)) := bat_ok (by decide) d16_1_50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_51 : List (ℕ × List ℕ × List ℕ) := [
(0x930581091609292a708215873090a5,[0xc16b0ab71009,0x268348b730a0,0xa482d4733c01,0xb00ac6021da6,0x1a42acc13b20f,0x9639e830c4d,0x6253dc923107,0x14038c48839e5,0xc48826411cf,0x169619e469441,0xa05c1e708c8d,0x1aa70cd041429,0x84886f71d4c,0xc15c1802b88d,0x1e051d2820865,0x180309a95a1c4,0x12e020cc1b44a,0x223ccc52567,0xe023e0510d6a,0x2012986d5b804,0x16620030134ac,0x200095c3229a6,0x128039ea6086d,0x2069870615cb,0x9639e808c4d,0x1c54b54334101,0x753e0512c68,0x60429ae3c12f,0x62044c2a570,0xc1030ab4b48e,0x412d47341ec,0xe07a96444043,0x1a0305c980d85,0xa79d2828c44,0xa0810670bd46,0x17358682d23,0x1cf4a02d1306a,0x1e702964408a3],[0x299030c2059d24788ad438e340315,0x160f491a81880c71d4b304d701cc0,0x1d30218231390b7814d2b11382309,0x3104481a35096e285f031ceb04115,0x227916e525a51c1063b11184909,0x25ca78464634c8140053aca984c09,0x35f0598013a0446246a2b8f0c5c80,0x2022624a41ba0f598ea034d5c822a,0x3e0c4b94b680651208131cd7894c0,0x11807a50b308a71c1cd5044c0a029,0xd86780ed214224416e4a8810a02a,0x483801af128a7331095b8fb0a205,0xc817a92e634c8140053acab4a209,0x3daa1c1680398708925219110a222,0xc817a92e634c71400542caaca228,0xd6e8010d214274bccc1289ecb044]),
(0x930381111449612b70c21587101038,[0x620a0a74a80d,0x1221b82d0190a,0x12d4382261860,0x2a189e741409,0x4f08ca742809,0x1c14b4433410c],[0x2dcf404a038cca23449830aa000c7,0x208169c406394b78cc54c0e680117,0x202461ca06b94b798624c0f501017]),
(0x9305010916092d2a708205871010e6,[0x480a9893bdc0,0x1e121d8052162,0x12c120ce7b420,0x1004a84179dc3],[]),
(0x930581011248692a70820587111465,[0x287a4e30354c,0xa29dc32220f,0x1aa40c014c0ee],[0x29624b428600ce241e728cd5c4249,0xdaf5020c4982459ca2720e884309]),
(0x930581011448692a7082158711102d,[0x1af4040762c69,0x812ac0f830e6,0x6639646c049,0xc022dcc2b450,0x20029ccb53483,0x1f029c0152c64,0x1c04b1423110d,0x11b4b0498e8],[0x1d09218207aa0c5b4451b8e4c4115,0x29664b6006106e405e7114db444c1,0x25070806b819ee130a4534f5448c1,0x2062200ce6360f2a8e9584da04c41,0x14ea4080e1c1af62424598e844c81]),
(0x930581011248692a70821587111065,[0x1af4040762c69,0xf208ea5a0ac,0x20f3906558141,0x8502d4713e06,0x1f02142650d67,0x1c04a0cc1b44a,0x60729a881d25],[0x25070806b819ee608a4534f7040c5,0x3e0c4b94b69c8540c41018e9c40c9,0x39665120c7a02069ca21a4e9444c1,0x15a0520e64ba0f5844c1911304889,0x824599ee81d281a9a02b0f544909,0x350920e05788e07058a598d804c81]),
(0x930581011249692a70420587101465,[0x1e80a4ea0086c,0x20f3942402d43,0x253ad5078083],[]),
(0x930581011249692a70421587101065,[0x1f01ad47090a0,0x6243dca01527,0x2e4b46064106,0xcf0112c2882b,0xe52297078c02],[0x3e0c4b94b69cc3400a4088f5c40c5,0x148c4b8c3105005c1e7534d344445]),
(0x930581091609692af042058710102d,[0x23429ae3c120,0xe58296323c20,0x1a0705861ad28,0x14b2c1e718081,0x2381da052165,0x2f381482a46b],[0x41ee6b16a4a0e62906208113c02c5,0x1d4c222091880b095cf698f240315,0x563818af1254e63500390a9ca205]),
(0x930581091608692a70821497111065,[0x14503e0711069,0x164018f01142c,0x2d041861b967,0x1c9020cc53443,0x868d890bdc7,0x14f01503224e2,0x2791255994c,0xc734460ad28,0x203b48b43203,0x603c10d53825,0xb611a111ccf,0x71c1e56ad41,0x8502d4713e06,0x1cd0052c1a0d0,0x87a4e31354c,0x4d6052e30d0b,0xa8524e3735e2,0x1066242d10dcf,0x1004b9e26b143,0x20009dc3229ab,0x40619e44956e,0x1cb311a12c182,0x459582819e7,0x1407950920867,0xd0b8e362206,0xcb011a12b202,0xc1190e58524,0x1e051503224e2,0x128039e21a98d,0x6041dc1541af,0x604a9ae7c105,0x8502d4f31c50,0xa0790671414b,0x14013dc920d05,0x100ac67315a4,0x80588ef328ac,0xe6a0c908983,0x1ae0052883066,0x120439e26b143,0x407b0ab49888,0x87a9893b843],[0x8664b8e82a88d5c1e1030e8802c9,0x478154c6ad011bc89338f5408c9,0x40a4101664bd076854c1b8ec014c1,0x296943404604ee141e61951241530,0x1d44600227a5cb440c3694d88222a,0x1dc0788ad624640c10652d11c40c5,0x3e0c4b94b69c4640c01214e8440c9,0x3064009c72a9060b5f04ad13044c1,0x41ee6b16a4a0e6290620811444889,0x14676912882c0653c22638dac488a,0x8b03b928185807996a690e9448c1,0x386c3002223d478212b2b4db448c8,0x1ded0a069314102098a5b8ec04c09,0x19416a12538c4c2020f72d1304c81,0x112180d4c6b84703cc82ad11c4c82,0x2f331a3415c281d4b490e944cc0,0x196a7819040c853b4414b8dac50c4,0x20c72144d82d8a7242078d14454c0,0x1df0428a410c0e619690b4db458c0,0x5637a0cd608a03c124538f545c40,0x18e81888d5c1cf62420514e845c80,0x354b8100540dc23242f3b0e885d00,0x16e1a5f00b48a418e5130dd08330,0x2d28839af1280723066094d889114,0x2cc3839af2280713109094ea09130,0x21c65b04129c0f50e09234efca130,0x382281c6c22daa4a0cf015124a209,0x1d4260024799cb1c128694ea0a228,0x3cea180850b98832d30134efca230,0x29a83104182d2070ca77b0dd0a320]),
(0x930381011649292a708215871010a5,[0x4163c0821d2b,0x207958b3b483,0x20f3a96218085],[]),
(0x930781011649292a708215871010a6,[0x1e1130eb48088,0x189120ce7b401,0x4d6190e58121],[0x483801af128a73310972cfb040c3]),
(0x930781011449292a708215871010ac,[0x1e66048b49440,0x4f005485a4ec,0x4f6002859d24,0x12e020cc189aa],[0xc817a92e634c81400559cab440c3,0x1563008c86292e241e169cb8c4c03]),
(0x930581011449692a70c21587101829,[0x417a0a760069,0xea78c8504048,0x14279d2820065,0x1f03940152c64,0x2a38c0f2a510,0x1c14b46064106,0x6c4a0cd105cf,0x1c04b1423110d,0x42c04a5b8e6],[0x396153cc7190456b200424fc840c5,0x92820ce653d90734050acfdc4115]),
(0x9305010916086d2af0a20587111024,[0x1450906713e00,0x1a24b00f32d0e,0x1e11298829d24],[]),
(0x930581011689612a70822497101465,[0x1211a00f6b14e,0x1f0384a402d43,0x12140d8d781ca,0xf2a8471a089,0x872ad5078402,0x29439ea6806c,0x17220a69c6c,0x20f3942a0106b,0x1064b5ec1844e,0xa1790675c142,0xe4b54364106,0x20f3a9612b883],[0x3e0c3394b69d0919020114d2c4249,0x293996e2c04f6346a410adc4445,0x2f31d8b2204d70d50494ba444c1,0x1ccb1bc8d415c20242a640eb04889,0xc8878190518a2734e9584f0c48c1,0x4a4821cf58d226180d51cfcc4a09,0x1d4b0bc662200c70a092b4d084a81,0x563818af1254e6350401ca744c09,0x300b1888d441cf3242a394eb04c81]),
(0x930581011689602af080358710142c,[0xef1150158c04,0x1e051d2820865,0x27ad01234ec,0x8029ccb5404f,0x502ac01334e4,0x14078c85440e9],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_51 : OK 16 L17.flatten (d16_1_51.map (fun x => x.1)) := bat_ok (by decide) d16_1_51 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_52 : List (ℕ × List ℕ × List ℕ) := [
(0x930581011688652a70822587309025,[0x20f0906a01cab,0x2263cc401569,0xa482d470bc06,0xb218f0134ac,0x205412e21865,0x1ed1012838d8b,0xe12a9701808f,0x26348b41cc9,0x855be013a8c2,0x9720cd50983,0x1e60b0a470969],[0x39690bd88290c23b60a1809d44219,0x5076b0a45880953e061b8f9c4309,0x4834a16e140af6b0ca01cbf84415,0x1822591ee81d282a9a3030f9c4909,0x5634bca4130ea819a0438ed04a09,0x1d4b23cc81880c716090b4d7c4b01,0x563818af1254e6350401caa84c09]),
(0x930781011649692a70421587101026,[0xef285420208b,0xa438961019ea,0x12c120ce0b40f],[0x18e56a8106046b125c8790ab840c3,0x92820ce653d90734050acf744113,0x563818af1254e6350021ca9c480b]),
(0x930581011289652a702205871018a3,[0x6143dca39520,0xea0be0500c88,0x14b19447011f0,0x18a4044f71120],[]),
(0x930581011489612a70822497101471,[0x1f0384a41ad40,0xa153e071ac80,0x64541e7004ae,0x1e341d2251401,0xa123e0758d40,0x25829671bc80,0x1834b5e670448,0x6c7216f68829],[]),
(0x930581011688652a70a22587109025,[0xe150c90400af,0x227b0a449808,0x1281b9e16b140,0x205412e29864,0x1af00868624eb,0x14608c854be0e,0x160118e56408d,0x26348b41cc9,0x8502d4733e02],[0xe0f628a241dcb300244b4c084289,0x20f5204d311c91b0a13acba04309,0x3c8909cc27340542c70628f6c4889,0x3c8909cc26b80542c70628f5c4909]),
(0x930781011648692a70801587111424,[0x4f0b0a448168,0x43024af70548],[]),
(0x930581011689692a70820497101465,[0x1e712964004a8,0x20f504a702c64,0x16a291e700450,0x1f0384a402963,0x141181e771110],[0x254b60f2304a59dc61a051c4249]),
(0x930581011689252a70802587101863,[0x2521cd00296f,0x2053dc83b124,0x1c04a9a30c106,0x8b281e2830e6],[0x39690bd88290c33b60a100b244249,0x3daa1c168039870892629111042c1,0x2507684a482dee328401b0ea04309]),
(0x9305810114c9602af082358710102c,[0x1e71150158c04,0x5058485698e0,0xab21cd078402,0x1e7280222216a],[0x44d2ad002186a3bdc9830ab440c3,0x1cc3121a07a9cb604854c0e644113]),
(0x930581011489252a70822587101073,[0xa1590ef82806,0x1ee5248043023,0x14009dd078c88,0xe4b5433410c,0xd30a0560d69,0x55c04d38cc4,0x2521cd052c0f],[0x2501688c35c14c2bc07238dfc4309,0x3e096380569cc342964088f5444c1,0x1c60329cb78a0568489430dc848c1,0x22230ea1bcad8390b498e744909,0x202461ca06b94b79869808f504c09,0x3147589ee80cc02a428234e844c81]),
(0x930581011488652a70a22587109031,[0x271be0501148,0x64515c178207,0x34354e14127,0xcf030ab48881,0x20f3906558540,0x640c1e571cca],[0x2d41638432a487441e6034dd84215]),
(0x930581091689612a70822587309025,[0x22619e44956d,0x8b299e20b010,0x2050906a31c0b,0x1206b06833dc2,0xe57906a5c002,0x2682dcd2b004,0x22330a468169,0xa03906a5be02,0xa03a964185f0,0x405b0ef3208d,0xa703e0a1106b,0x12b330a46bc22,0x805958283cc7,0x8b100a7641e6,0xc4b5e232d0e,0x14d7260161868,0x60429ae3c12f,0x16400a05618ef,0x1c9685001a986],[0xc820ad00698aa3bdc9640b8c0329,0x3ccd0a0a282560610675390680331,0xc820ad00698aa3bdc9640b780b09,0x44d2ad002186a3bdc9640ab42a09,0x20097360f3146122d47130d1c8415,0x483801af128a73310e5a4fb09015,0x18e56a8106046b125cf220ab89405,0x20ab6b1c753d2280cc0090aa4a029,0xcca4b8e8214205c1ed130fb0a209,0x2da5821cf60ce032922204d04a221]),
(0x930581091689612a70822587309023,[0x2682dcd2b004,0xa723e0a10c0b,0x41330a46ac09,0x202595a020cc7,0x3429ae3c12f,0xcb091a560a00,0x4a78c87480a8,0x5241ea08ceb,0x853ad4078602,0xd4b8261c188,0x243dac3ad23,0x203412e229a5,0xc0605cd2412b,0x12b130a4685e6,0x9409cd1998f,0xc1601ae2412b,0x2232d2d28184,0x1c04b54334101],[0x2d4c6ba0f4a0e62140208d0f40136,0x3e0a2b4c860464100ee5a47e8092a,0x3daa1c16803984089263951101036,0x6279d0e094866a9895c08c81416,0x2d8a80043699c90bca74105141432,0x1a27a54e098a860c8b3c07fc1446,0x1d0c48c2b13cae800ca690f4014c2,0x1c0c4bca810c2472a0b698cfc18c2,0x340b43ce3214267260a608f1c1c42,0x24a3130c17a90b71da40410604132]),
(0x930581091689612a70822497101065,[0x415b0e03208d,0x258106a300eb,0xa723e0a10c0b,0x262566795a8,0x160111a62c18f,0x1001a4ef6894e,0xa4580ef32850,0x206c10331dcb,0x1e0395031254b,0x14d7052c820c3,0x1852094f324eb,0x91a0af6894e,0x8d0990c589d0,0xf215823a56a,0x226016469cc8,0x181dc35a144,0x1066348b70829,0xe6591ac80825,0x1e03950312544,0x8b01cd0784a2,0x1064b06d785c2,0x4063ccb49488],[0x296e4b1f069c4640403214e5802c9,0x298881dcf5904148ccd014dd008c9,0x2c66805af028476250e290f540a89,0x2dc279990525a009c65220dc80cc1,0x8a780d0c7040433daa5a4ea014c1,0x1cc3121a07a9cb60485824e642a09,0xc49298047316a820277b4de08229,0xc456356a32507241e1038d188445,0x92820ce653d9073401594f749405,0x29680a4643b9f0608a06990609441,0x2543820cf0808c2b567138cf8a221]),
(0x930581091489612af0a20587101831,[0x14708c8543e00,0x8351dd078025,0x14181dc01a085,0x2f50c85480e8,0x14311d28285e0,0xe351502801e1,0x6a29d22821e1,0x10a1a4ef0804e],[0x38ec6ad0553d2280c86004aa402c5,0xc01694c86292e141eb390a78a205]),
(0x930581091689612a70822497101063,[0xa723e0a10c0b,0x4a79d2820065,0x50595a020cc7,0x10304a47296d,0x4a1be07490a8,0x60429ae3c12f,0x1427950301d24,0x1cb2044683587,0x225b0e03208d,0xd3052e5a190,0x202418653967,0xe6591a12b202,0x40619e44956d,0x8d598e508a0c,0xe42ad501040f],[0x41ee6b16a4a0e6290620811400132,0x300f40cc92a9cb3b4900890080136,0x212481daf080a23314e58cfc0013a,0x1822591ee81d282a9a3030f74092a,0x2865030463ac897060d7a0e340932,0x41ee6b16a4a0e62906100912810c6,0x300f1a029129cb3b490298eb01132,0x1cc2021a47a9cb6052580ce7c1416,0x3dc45c0a23b52802983304db81432,0x3dc45c0a269c064a983404dc01442,0x1cc2021a47a9cb6052580ce4c1446,0x3dc25c06969c082a981218ed814c2,0x3c820c180539266a0a359cbc440ca,0xa34a14e0c08f6b0cb388a04411a,0x2d629061960f125c7590c244132,0x3c820c100539266b0a359cbc044c2,0x8c971c8f0950d02d5060cf6c488a,0x146971c2f1100d42d50618e98490a,0xa881daf08d223314e590e104912,0x563818af1254e6350401ca6c4c0a,0x8d7244b098a83be0a60d1184c82])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_52 : OK 16 L17.flatten (d16_1_52.map (fun x => x.1)) := bat_ok (by decide) d16_1_52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_53 : List (ℕ × List ℕ × List ℕ) := [
(0x930581091689612a7082241710106d,[0x12b20a06634af,0x121735433010c,0x445bccc3a405,0xa723e0a58c02,0x822bcc93b00b,0x2d039661b208,0xb818e4688a1,0x68029ae7a427,0x1aa7052c81903,0x579c8b1c04a,0x12b130a4699e0,0x10184a76ad4e,0xd0990c809cb,0x14038c85441e1,0x80595823bcd0,0xa77808b54043,0x682dcd2b024],[0x4834bd4e309806960b3a08340338,0x41ee6b16a4a0e6290610091241116,0x1d4c092027a40b298686b8d081132,0x248a0c00241d857986b734dc42138,0x250461dc25814d1c1e1314dc82318,0x1ca21a9c07a1a462566804e842328,0x10a3805af521804984e59cd802330,0x1ca21a9c07a1a462566804e7c2b08,0xa34a14e0c08f6b0cb11ca044116]),
(0x9305810114c9602af0823587101038,[0x1e209d2858065,0xe30950f02850],[]),
(0x930580091489612a70822587100473,[0x1834990d009cf,0xc72ac62201f0,0xc8489cd0306f,0x23429ae3c120,0x10648d8253dae,0x1ed6080640d69,0x1af1256c41803],[0xc874a18a33a0f289ab0808884036,0x31405c0e920ca2339e80b4d404126]),
(0x930581011449692a7082158710102d,[0xe57ad440c040,0x27910a5b8ec,0x43520a7481ee],[]),
(0x930581091689612a70822597301023,[0xe42ad4178202,0xa409ccb50a00,0x8582d4733c20,0x164098e560a00,0xa78296403c23,0x1e7115032280b,0x2682dcd2b004,0x41591a63c185,0xe522d5010c2f,0x848d8d7b84a,0x60429ae3c12f,0x16429cc11320f,0x8d0ace560a06,0x260418d2adc4],[0x100a685cc80d6831c492bd060013a,0x116a604667a5d01350029c3481432,0x2d880b8643b5f0508a04989301442,0x31445c02910c072b9e8698dac14c2]),
(0x930581011249692a70821587101065,[0xe47ad450c040,0x1c14b40644183,0x1cf4086a61520],[]),
(0x930581091489612a70822497101073,[0x90004ab51cce,0xa703e0a59062,0x18d0190e5a422,0x10900d82535ee,0xe435430c12c,0x14081dc12a083,0x262566415af,0xaf01d235a844,0x160818e568881,0x14028c907b8e9,0x103024ef6894e,0xc8634814b962,0x190091a63b96a,0x24041863b96a,0xa81bdc93b142,0x20c3044d72164,0x1f029d232094b,0x186034814b962,0x940d8253dae,0x72be0412963,0x8d5c1862b827,0x4804ab518ee,0xa81a4ef6894e,0xe60528329a4,0x100b8ea30c8d,0x243dac3ad23,0x10048d8273daa,0x14278d69434a7,0x1274094f6146d,0x226396441ccd,0xb2904f830e6,0x8d0990e8258b,0x6c4a0af7094d,0x1a061909089cb,0x1271be0541142,0x120189cd2990f,0x3424ef6894e,0x80541e70acae,0xef0150358944,0xa03be0a1106b,0x1603904f0b0b0,0x1e029d2358944,0xe67ac650c044,0x406a56641583,0x66b2014adc2,0x12800d8273daa,0x10204a772d46,0x18069909589c1,0x81bdc93b142],[0x41ee6b16a4a0e6290620811480132,0x396053d211a1a43b202314e680136,0x306b241c239521435ea30114802c1,0x29697300269c6643e01214ebc02c5,0xd30291ed09987401c25a90fc02c9,0x1a87942412cea7418930cf5408c9,0x386602ce543c2283544624f740932,0x3da4041093b8a358981518e640938,0x3dc05c06969c8832981114e7c0cc1,0x2d4c6a4a243a013900333d12410c5,0x11cf00e026202b3152d3a90fc1132,0x82432dee81d2850c05634f2c1432,0x18a2024e37aa0c5b504704f301442,0x298082c6969c8833dc1114e4c14c1,0x32027a824320093b9651b4f6414c2,0x396053d211a1a43b202314e642134,0x2dc37a801219a23c189414e4c2138,0x2c0f188854aa0c3982e434f2c2289,0x25076984482dee500a3604f302308,0x396153cc720da013208494fdc2314,0x29617304501cc343e044b4f642318,0xc07689016394b79126814fdc2a09,0x1c65320817a9cb60122834f642b08,0x32007a9211a1a43b962314ebc4132,0x240522d8381d06735420bd1244138,0x3e096380269c6642961214e6842c1,0x3e096380269c6642961214e6444c1,0x3e0663828688891a967014fdc44c2,0x12181c451b8cb7b1446a0ea04889,0x3da41b8a281d8a019614a0ea048c1,0x38c912c817960c01d4868cf5448c8,0x38692ac2413c0d81d48618e644918,0x1cc3438456a4805c02c53d1244928,0x208169c406394b78cc9814e644a09,0x300b1c1c241121335ea394e884a81,0x184169d235c14c79100714e7c4a88,0x184169d2382dee51100614e4c4b08,0x20ca3944e241af6242b1811484c08,0x208169c406394b78cc9814e684c09,0x3c450c0866b8035a187524f744c18,0x208169c40731f050cc9594ebc4c28,0x1d0e4a8a4188c15c18f034f2c4c42,0x2162099af2900e1b0f04a90fc4c48,0x18ea4104e1c1af6242b014e884c81,0x41ee6b16a4990720c02094e888036,0x396533c816020938da2520ea08134,0x2d476b8c40c10c78065124f7482c1,0x1d092182053d6e83443614e7c9016,0x1cc21a02953d9073480594e649026,0x1d426002433c6d741255a0ea09034,0x382281c6c22daa4a0c503d1249045,0x1d09218207aa0c5b443714e4c9046,0x418813c812acea701a9198e6490c1,0x2d413b9280404c79464698e6490c4,0x2d443b928801ed288c160cf549114,0x1581801093b8465bda450cf549130,0x92820ce653d9073401594fdc9422,0x212401ca2731f0518615b4f649442,0x10224994b6b060820ee794e88a034,0x418353c01219a23adc9414e7ca130,0x298581dcf32c60125040b4f2ca304,0x14224a14b6b08381cce781148b004,0x1cc21a0297a9cb63480814ebcb005,0x1cc21a02953d9073480594e68b024,0x418443ca702daa704461a4f74b084,0x18ed6205000ca92056f7290fcb104]),
(0x930581091689602af082358710102c,[0x620a0a74bc0d,0x50595a120cc7,0x2c689c858126,0x10970d806bd41,0x1814b5e272d06,0x2330a44bd6d,0xa77906a1400b,0x181699090384b,0x202598e568480],[0x4a4821cf58d226180d3a8fcc0133,0x3da62852481d8a10d6e020ed004c3,0x5634bca4130ea819a0720ed010c3]),
(0x930581091489612af0a22587101031,[0x617220051da9,0x1e151d2820065,0xc36844071530,0x64828e573c20,0xa03904b519f0,0x103485ea71c0d,0x30a0a768949],[0x5e76b0c402d0e50865824e3c02c5,0x20032b542338eb4be040b0a140315,0x2809818af10c2462cee434b1c10c5,0x1563008c86292e241ed384b8c9015,0x1563008c86292e241ed384b809045,0x15a95a8ec10460239f0320270a205,0x1905684606292e1416f21ca94b005]),
(0x930581091689692a70821597301025,[0xe57a9641c040,0x8b098e560a00,0xa412d47341e0,0xa722d4f80c41,0xa43ad42099f0,0x30595a020cc7,0xe42ad4f08050,0x1642844f830e6,0x16439582099f0,0x16521cc11020f,0x205090673280b,0x1ea388682a404,0x458a057a8cc,0x60429ae3c12f,0x872ad420a1f0,0xab391b079822,0x53c04409943,0x16e311a12b202,0xc69909589c1,0x164288263b20f,0x750c8578608,0x751070104af,0x1ea100e540c89,0x185219e20a56e,0xb330a40bc4d,0xc1801646b0ae,0xe953e0540c82],[0x2ce11380880de6491456b0b70013a,0x1c462a92443d816b96304100c04c1,0x186e69d6a805e2400a4624fd00532,0x116a604667a5d01350029c34c1432,0x1c453280c7a0816b963824f7014c1,0x1403734cf4244122d4c81d11c14c2,0x656b1f00b84a4a0c7590a304512,0x10b7aa0e398812b04968c5ec4c0a,0xc087ad81315247354714100c5440,0xe0f42c812980c73547124f7054c0,0x25a7308815be0e6154040c5ec8055,0xaf4a1d0530666882459c34c82c8,0x32084a8411b8cf591a501d11c94c0,0x1d617184a2b5f042580190a30a049,0x15b01a9e608808225cb3b0b70a218,0x1190095e27356a020e61a4fd0a248]),
(0x9305010916892d2a70820587101066,[0x2f391020314b,0x503900159945,0x14f100a748c88,0x8279d8b2840a],[]),
(0x9307810116c9612a70803587101822,[0x223bd64030a8,0xcf091202a98b,0x61120a74bc0d,0x4f0b0eb48088,0x4f59d812a083],[0x2da5821cf60ce032921110d0440c3,0x2543820cf0808c2b56e388cf84113]),
(0x9307810114c9612a70823587101032,[0x1890a0cd0384f,0x16509cc02404f,0x6113da838125,0x182484cd7ac08,0x4162566795a8],[0xcca4b8e8214205c1ec688fb040c3,0x15a95a8ec10460239f04182704c03])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_53 : OK 16 L17.flatten (d16_1_53.map (fun x => x.1)) := bat_ok (by decide) d16_1_53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_54 : List (ℕ × List ℕ × List ℕ) := [
(0x9305010916886d2a70a20587109024,[0xa412967041e1,0xb110a7641e6,0x6243c2a39520],[]),
(0x9307810114c9652a70822587101032,[0x1e60b0ab48880,0xa77ad4404022,0x2f391005b145],[0x4456adf02186a3a1c04b0ab840c3,0x1cc21a0297a9cb634802c0ebc4113,0x1905684606292e1416f390a944c03]),
(0x9301814110c84d25f1024436fa0220,[0x221c1eb01ca6,0x1a560cce5c120,0xa3019e172c49,0x225be053a860],[]),
(0xc506886458304107b075000387fc00,[0x1420b9a44006f,0x412254d02065,0x835096e69401,0x4a704081b5e4,0xaa138837ac28,0x417150c1a5e4,0x1457056478062],[]),
(0xc98048c6400ae113c4f00c00f381f8,[0x20e3284320025,0xc3089ea801c9,0x62099a95020e,0xc11a9307104f],[0x260f734c542cea20c41030ce062a0]),
(0xc8c05c068007e00f83e78070e39c00,[0xee4956623d00,0x620c1e56808a,0xc74916e03d05,0x438040d23d45],[]),
(0x881f1c0600d0f11e700033ce078cc0,[0x8b1bdc6100a1,0xce2a96480067,0x835bdc6100a1,0xc522d4e79c60,0xa67296483c67,0x6b23dc5004c2,0x1a94315011c01,0xc5239eb51c60,0x1c5519271ae04,0x224018d1bd24,0xa61b9eb81c8a,0x1503b9a932005,0x1c032883820a7,0x204098d23d23,0x1ae828c548ce8,0x1601bc4133085,0x16f200a609c62,0xa63b9eb51010,0x12d620f00a802,0xa6538071ae04,0x832b9eb500c8,0x41780646216d,0x94314d11e01,0x1ee2ac64384cc,0x16a33a071a4a4],[0x2d27104c08208c695ca1bcd842115,0x29ac825cf59cc310405220450228c,0x205052cc72312100dcd2bcaf02505,0x1490635093a9c100c4b33c97c2541,0x41ee6b16a4a0e3104062911542c41,0x29cc69d66441e3114810250742d40,0x41ee6b16a4a0e628c410111584c50,0x41ee6b16a4a0e520c4101915c5070,0x41842a4e832dc31040f534924ac01,0x260e3a0cd7ad45204031308d4c070]),
(0xc81849861008f141c87004cf800cde,[0xa62298774060,0x8331dca63ca0,0xee53cc408062,0xc5231401c0eb],[]),
(0xc98049c6400ae103c4f00c00f381f8,[0x430c1ca480cd,0x438040d53d26,0x62099ee48150,0x4350410734cf],[]),
(0x9309814111c84d25f1024436780300,[0x2031116603427,0x1e60146162c49,0x853412e12801,0x413a96f81404,0xe61ac810404d,0x4159cb01a80f,0x8b11cc303430,0x1e43a8680a402],[0x41ee6b16a4990719041015018002f,0x41ee6b16a4a0e60880520d0f8012d,0x41ee6b16a4a0e62906208114c102d]),
(0xc4168e044c302162387300c6140ec6,[0x417298f38088,0x10209c8e4814d,0x1020a92d200ee,0x1c40bd0a00c4c,0x41239a879d4c,0x1ca790e11a04b,0x22521e4681c7,0xc5041eb48d8d,0x23521e4699c7,0x1447b8c312161,0x16f010a65306e,0x14811c8e00c2d],[]),
(0xc9304b064009e103c0f8018c039df8,[0xa43ad4e63cc0,0x62684104292f,0x430b5cf48110,0x6113e0073548,0xa43b98b520c0,0xc75900572989],[0x25c6640ef6aca4188204284f82581]),
(0xc94048c6400ae113c0f00c00f381f8,[0x1c8298eb03c8a,0xa43ad4e0190c,0x1053ad44019cc,0x1c82a96603c87,0xa44398b300ea],[]),
(0xc4168e044c302162387300c6140f06,[0x22521e4381cd,0x223b5ca48105,0xe20a0a9701aa,0x22710e87a54c,0x14e190e87840b,0x43539a778104,0x223a0a9531ae,0x1447b80312161,0x227298f41487,0x413a0ad7012a,0x1c453c0b0b062,0x223b5ca2bd09],[]),
(0xc4168e044c302162387300c61412c6,[0x224292d700e4,0x22710e87814c,0x1447b8030a162,0x1cf5100b13061,0x62539a72010f,0x1c453c0b13061,0x1203b42281905,0x1c47a9820202b,0x1c47a80312161,0x4123d0a335cc],[]),
(0x8506886478304107a1f5000387fc00,[0x8208c0a4b9a5,0x64135c04c141,0x412154e03c69,0x16c3be002b8c8,0x1007a8e613561,0x18732d2f81500],[0x15046bd2e819476040312c3e00153,0x4805c0ae7898351d264343e80155,0x14cd228ee621e98040312c3e00913,0x44b0306e5120579d264343e80915]),
(0x881f118600d70166461030c679b300,[0x4f0ada44806c,0x225bcac23523,0x895bdc8080e2,0x837ada240027,0xc50404c525ae,0x4c484c55b40f,0x1077112b1bc0a,0x830bdcb6a0e2,0x416b08f2ac06,0x1ee1ac413a488,0x1077296383c89],[0x2d8d43e0e4840520c4a31c39c2501,0x41ee6b16a4a0e520c410191504d40]),
(0x881f1c0600d1c11e700433ce060cc0,[0x645bdc6080a2,0x4d0a1e460069,0x4f5840c234e3,0x6402d4e094c2,0x414356463c69,0x835bdc5128c1,0x224340c23d23,0x1a24040c23d23],[0x31095b5cf828e101483118c8c128c,0x15847adaa320ee48c41040e78501c]),
(0x881f118600d501c64604333e663300,[0xed619e280025,0x1641bdc910101,0x647ada240029,0x6458109129c1,0x646bd4812401,0x187080a67c04b,0xed60a06080af,0x8342da1709e9,0x182384c57b40b,0xc50402c71daa],[0x1c85525f032d83104086b85d0120d,0x29658250e635e7304031105f85803]),
(0x8b07106600d501d8418430c9983fc0,[0xe20b12f20163,0x12b7a0e228026,0xed611e280023,0x416b10f22c03,0xc84940a7b5cb,0x12b43dc5100c1,0x470b12b201e3,0x1ab401e12b046,0xa67220a4b40b],[0x21a65c1cf4b0e520c410290245083]),
(0x8bc1101e141631c6406600320670de,[0x1241ad4e78105,0x12f42d4439466,0x12b23dc829860,0x105490ef50163,0x1e942da7194c4,0x645a0a9729e0,0x16978cc8238e5,0x647296981500,0xec698af0ac02,0x1091b9eb0988a,0x645a405429ee,0x76356f098a2,0x128239eb51860,0x642a60a5b80f],[0x24833bcb069962504086390e003c1,0x2d8d4be0e31547204031203e425a0]),
(0x88c71c0604d1b136700136cb80401e,[0xcb3bdc410061,0xeb33dc311481,0x222b0eb481ed,0x4f094c76816c,0x412bd2d58187,0x227ada532587,0x1eb114c700c2c,0x167218af70860,0x416356549de8,0x67200ce2ad4f,0x83598a7029ee,0x643ad4e2c0cf],[0x28cf81dc9191a22ad810209cc4c14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_54 : OK 16 L17.flatten (d16_1_54.map (fun x => x.1)) := bat_ok (by decide) d16_1_54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_55 : List (ℕ × List ℕ × List ℕ) := [
(0x8b07106610d6c1d8418430c8063fc0,[0xeb7a58228026,0x1eb11d0961820,0x227adac40ce9,0x1262ad4e3810f,0x224312b19de4,0xc55a0e9029ee,0x1e959d06080a2,0x1287ad460b8a2,0x416356f180e4,0x4c0b567201e3,0xa64ad4e78107,0x1095bdc6100a1,0x226356f220e3,0xe428a61c124],[0x2a0f62ce6439a3114810249a80383,0x354b341ee4a0e31040c2143f02581]),
(0x9301810913087125e22204c7980886,[0x22729a881d20,0x20b48742e0e,0x142385e822410],[0x563818af1254e031a8390ab4a203]),
(0x881f1c061010f11e680033cf818cc0,[0x6433dcb384a0,0x837184b2bc0a,0x225bd0c23403,0x8f1ace6100a1,0xa6238ea5c060,0x83339eb504a0,0x837ace6080a2,0x1ac4802283d07,0x1a9031500a0e2,0x2203d0c22da3],[]),
(0x8b07106610d6c1d8480030c8063fc0,[0x4122dac43c60,0x227816869127,0x1620a18378089,0x41635647a067,0x1ac080643c04f,0x4c680233ac8f,0x1054ad4e78cc1,0x1264140a79dcb],[0x3509829cf62c23114873006e8248c]),
(0x881f118440d331e66600300679b300,[0x8b1bdc8080e2,0x8341c0e4ad4f,0x6403c223ad28,0xa6635d012801,0x2203ccd2258b,0x412a58d23cc3,0x97906712901,0xa603150135c1],[0x412b539af40c4101cc5230ce8c1c0]),
(0x8b0710645010cd39c998030e00331e,[0x2231d6f524a0,0xa611dca7c020,0x4132cef724a0,0x1ee02cc2404ac,0x4133dcb3a0a0],[]),
(0x881f118440d331e66000330679b300,[0x891bd48100e1,0x6442d2f004ee,0x6821c0a5a5cf,0x10438c0f72d2a,0x6f4904142c07,0x222adac23cc3,0x644bd48080e2,0xc5035d00b142],[]),
(0x8879061e031cc199986cccc618001e,[0xa64a822581cf,0x1ca48966800a1,0xa64b9eb10d41,0x149339eb100a1,0x22839a8480ea,0xc57ac2923943,0x414b9b031d45,0x1662bdca20123,0x41740ca38128,0x1492b9eb130c1,0x1076802263a04,0x414b81032145,0x41740a93b548],[0x3dab62543138e6814810205b02053,0x398d829e312d05204073240b02073,0x39f06b143125073148102c0e4a700]),
(0x881f138600d631a64e00333e603300,[0x12e220ea5c060,0x645a44171de8,0xc53b4028302a,0x8359d09129c1,0x1241a0ea781cb,0xa63b5ca10201,0x835bdc911d01,0x834b9eb50107,0x644b9eb50507,0x1a629d828002a,0x1ca3c0692a006,0xc53b5d013140,0xc53b5d010141,0x1641bdc808122],[0x41ee6b16a41cc520c41025150124c,0x28cf81dc95b103234410149cc2254,0x31ee834e85992520c41028cc4a340]),
(0x88c710e600d541f0418030f3e67000,[0xc75bdc810121,0x1a5190228018a,0x416b0cf22c03,0x1663bdc908102,0xeb32441715e8,0x12742d4e014cf,0x83634a102850,0x412b0eb23c03,0x836b15011401,0xa63ad490bdc2,0x1c02a969218e3],[0x4ca80c0c6956479d024b8abc2055,0xd4e81c0c2a488784465b457c2415]),
(0x881f138600d501c64600333e663300,[0x1641bdc910101,0x1ab7890460061,0xed298418018a,0x646bd4812401,0x8358109129c1,0xa63c04c5340e,0x12e520e01ae04],[0x15847adaa7260640c4101ce78121c]),
(0x881f198600d4316646003c0679b300,[0x645bdc8080e2,0xa64b150135c1,0x1641bdc8080e2,0xb23c4143067,0x644ad4e09c02,0x12d33150100a1,0xa66352182840,0x1a92984150190,0x2c008c57a5ab,0x220308b6a5e6,0xa66b15012401,0x222b06b6bd26,0xf22c413b068],[]),
(0x930181111609512c70022567309033,[0x20c32dc208da0,0x20b3104509c0d,0x20241262b9aa,0x20311895bda5,0x16e6b20010c26,0x22598706b8ac,0x96b881428cc],[]),
(0x930181111609512cf0222567101033,[0xa40c1e732d40,0xa723e0a58c20,0x233aa00438af,0x20f3a96520061,0x1200a0cd531cf,0x20f3a96509068,0xe51ad4f81002,0x72bc432216a],[0x41e63b42a6116e48c0811495c8039,0x356c414e223e0e518230241e89049,0x528188e67a9cb6b010290eb0a031,0x3e0068945338eb4246c204b74a211,0x3e0068945338eb4246c204b78a241]),
(0x9309810103c84d21e20284377c1100,[0x221ad47041e4,0x807858b11865,0x41790eb04065,0x41814ea23c06],[]),
(0x930181111608552c70022567309031,[0x20f08c8501d4b,0x20b29cc41b402,0x14b29c300106f,0x20f2a96321c20,0xa838d707844a,0x1f00906a59d25],[0x2dc941d861c08f680aa088bf88415]),
(0x9621820023c0f2460a68f6ce000c00,[0x227918541c03,0x41391b02a003],[]),
(0x9621820007d0f2460868f6ce000c00,[0x457848361c09,0x62091b07a0e5,0x8311de501830],[]),
(0x930181191609512cf0222567101032,[0x2381dc22a00a,0x44815a63802b,0x203412e2a9a4,0xe52296f08c10,0x403418e28dab,0xe558c8f82802],[0x41ee6b16a3246222027014fa48033,0x30c74256e1c0af6808a088aa88053,0x41ee6b16a4a0e62906208116080c3,0x148d61c2812dee50069340fbc9043,0x148c69c2812dee50069340f9ca043]),
(0x932180191308f126660034c5f98000,[0x22499ae04185,0x20510dc602824,0x41634ce5c120],[]),
(0x9301811113087125624214c7b88005,[0xce095a900990,0x23215667b200,0x223412e015a4],[0xe4625f01944d52cce4048c8a031]),
(0x8a1f118600d3318646003c0679b300,[0x1641bdc8080e2,0x8f58c4140127,0x645bdc712909,0x64439eb524e0,0x647ad2143847,0x224b56f2b066,0x226356f32405,0x416b1257acc0,0xc5034228258a],[0x3d4c5a1ae48c410149031c590030d]),
(0x9309814110c05d21e202c4b67a0200,[0x164098f01b440,0x2258e060148f,0x413c1e059544,0xc0194816404e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_55 : OK 16 L17.flatten (d16_1_55.map (fun x => x.1)) := bat_ok (by decide) d16_1_55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_56 : List (ℕ × List ℕ × List ℕ) := [
(0x9309814110c85d21e28284b6781220,[0x2281caa20c0b,0x4179caa5c060,0x6a7950913801,0x4182ca023cc7,0xc45c18d13801,0xe6248d1a0c5,0x70ad4f22050,0x1141e732965,0x14c2bdc90a062,0xeb2002243e0d,0xa30298913dc1,0x45c10d338e2,0x86b0eb73c89,0x6f015090a982,0xa01a98913dc1,0xa84b14369dee,0x413c06a2140b,0x201406a31ca4,0x1c20c06731145,0x1a402dcc81907,0x200110a65b827,0x1c0620a96a864,0x1e01a0474ad4c],[0x8ec815a958de4719410206ec004f,0x96a49980285af40e07238db04831,0x1c032b848231f0505a65a48c84c21,0x2a0f189c54b1075b4810185a052c0,0x25cf2a20a58864330e10341589520,0x52e69143301e5830483aca9ca211]),
(0x962182012300f047c468c6ce0180c0,[0x4133e030208a,0x22341e30208e,0x2243e0301889,0x64820c103c4b,0x61c0a713881],[]),
(0x9309814101c84d21e202c4b67a0200,[0x8b098f01b440,0x4158e0679480,0x203099642b440],[]),
(0x260644790bd273180808c6cc0800c0,[0x22219875b460,0x221b0c723408,0x16c0a08304049],[]),
(0x8a1f118600d4316646103c0679b300,[0x6f5904140127,0x490b08b301e5,0x64439eb024ea,0x1820a5a6580af,0x1641bdc8100e1,0x415a40c219e3,0x647ad48138e1,0x414b06f33565,0x227b0690156d,0xa66352182840,0x41625a6580af,0x1637912240027],[0x2e0f6b9286148730403128948020f,0x2daa0bdd061487325031000ec250c]),
(0x931181011388592362028456d80609,[0x16a3be0340820,0x2281caa03c6b,0x294314f6940e,0xb0b470418ec,0x1ed6102b41cc9,0x20f19caa58820,0x203c10d1b96a],[0xe92156e0c0cf1a9ac408b284445,0x39e782d090154660c22234fec44c1,0xc8c69a0f480ee088aa5a11004c05,0x8ee4a1f068cac0048b5191284c81]),
(0x883f130604d631c64c01363a667000,[0x6f59041400a9,0xa20b08b681e7,0x835a445401ee,0x1820b56f380a6,0x1e41950908162,0x416b06532de7,0x644ad4e78105,0x645bdc812925,0x1e50adac18044,0x222adac23ce3,0x1241ad48281cf,0x222adac199e4,0x22614c7581af,0x835a44f400ae,0x1eb1950914081,0xa27840c59da3,0x4c0b565301e7],[0x1a0c6a16753dc4484031144644d10]),
(0x9319810111c86d21e30244367c0100,[0x2278ca459807,0x189311a372005,0xc81b0045b92d,0x22791632980a],[]),
(0x931181091388592362028456d80209,[0xc71c08b0b440,0x12b61006409af,0x1e0128872a069,0x203c10d1b96a,0x4180c072a966,0x245bdac3a0c3],[0x1ca22206c33c106a82e5a4ed80c25,0x21243b46f0b010338aa588db88425]),
(0x8a1f118440d3318646003c0679b300,[0x1e35912240027,0xe81b9eb53080,0x8b78d2238028,0x189089a6780ab,0x226356f32405,0xa6035d013149,0x1ee22d070b062],[]),
(0x9311802112c84d23e2828436781220,[0x22798eb2c080,0x4181caa03c6b,0x1e302841494e8,0x1f0100263acaa,0x186025642bdae,0x1004b54361dc4,0x35412e134a1,0x1ed49d8672c88],[0x39e28200c22c2a30da549cdd84129,0x2c0a640c21a5cd79c242a06004131]),
(0x932180191308f116720034c5f98000,[0x41198055a490,0xb0111c602823,0x22734d062c09],[]),
(0x931181011188790af1020466dc0409,[0x20f0a963288e0,0x18a410ef4880e,0x16a1c1e728440],[0x1c03808c5225ca5bdac404b2c4215,0x39f03ad8a18921020c5234e684311]),
(0x930381011348710e720214a5980885,[0xe90a06f6a80c,0x1670118f80823,0xe45be0312820],[0x3e0c4b94b69ca2220c100ce7440c5,0x39e7818095954460c41434f5048c1,0x665918a820470a5cf694f184c41]),
(0x9321810107083d07f06304c5998000,[0x412195003865,0xa13dc809d24,0x20010dca21c26,0x222912f1a806],[]),
(0xc08644610b10bf900a08f5ce0000c0,[0x2232ce44806f,0x18619022800e5],[0x11453212c3c16f684031389704063]),
(0x260640f90bd0b3900a08c5ce018000,[0x222190b2a460,0x640b0c501c48],[]),
(0x931181011388590b72028454d80609,[0x1ed430274ac04,0xa750443441e0,0xf21c624296c,0x1204388d2998a,0x2199452260b],[0x3e09634667016151d04288d344245,0x3e096348570d6151d02300d9442c1,0x3067215e6041096a8225b90084c41]),
(0x932180191708b116740134c1f1c000,[0x412ac836c00c,0x205588e468061,0x6482cc139440,0x41240ab33460,0x9339e813141],[0x3e096348570d6a3a041018d940117]),
(0x9309814101c84d0df30244347e0000,[0xa4119501b820,0x22541e72ac04,0x850412e128c1,0x2228e067ac80],[]),
(0x932182010708b116740500f9818cc0,[0x415be040286c,0x64541e232c20,0x1af6216228029,0x1cf5204033029,0xe02acc46c06c,0x220410e229a3],[]),
(0x931181010380550b72021464dc0009,[0x16a38da20120f,0xe5541e370440,0x1cf0a4e82a980,0x18a6a1243bc0e,0xc022d2c185a2],[]),
(0x931181091388590b72028454d80209,[0xe51a8011220f,0xe00ad4363e0d,0x203418d1b965,0xe680dab11020,0x1e101caa58d0c],[]),
(0x9319810111c06d09f20284347c1100,[0x8778c2260168,0x227a96704065,0x12823dc51a80c],[]),
(0x9319810112c85d09f28284347a0200,[0x41790a33980b,0x12c20da64380f,0xc722c026402d,0xf20ce14a84c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_56 : OK 16 L17.flatten (d16_1_56.map (fun x => x.1)) := bat_ok (by decide) d16_1_56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_57 : List (ℕ × List ℕ × List ℕ) := [
(0x9601830126026c4dc469478c039020,[0x4180c8803cae,0x2223e0500d0a,0x20f2896800c81,0x3441225b825,0xa823e0158c40],[]),
(0x9601830126026c1de069478c039020,[0x221c1e8710a0,0x4123e0550d00,0x853400b0a0e2],[]),
(0x9601830126026c0bc4698788819020,[0xa1808881bcc0,0x22441e500c86,0x4178c854c00a,0x412be0850083],[]),
(0x960182412c02cc55c0ea8748818220,[0xc1141e522060,0x222be060206a],[]),
(0x9609830120c05c1de308363c8c0020,[0x70118053b82b,0x85080d07b848,0x412bcc342c04,0x62385051cad],[]),
(0x9621830123007c17e268c6ce018000,[0x4151406791c9,0x641160679c20,0x411a0af02490,0x22219e582860],[]),
(0x9421830123023c47c668c7ce018000,[0x22241e832460,0x41216067b860,0x20f4096408069],[]),
(0x9609830120c05c4dc708363c8c0020,[0x14e30dac2a4e0,0x1402b9e91b086,0x1ca334a462407],[]),
(0x960182412c02cc55e1694708039220,[0x4180cc503d0e,0x4179868540a0,0x1201b9e26282d,0x20a238c23840d,0x105798625c020],[]),
(0x9601830126026c1de469458c039020,[0x411c1e8710a0,0x400912f32145,0x10523e0258c20],[]),
(0xc80e470640118d0c231638406c50f8,[0x1671398302026,0x16710cce62020,0x226186b4b8e0,0xc33b1c808162,0x47331c148d60],[]),
(0x960582012c02a85e618b070802848d,[0xa81be0602c81,0x1f02a06658081,0x1a4038b050ce9,0x414b10f72c0a,0x91290f7048c],[]),
(0x960582012c02a85e61891708068485,[0x83804c803cae,0x6443c060a8a9,0x16443e01300a2,0x2628d6f20110],[]),
(0x9621830127023c17e468c4cc01c0c0,[0x64141e802c26,0x1041be022802b,0x6443e0259825,0x1309491bdc4,0x10f180222a48b,0x1ca4998d11c01,0x4134120221c3,0x1061412e23423,0xa03ad4c23da3,0x1e82806460969,0x203092a23dd0,0x2241120199f0,0xa27848351909,0x640c1e832c47,0x41480ce7c148,0x8878c0b0c0a2,0x23208af82906,0x64820eb11401,0x1af2a1491858b,0x10199670b482,0x1206290f684ae,0x1c0524ed11981],[0x41ee6b16a4a0e628c41011164026c,0x41ee6b16a4a027314831011684183,0xd28314ea7b204135c102ce304207,0x3dd05a92839483130c10342209484,0x31eb715a320a0a38408498b4ca881,0x2d2d3314e23ca838c41040970ac80]),
(0x90668e023cd03d065e103301863300,[0xe8298416818a,0x1e9591821802e,0xc5431400bda7,0x1073344c024aa,0x41430c54bce0],[]),
(0x960582012442a85e618b070806048d,[0x241a149801e5,0x105341e358480,0x201a1a57ae09,0xf19106508a9],[0x14c38080141d2a62daf7107a84095,0xc8980801314ea62daf7207fc4185,0x528188ea7b20d714c022ce7c4215]),
(0xc10649804f04fe26266f0c01818000,[0x8330609128a0,0x1844994280025,0x14010483725ec],[]),
(0x961182012140b85b66086469180609,[0x1af4840852cac,0xa0339104b44a,0x68141e5004cb,0x1e03110352c49],[0x488808c70346a63cab7247c04095,0x298780801291691bda87188c84191,0x528188ea7b205301cd22ce4c4215]),
(0x960582092c02a85ee1ab0708060085,[0x2f1a14931005,0x120cb04b50e,0x1ca4844069c83],[0x940199f06392409d055b50cc018d,0x162818a34a9cc0bd0d390b08021d,0x110b78d81019276b950288cfc022d,0x1d0b79464009216b950330d04a00d]),
(0x8618e007030c00680c6d0631e670c0,[0x1ae3c041400c5,0x1c60be0752040,0x22634d021c03],[]),
(0x9611822120c0ac5be6883439180220,[0xa610de802430,0x1e3314224810a,0x3815066a44e,0x654b4ce04148],[0xdcb22582535e74160101821801b4,0x254b788a069d8e341032048980235,0x1d0b794641352e540c1030d00a034]),
(0x960782012c42a85e618b070806008e,[0x4f0a4c85100c,0x1af0812a58d85,0x4d61d2e58141,0x18a124ee0b40f],[0x3e0b688014258521cc3728aa44183,0xd4e3140d2202f49c4c5c09f44223,0x1d0b79464009216b950618d044c03]),
(0x8660e0051c0c006601ecc0f661b300,[0x22331ea038ad,0x20f19022401c7,0x83139b07a020,0xa6129ac02c2f],[]),
(0x9619820121c0ac59e6083439181300,[0x4133e0822ca0,0xf20c2262169,0x415910f01867],[0xd467140d21c2912d887c0a24420d,0x1d0b794641352e54181018d004c0c]),
(0x8660e0050ccc00478988f4ce01b300,[0x41325ab7a0a0,0x2241170781a3,0x1f0190413810e],[]),
(0x964182812b023c47e068c5ca01cc00,[0x1041be023002b,0x83815015bc47,0x64141e82ac20,0x64120b07ac20,0xa63ad4c201a3,0x10478c0b140c1,0xe582dcd1b004,0xc6a96673ce9,0x1ca281ac124e1,0xc03ad4c23da3],[0x3e0c69c867256850c41014a34025c,0x3e0b688014258e5148730caa49015])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_57 : OK 16 L17.flatten (d16_1_57.map (fun x => x.1)) := bat_ok (by decide) d16_1_57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_58 : List (ℕ × List ℕ × List ℕ) := [
(0x964182812b023c47e06904c801cf00,[0x1041be023002b,0x10a10d2f81824,0x41441251b804,0x8313e0852c20,0x83440cb09c02,0x1487912218026,0x22821c522403,0x10478c0b140c1,0x10a78d2123846,0x1450398d0a4e2],[0x212b6b1cf540453040321c978024d,0x10683b9900bcc06a84b4949544a05]),
(0x964102812300fc47e468c5ce018000,[0x412190f2a460,0x22240c543860,0x6409a0501c4f],[]),
(0x964182092e02784ae0c98588031809,[0xa443e0258066,0x2f418692a80b,0x1042be023006b,0x2c6a9664bcee,0x2c6a967700c9,0x14c024ed119cf,0x206595a740024,0x1e0218485a4ac,0x245941030d07],[]),
(0x964182212e026c4be0694588019c20,[0x105141e402c23,0xa443e013004b,0x642c0413b90b,0x222a14f1a490,0x1126037b90a,0x1124a870dea,0x838144158107,0x887958b0c0c2,0x480952080de4,0xa81107002c2f,0x2051a0eb11001,0xa4b8cc11da1],[0x21b0185ee32ce053124288a7c4819,0x21b0185e67312052ce42889f84889,0x3dcc80801198ad3ad4849035c8059,0x24462b54371d6c43e01010c28820b,0x300f298e85397069123104f708249,0x41ee6b16a1a504398a1008e6c8458]),
(0x966182012700bc47e468c4cc0180c0,[0x6413e0832c20,0x22220cf82460,0x1e73140c1ad44,0x1ca024ec119a1,0x1ca019ac0a4e2],[]),
(0x8660e0051c0c0066106ccc3600331e,[0x41331ea038ad,0x4133d8a038a7],[]),
(0x8660e0070c0c00461868cc3606168c,[0x1cd1049000d07,0x2712190701af,0x45384cc7a9a0,0x10e141e100ce4],[]),
(0x8660e0070c0c04461848cc2426b2c4,[0xca604a913d60,0x1ec3280249c25,0x4071c2a831e8,0x490a88e301ec,0xa1325ab50d8f,0x18652ce50b409,0x1af020c7188a4],[0x20f078c4e6942c4acc0228f64402b,0x2dd0794873246d608204289184223,0x2d45231a9721e31400609cdb06203]),
(0x8660e0050c4c00469848dc36063284,[0xe440a0d7802e,0x1c113e0400d07,0x5069c880382c,0x18f31d2a038a2],[]),
(0x8660600f0c0c04461848cc2606b685,[0x1ae441e718044,0x15a6035388c,0x110710e21b401,0x1f02204d19c0e,0x14d31447581ec,0x2f1b8a922808,0x14c300ab10527,0x1ae2204f19c10,0x4d01c8863e06,0xac52ce60b409],[0x440194e4331eb541097345c8502a,0x3e0c690a84ac0a70c22398850502c,0x31a941cc520c2a809e05b870c5054,0x358521dc850c2958a0f0186d450c4]),
(0x8cc0c01e18d8008603980501e670c0,[0x4162da6024ea,0x12d140c01a024,0x22024e61ada4,0x16d1180962027],[]),
(0x8780e007c003101c036341770d8c20,[0x20f1106e018a1,0x1c208c8543e00,0x410150e20ded,0x2281180729a5],[]),
(0x8630e0050e0c1051980a3c029190f8,[0x1eb1812251825,0x2095858313806,0xe92a80f1b88c],[]),
(0x8668e0070c0c204398883c05058ee0,[0x834bc41501c6,0x1ee10c8942820,0x1e3481c22a026,0xe9515cf60c06],[0x288b1b12673da7020a114063c4115,0x3dac4154371160824e1118da84125,0x41ea22507334ab7304100d0646304]),
(0x8c60c2060cc430c021f8370981b300,[0x22241e90206c,0xa61218d7ac20,0x1af298225010b],[]),
(0x8630e0250e0c0051980a3c029190f8,[0x12d2ac0320586,0x1cb00c225412c,0x1b000cc262c27],[]),
(0x8238e0050b0c00119809360589c01e,[0x645954903d8d,0xa04bc22221c3,0x14d5920c31c03,0x1eb1a4c020545],[]),
(0x8238e0050b0c00519a093c0191c01e,[0x16f3254410061,0x222a12f699c0,0xe9231ea03865,0x645198b7b520],[]),
(0x8618e1070b0c0009980a350391c01e,[0xc55b44120203,0x41425a672c0f,0x4182d062a5a0,0x10b119b003029,0x1676958482860],[]),
(0x8238e0050b0c00519a093e0181c01e,[0x1a032d0220603,0x1e548041221c3,0x1c6441e0128e1,0x1aa230c70406b,0x18f228a74b860],[]),
(0x8238e0050b0c00599a0b3e0181801e,[0x1af298e440061,0x222a12f681c6,0x645b0cd51c09],[]),
(0x8618e1060f0c00419a0b3d0191801e,[0x6462cad500c9,0x184198ed580a9,0x66ac6c0a490,0x2232170039a5],[]),
(0xc67438180c53cc1a99c0301803300,[0x223214b03ca7,0x410292433c65,0x83144169d6e,0x10a289a00bccb],[0x35ec4b96a39a052040312085401c3]),
(0x8620e007c403001601e2c0f78f8c00,[0x41235e582860,0x222160d7b060],[]),
(0xc8064e0640130d18419c00f2941ec0,[0x68110ec74020,0x8578cca6c1c0,0x415b988010ef,0xc35148e825ed,0x60510226b1f0,0x413ac6073d88,0x1cc11c835c028],[]),
(0x8780e006c203041303c26154cf6009,[0x148605272bd60,0x1eb3a0ce4802a,0x20f194ce20022,0xa95100f6890c,0x1f0194ce20440,0x14c42c893b401],[0x35c5618f0584401a08953cbc04215,0x202a608c37aced039258105484291,0x25c64296c095a081c4323cc106091])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_58 : OK 16 L17.flatten (d16_1_58.map (fun x => x.1)) := bat_ok (by decide) d16_1_58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_59 : List (ℕ × List ℕ × List ℕ) := [
(0xc80c4e0640131518c51c00e6141b89,[0x1633882e63d00,0x1033b98209160,0x16e384432bd00,0x1634082e63ce0,0x74858828e0b,0xca2be0d0900e,0x1cf50ca112cc4,0x8053462331f0,0x6e121ea3848b,0x1883806281169,0x1071ac0c72441,0x342c8273d87,0x1462be0e69020,0x1703858870d25],[0x14026850651d245b8707b07e82245,0x10071a5a80b9905a8c513cdf824a1,0x41ee6b16a4a0e62906208116c6405]),
(0x86a0e006c403001603e2c0f7878c00,[0x412160d7b060,0x22241ee0206d,0x830c0ad0184e],[]),
(0x8258e0070b0c0009980a350391c01e,[0x645a8c92bd80,0x1e9019c120903,0x2241a0d4ac0f,0x16811a0d4b001],[]),
(0xc80c4e0640531918451c00e6049781,[0xc16c1ea48085,0x2220dcf42d4c,0x16440c0173d82,0x8740a0071983,0x435b988010ef,0x2742e0901583,0xc153405225f0,0xe042e0971582,0x874004e8186c,0x8a03e0d1982e,0x1cf508a022cc3],[0x46a8180c111e83b4ab724840028d,0x10272ac6c32440729e86c0a900a0d,0x30cf6c06409d0b280497287cc480d,0x8251a0eb619af481ca810cfc5809,0x18014098520db05a92e79cd90820d]),
(0xc8064e0641130d18451c00b2941ee0,[0x1671206c72420,0x223b1c801163,0x22710e87b00a,0x14f239a611401,0x2262c803bd03,0x1cc1206724161,0x8350022831ed,0x14f710a613401,0x225b988790e0,0x683b02281169,0x18742e0910c01],[0x30d06bd2e520e520c4102ca440247,0x41e01358a385c32212532cebc0255,0x20aa4ace2640c46b9e100cbc80a07,0xdc23a9262bd6d432010109984407,0x30c02a0640bced72e09128ab84415,0x29ac09d6e23ca9322001891185405,0x35e540041740c349d845a91288245]),
(0x8780e004c303001383623134ede100,[0x1ed110c302425,0x4168ca433e00,0x802b50a0a582,0x8610c0f6a430,0x1003b1ea5952e],[]),
(0x8780e00ec203001303c26154cf6009,[0x14c4052b034e5,0xc51b9b078022,0x14c4242b234e0,0x12152c0d41987,0x1a85300121569,0x56906263e0a,0xe852de00b92c],[0x102e5a04f49c66629a5040a5c1215,0x41e87358522d47018620a47f81a11]),
(0xc81849864001f061c87b04c1800cde,[0xa65910e19c0c,0x413a90f835c0,0xc522cee0206c,0x10a11da173e00,0x1673388343ca0,0x6432cee63ca0,0x417a907041cd],[]),
(0xc8064e0601130d18451c0072941ee0,[0x8b139880242f,0xeb131c802423,0x443a060a922,0x41701ea38c88,0x80430d013521,0x85535c6025f0,0x6e13ceb51420,0x600ad4f3944c],[0x31a521d6a4bd10309c100c430208b]),
(0xc8304b064051e04340de01830315a9,[0x1481be01701a2,0x1a38082853d20,0x188484c78156d,0x6d404507a920,0x4140db07292f,0x10a1b5cf08050,0x10904167104c3,0xe6601644b8b0,0x263b10904165,0x8570167530cf,0x20d4844362900,0x8572d40331e7],[]),
(0xc8184b064411b041c07e00c381c0de,[0x8b38c0533d8e,0x643b1c02a8cb,0xa63b06482969,0x642ad4f3b80c,0xeb218ac72460,0x643ac0573d86,0x1409b07292f,0x41435cf82809,0x1b0480222a90c,0xc561c6482c09,0x1633910e2bccc],[0x20e0125cf341a1215835a81940165,0x2500794c15888e828e36347180525,0x29a67b10149d6e8148310078c05e0,0x820790ed5b0ce828a34a07040925,0x106281d2d5b14e784054187680d21,0x31504bd6d71cc5204031205d024e0,0x10208098d31d6e78d2a2a06f88065,0x8207912d31d0e830ab1a86788825]),
(0xc8304b064051e04340de01822315a9,[0x187598292c004,0x8e320ab03ce2,0x14813e0d70064,0x28481a33be0b,0x1643150e03cec,0xab3902033d8e,0x1603948e63cc1,0x6d8082a4bc08,0x1870182922e05,0x62435cf4a810,0x961db05a026,0xa022d4f605c7,0x14813e03701a4,0x20d1a54143002,0xd1a9307b041,0x8572d40331e7],[0x10272ac6c341227a1c06a8a9005a4,0x10272ac6c340497a1c06a8a8805c4,0x25c112d8641d4f68203214a7c10aa,0x54b3b80c124d0291e81b4c4815a0,0x30c26a9241c1077840e59482020e4,0x25cd120b07914b0b0c019c7cc24a4,0x25cd120b07916a0b0c019c7d824c4,0x14c8625ee52c83104ed0407a84584,0x4b07b00410da63ad484b8fec5488,0x48028dee5a92811dac3407c05580,0xd0610089740ad79c2c5a8ba880aa,0xd0d5b8c5028e26053079056880e8,0x4cd5b883028a9620f0788534a0e0]),
(0xc8064b0641118c4c429e0030ec50f8,[0x1663b92811001,0x1b04958322808,0x85435cf82809,0x413ac6033d8e,0xe662e0912001,0x17031c8863921,0x16671c8812401,0x1709677b0ca,0xe432e0973101,0x4159de030dcc,0x2261d403386b,0x4172d40331e7,0xab3202e4bce4,0x850214f4b5d0,0x2016254d31067,0x1092416669c05,0xad241ea48c08,0x10172ca43a5e6,0x63ae091218e,0xd50c85625f0,0xc03ae091110c,0xc059c88625c2,0x2472145341eb,0x1482be0d70c81,0xc059c88141cc,0x1a58106a4bc08,0x4795686a5ca,0xd80d0553d2c,0xc059c8974102,0x128810e62ac0d,0x1603384143ce4,0x73302248d70,0x12a68c8f604b0,0x14968c850c1ec,0x2823a0659caf,0x1482be03205ae,0x29830861ada7,0x29831066ace3],[0x44c6b883400e58292b33d0680155,0x41ee4b4e450c225810c3145680529,0x30d06bd23510e82ac41038a540d28,0x18e80355023cab125c160c7cc1921,0x18e80355023cab125c160c7d81d01,0x1067689ee5a9282b0c1040ad01d08,0x214f2b9893104d38e0102c9741d20,0x21a5789cb386005312620ca902039,0x25cd120b07914b018e160c7cc20b1,0x25cd120b07914b018e160c7d820d1,0xe0e3bc492198d2a14102c97420f0,0x41e941066005ae2a96c11cf405409,0x292e830e3020856844b33d0685481,0x29642a5a60806e441ec11cf408055,0x10d5b8241a8e24c1ec31456880e1,0x3e01125aa02d851a08e31cec88229,0x31225160b09dc07a1a620ca909821,0x30c229d2e52de869061040ad0a0d0,0x2c4f2c0e3229286b0c1038a54a0e0]),
(0xc8064e0641130d18451440b2941ee0,[0x415b1c8190e0,0xeb1206c0242e,0x413b1c819160,0x1e8538222ac86,0x1ea710a613401,0x225b988790e0,0x41720043b14b,0x10f708ca58081,0x10361c2248170,0x548ccd3be0b,0xa23e0d114c1,0x4b3840343d8e,0x413ad4e1bd0c],[0x11275c0662a84d7b9810208880da0,0x1d4f639633148d8090102463824e0,0x396068d040c0e5619e9128a948889]),
(0xc8064e0641130d18459c00b6160fc0,[0x1c31114f41820,0x14323e0d100c1,0x227b8640214b,0x1020b1c718164,0x2223d8052c6e,0x837b9a612541,0x2410dca619e8,0x60610416a910,0x8353441331f0,0x4123d0c52c6e,0x1441be06139a1],[]),
(0xc8064e0641130d18419c00b2941ec0,[0x1c3128e079424,0x8050c226b1f0,0x2223d8052c6e,0x18e11c835a428,0x871206c0402e,0x415b988790e0,0x16470022331e8,0x1003b1c148970],[0x31ae83d6a49d04308a100c41c080f,0x10071a5a80b9905a9e6288df8180d,0x8c34b90f534e45b0a1040214580c,0x2d4941c65231af3020e088d90820d,0x44e7c10352587581a42985f4880d]),
(0xc80c4e0e40031518453c00e6141b81,[0x22190e8531c0,0x683b98209160,0x220daf62d48,0x18e40d2712c24,0xe85b1c300449,0x1031398700564,0x2b41c091958e],[0x315023d6d708262812838c514208d,0x29ac09d6e23ca93200314111820a9])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_59 : OK 16 L17.flatten (d16_1_59.map (fun x => x.1)) := bat_ok (by decide) d16_1_59 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_60 : List (ℕ × List ℕ × List ℕ) := [
(0xc8c048e640017041c278c60c01cc1e,[0x642a18902e0e,0x645b987014c8,0x642b10902e07,0x16520c0743989,0x10c4c1602b483,0x645b1c7494c0],[0x30c021d2e52c620a1e56c0c0c2095,0x315033d6d711283840311452c209c]),
(0x8708e006c2030013836231356bc020,[0x22798ae04064,0x22694d003883,0x203139a00acc5,0x41794c3035c4,0x41814c473da0,0x1c4304103944f],[]),
(0xc8064e2641130d18459c00b6140fc0,[0x41190e853980,0x2261c880386b,0x1020b1cb180e4,0xe812c6c72420,0x10c10d6702424,0x3640444a90d,0xe41a04183980,0x225b988790e0],[0x8261a4ab5389041c0c6bcfb000ad,0x41ee6b16a4a0e629061009170020f]),
(0xf07b08060c13c1f8982c4c7980000,[0xca594227012d,0x417912639403,0x1e530a0448061,0x16a424016144d],[]),
(0xc8184b865010f041c87b00c9800cde,[0xa622cec0246e,0xc53b1c482c69,0xe84c022301a5,0x4d8040853d27,0x1853988382c09,0x532e0972184,0xa65b10924003,0xcc3940922e03,0x6472d40331e5],[0x31106bd2b03943114873049e00155,0x20c4184a03c1ec535624b8c108055]),
(0xc8c048e64411b041c278c60a01cc1e,[0x8359d2071586,0x20d1254503028,0x4d8040a4bca8,0x1054c022201a3,0x64031c62acf0,0x2050304d1a544,0x16621d0e03c6c,0x10a03e02305ae,0x22535cf82005,0x41435cf82809,0xb0481a222823],[0x28c22846d03e0961d045b884480a5,0x10ab524d07b9ac384031204d0a08c]),
(0xc80a4e0640131918451c10e6141b89,[0xe86082b83860,0x6b704477b100,0x6b3882e03d0c,0x1075b0020c069,0x1036082703964,0x2272ce87b060,0x1cc3a06209160,0x1ee500622ac86,0x411b98b79d04],[0x18014098520db05a9c93bcd902065,0x41e941d83139aa200a132cdd820a5,0x1001419c3131ab83ca93a8dd820e1,0x2d4941c65231af301c1140d9024a1]),
(0xc80a4e0640131918451810e6149b81,[0x16313988784e0,0x1cc5a043090e0,0x2a79864281cd,0x483b1c301170,0x1641882e021ec,0xe7a96331c45],[0x35cf4c16c51cc520c41020520208d,0x35e540041740c349c8b53112820a9]),
(0xc980481e41128d1c43103c031c10e6,[0xc75b868129e1,0xe6720225016f,0x16811cce63c20,0x4b40406625c7,0xc0239227ac25,0xaa7906d3400e,0x6053507831e5,0xe8701625302f,0x201198b22510,0x4132e0973008,0x1800ae0938c48,0x4142c0c724e6,0x2262e0939808,0x9002545119a1,0x1003ac227b983],[0x112f138a01996a831a740439022a1,0x2cec4a8c3115ae23e010205084520,0x10a38392b531af3204101cd6c4530,0x3c6e411a0330e92a961140db882a1]),
(0xc98048c64052e11340d18c00b305a9,[0x16821cce63ca0,0xc742d4f285c4,0x10e218eb13ca0,0xe642d4f281c4,0x14f708e01b506,0x312930704cf,0x10b29cce03c8c,0x6a7882d3400e,0x20834ac51d23,0x42a50660970,0xc0490622ba0b,0x1653902c72408,0x6708a454103,0xa442c0c724e6,0x14913e03705a6],[0x10af138e01a56a3220c68437822b0,0x1c096a843315f0091c862c9b42434,0x18072a4507b5c41b10b504db02524,0x10a08392b531af188c809cd5c4524,0x296183983115af4988801ce5080aa,0x3c2e411a030ce9608aa5c0ddc82b0]),
(0x906696023cc43e0678033301863300,[0x22321ec3a4a0,0x1820a1e6380a9,0xc51316f38028,0x181408c54bce0,0xe82b00d128c1],[]),
(0x9301810907093126700314b7980886,[0x2b240022b4e6,0x303348b708a0,0x1900b4ab100ce],[0x1c65320097a9cb23581808ef49403]),
(0xc8304b064053814340d601830315a9,[0x10d0a9300086f,0x14f708a043483,0x100808e653923,0x411a9307b50e,0x411b50a041e9,0xa85b82f3a806,0xe66016583889,0x62021b07a92e,0x8498625ba07,0x1834ec51523,0xeb3152c70404],[0x10a37a5410416e4184d61c6e04185,0x8cb6b08a404af480f070c2904581,0x2d417b1c8040ed31483124d5482c1]),
(0xc8064b064113814c43160030ec50f8,[0xeb1186c72420,0xc33ae090a182,0xc33b02248170,0x1ea700a413501,0x1623840373d86,0xc361c2248170,0xa4521b07240f,0xe032c224b1c8,0xa44014f4b5d0,0xaa780886c1c3,0x85029307350f,0x411ad4f63807,0xc7601624b830],[0x218a725e712ca469861040b244514,0xc4725481956f3b6011309188245,0x6c728a44b4cf5a20111c2848845]),
(0x880e4e0641130d18451c00b6940ee0,[0x6e7a96230025,0x415b988010ef,0x64500416b1e6,0x413b1c819160,0x1c30bceb51446,0x1cc11c805c028,0x14e23e0611401],[]),
(0x880a4e0640531918451c00e6341b89,[0x1021b1c724160,0x20f2280e3144d,0x1633882043d8e,0x18e3890381160,0x372d4f38448,0x1f0510ad100ce,0x1671a02c72402,0x1c053c4332c85,0x1a6029252402f],[0x194f6c0eb70c452010960482ca052,0x390111167315b01814c4bc814a062,0x87063ce45250d72ca60805dca08a,0x194f6c0eb708252010960c808a0d0,0x194f6c0eb708242810960c80ca0e0,0x18f4c0ce51d6520c22434520a242]),
(0x880e4e0641130d18451c00b2941ee0,[0x413b1c801163,0x225b988010ef,0x415b1c8190e0,0x1674092c08c0e,0x14403e06139a1,0x415b988190ef,0xeb1206c72420,0x4b3840343d8e,0x1cc0a0045c047,0xef0a9633144e],[0x35cf4c16c51cc520c41020554208b,0xc0c6b8ea4acc283d0520506820e1,0x2dd06bce65212520c41030a442243,0x41e01358a385c32212532ce682251,0x41e0130a9705a33208a59c82c2451,0x1ccc42d4f711226c06101508c2470,0x104c5400129d697b8666a0fec24a1,0x29823c1694148f30da1038f9824e0,0x11c23a9262bd6d4320100c9986403,0x30c02a0640bced72e09128aa06411,0x106732c222a9907240f434b146421,0x41ee6b16a4a0e629062081180a051,0x352111187340af181cb428738a0c1,0x2825400cf7404349d8b235128a241]),
(0xc98048c64052e11340b18c00d305a9,[0x10b21cce03cac,0xc7720857816a,0x165410063a5cc,0x10b29cce03c8c,0xc495a121e0b,0x1437882d74006,0x20834ac51d23,0x6708a47a563,0xe672d4f20105,0x8542c063a5cc,0x102719435c1e4,0xc0189ee4ad50,0xe62a16e53c81,0xe82816e63c81,0x153507831e3,0x80499851220b,0x6225c228d70,0x1c859cc57a880,0x20b2198572502],[0x41ee6b16a4a0e62906208117400b5,0x10071a5a8098a2639707a8df80534,0x1c096a843315f02050e5b09b420b4,0x10af1392019d6a3220c68437c22a8,0x24103b885409ac08dea59838422b0,0x10a26a8201a1f03a5c662ca182434,0x140968c4b721f038486628c184522,0x50e83c4969cc058d8551067480b1,0x296383988215af4984101ce5882a8,0x296383988215af3244101ce5c82b0]),
(0xc81843864012c141c87304c9800cde,[0x6471d65530c0,0x8361d66038ad,0xa662ce44b860,0x835b98579cc0,0xef728221b504,0x1ae3a82223e03,0xa05b10624123,0xc50310922e03,0xa602e0923103],[0x8cb6b08a404657a4078382902055,0x1c8f3412c415431040d5b8b302071])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_60 : OK 16 L17.flatten (d16_1_60.map (fun x => x.1)) := bat_ok (by decide) d16_1_60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_61 : List (ℕ × List ℕ × List ℕ) := [
(0xc980481e01128d1c42903c431c10f8,[0x224398b024e6,0x223b1cb02503,0x1cb118e84bc20,0x480ac6c300ee,0x14503e0d71066,0x2811cce1a96c],[0x18072a4507b5c45a023628db020b1]),
(0x889849865010f041c07b00c9980cde,[0x1cc312001a8ab,0x1c944166100a1,0xc55b10924003,0x835b1e72a806,0x8372d4f31c05,0x22435cf4a810,0xa662e091a004,0x206a9107b847,0x226c1ea43809,0x226a9103b80f,0x226be083b80a,0xa60392824163,0x8362d472bc06,0x416a14f4b810],[0x41ee6b16a4a0e6290620811782015,0x41ee6b16a4a0e62906100917c2017,0x4cd5b883028454b10783c5342095,0x1c011116e4a0ca615a383c7f82215,0x40ec1396a425e530c8d0051782415,0x2c4f2c0e3229c94040d618a542491,0xd4d5b8811180c4152783c5346015,0xd4f2c0eb708810250d618a546405,0x41ee6b16a4a0e520c410191846480,0x2565329af44083104076390ac6481,0x10ab524d07b9010358311c4d06484,0x41cb524c4415ed6040311c4d06490,0x390111167301256a98383c7f8a015,0xa0d538677ad84414c10244e0a214]),
(0xc8184b865012c141c87300c9800cde,[0xc561d644b870,0xc522cec0246e,0x18629d6448070,0x1070402232545,0x20409ea835c9,0x72314d34065,0xa0598644b988,0x532e092218e,0x22021b07a92e,0xa65b10924003,0x220293079d0e,0x18019d65224cd,0x123615b0304eb,0x1ea700221b504,0x14073c4123503,0x65312077298b],[]),
(0xc8224b064013814340d601830315a9,[0x1673398540480,0x10d50c01125f0,0x16523987784c0,0x417a1a372540,0x30025433a1ac],[]),
(0x9301810907093126f02304a7980885,[0x161818e468065,0x130304036a8ae,0x832ac3079cc0,0xe41a96f08810,0x8139ea6a4ec,0x20724ea68d06,0x20f3900b51443,0x1e1180ea2a089,0x5599e36248d],[0xc4b33d27411a55380c804da8a025,0x32007a064518a20b5cb49cf0ca029]),
(0xc8284b0640138141c0744183019cf8,[0x1673398540c80,0x1a810403825ea,0xab3906073d86,0x86396007298b],[0xc472548195eb089876c091820c5,0x315033d6d7248341c4101458024c4]),
(0xc8a0486640127149c070c60c01cc1e,[0xab220ee4bc60,0x8b38c0c724c5,0x1cb291e719808,0x643ac0c724c5],[]),
(0xc98048e64412b111c270cc0271c01e,[0x10b21cce03c6c,0xc7438647816a,0x6432e0973008,0x83331cb81d09,0x58348c11d2a,0x83601672b910,0x416a930018af,0x643acac4240e,0xc58254220403,0x8b40c06625c7,0x643b1cb02505,0x205484021a9a4,0xa08348c11d21,0x10e59cc37a880],[0x21ea5a5ae618a43c00310516c0525,0x56041983134a7525c483ce3c80a5,0x3dc6494e25350c58c8104099882a4]),
(0x880e4e0641130d18451440b6940ee0,[0x225b1c8010e3,0xeb1206c0242e,0x22221ee02d4c,0x413b1c801163,0x415b988010ef,0xe05b0a914068,0x8a03e06139a1,0xc02c1ee4914d,0x2e129672150f,0x1670a06c2a44e,0x1674092c08c0e,0x1a60148a1be09],[0x41e00b0a970da23208a59c8082451,0x30c00a0ad1bce272e09228b706411,0x106732c022a9907242f434a246421]),
(0xc80c4e0642131918461c0062341789,[0x283ae091818e,0x16811c8c72460,0x18b19c8802441,0x1c410cca401eb,0x6b131c720500,0x1013b1c348170,0x1cc4850438e0b],[]),
(0xc80c4e064213191846141062341789,[0x10f191c259940,0x10258c0e228ec,0x163139870050f,0x16c19c8802441,0x881016c3246a,0xca03e0d710a2,0x4322d4f63808,0x10200cca611c7],[0x82b18186391504b9a57a0a08028e,0x1daf53841331688012321470804aa,0x41e01358a3b8241a4a65a0ebc05a8,0x4006205221b4ab41dcc53cf74828c,0x34ce83d840a4655004b41c6cc888c]),
(0x9303810107093526702304a7980885,[0x413bdc803144,0x20f20c4a580e5,0x1e1028a339128,0x16480c472bc06,0x201200ea33865,0x61791253980a,0x403c10e2354b,0x1a03320b488ae,0x18323cc53a561,0x1470086443e0e],[0x392469c6a33d7060820414ba8401d,0x1c65320097a9cb23581140ef44305,0x11ee395630a4503200c534f6c4819,0x118d5410f08d6e498e201486448c1]),
(0xc80c4e0642131918423c0062341789,[0x16811c8c72460,0x66791c252160,0x10b19c8c0244e,0x15146e81ded,0x6511c26a1f0,0x4b40c043bd8e,0xe44304380169,0x14f039a511823,0x4342c0e23cec,0x7431c348450],[0x1daf53841331688012329070802aa,0x20ce4a9b07b0011ac8511ca08442a,0x2dc02a0640a5e66c0e2628a044528,0x192e7c10a6948010d6c09c71c80aa,0xc4722590784ab401cd518dd482a8]),
(0xc98048c64042e11344d18c00d305a9,[0xab3902c0250e,0x812b0e848170,0x1654102c724e0,0x14f70062434c7,0x10b29c0123d8e,0x35082d325f0,0x6808a453923,0x60119b07254f,0xaf7206a584c7,0x2e7a96731503,0x43019b07a92e,0x1535071b1f0,0x14073c43434c7,0x1072ac0e0bc8c,0x4302930719af,0x2e7a0c33954b,0x143780466c1c1,0x2462e0538128,0x92416c334a2,0xa44016c324ee,0x1282c16c31023,0x812b0d05a127,0x10772d4f20405,0xac59028040e9],[0x3049194c76c00822c2f728c484485,0x2dc03246409c4c43cad828a085501,0x18a70823320eb4bda58107dc8251,0x18a70823320eb4bda58107d48291,0x6c708243a90d5bd268142b88851,0x6c708243a90d5bd268142ac8891]),
(0xc98048c64042e11344d18c00d281a9,[0x22199af48150,0x1c133ca852c03,0xc0808a453923,0x14313e0d3040e,0xcd50443825e0,0xc595a944027,0x16021d2c734a8,0xf71c625b548,0xcd1c1e248141,0xe142d4f2b5cc,0xac22e0938408,0x742d4f2b5cc],[0x2d904bcc3534ee29041020ba402b1,0x44079cc9428905b86d6146584125,0x4ce83c476b1601a54541070480b1,0x10277a4ab5359003902198d288231,0x396a08d2d801e411cac320a1082a1]),
(0x9303810107493126700304a7888c84,[0x437a96704081,0x64594e678201,0x26216f69c2e],[0xe9105882406f5356e3149d0440b]),
(0xc98048c64042e11344d18c00b305a9,[0x14233e034340e,0x1653902c72408,0x1ea708e01b506,0xa442cc03a5cc,0xc0ae09391a5,0x1cd784435a547,0x1013b4ac7c16a,0x10e301ea21c45,0x35082d825e6,0xe042d4f285cc,0x1437882d3400e,0x18522e0940407,0x43019b07292f,0x6a03e0d3082e,0x62329307340f,0x16c380a40a50d,0x166708a47a503,0x18b29d2143404,0x1c64004f28d44,0xc0708a41c10a,0x41199b07254f,0x14978cc26c1c1,0x1ee020663a84b,0x20b395a142584,0x1a56102944167,0x1834ac19d2a,0x1e57296730503,0x96c16c19022,0xac0102942e07,0x1ea70043434c7,0x144414463c1cc,0x4742d4f235cc,0x814b06d59e05,0x1c0321ea29c44,0x83b8857996a,0xe7a0c259147,0xe00ad4f621a5,0x103339ea21c45,0xc595a1240e8,0x142799a374008,0xab01d2c4048e,0x18022e09434a7,0x1002396713ca6],[0x44c21903801ed2adc7524d5c150a,0xc0d404b079dc43304b524d701a82,0x140f7404121c6a4a1ac32ca7c1ac0,0x19072358973d43082022aca7c2134,0xc04805863adaf2a8497207c82251,0x3dc750a051b40c59026424d702415,0x41e4184a972d40634463a07c8250a,0x2987789664348e800251a4d702514,0x358680d4849d6f088802b86984125,0x1dab708cc1900a4bc258207c85482,0x2960838e5231af188c80a4d5c5502,0x1067334222bc0862a0972ca7c6405,0x41e0538680b04b3b4c5224d5c8231,0x11ac098a75016243dc3824d5c8251,0x394b38925811ed3002c1a07c882b0,0x394f2c12c31d0010da122ca7c888a,0x208d184cb51d802b8507a4d708a82,0x144749001819eb4306a6b86989848])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_61 : OK 16 L17.flatten (d16_1_61.map (fun x => x.1)) := bat_ok (by decide) d16_1_61 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_62 : List (ℕ × List ℕ × List ℕ) := [
(0x9303810107493126700114a7980c84,[0x2b23c021b0e5,0x2a3bc0312488,0x160088ad7c187,0x832ac1009ccf],[]),
(0x89a048664412b111c070cc0071c31e,[0x8b40c06625c7,0x4a0be0e280cd,0x16821cce63c60,0x4a7840d340ae,0x8343980340eb,0x10e32d4f21c03,0xa053507131e1,0x227a80d740a6,0x41540ad3240e,0x8362e0939808,0x8342c0c324ee,0x645998974008],[]),
(0xc98048660402b111c470cd0071c31e,[0x4a0be05301ae,0x22534ce2a5f0,0x416c1ea498a0,0x1ae780223a54b,0xeb431e51b404,0x227a9266c1c5,0x32250e82ccc,0x834398b024e6,0x16a2bc223b9a8,0x1420be0d700a6,0x640250b83986,0xb3b0642a50d,0x32398b324e8,0x819cce63c8b,0xeb601046b865],[0x41ec4a1aa7148059cc31049542245,0x192223dcd58d902840a41c53c6441,0x31502bce819962204096b85446481]),
(0xc98048c64052e01340d38c00d281a9,[0x2280c0653d2d,0x16821cce63ca0,0x1862848b02510,0xe6591ee28900,0x1c14194f58c05,0xa442c0c324ee,0x4068cef4b950,0x107039847acaa,0x276010b6bcaa,0x8562e0939808,0x128804851ad86],[0x41ea4b9a34300b398a40889e00531,0x25cc180b07b4245a84732082c44a1,0x10286806b725f011cac328a104521,0x4cb500476b1cf1a60541071080b1]),
(0xc98048c64042e11344b18c00d301a9,[0x221b4cf48150,0x2e518e8015e3,0x20535071b1f0,0x1a680d8153d22,0x1c042d4f288e4,0x802ae093898e,0x401b5cf4ad50,0x1a68044303d2a,0x2280c0a4bda6,0x8542cc03a5cc,0xb21d2c434ae,0x1e07296713503],[0x3dc750a051b40c22cc14a0d7000b5,0x2d904bcc3534ee29041020ba002b1,0x31a009dc9410a232c707a86644125,0x50e83c4969cc058d8551067880b1,0x18677a44b5359003904284d348231,0x150c71cc953d6d10483040bb882a1]),
(0xc980481e01028d1c46903c431c00f8,[0x414398b324e0,0xcd2c1ea20069,0x18010d303b428,0x83386f11d41,0x22431cb024e3],[]),
(0xc8604e064093c10641941300a5168d,[0xab3398778500,0x1e872966208a3,0x10f32965101c4,0x1c64148a3bc0b,0x2019da973205,0x353e0d70485,0xab3982073d88,0x209034e123062,0x1e83384458145,0x1c07948a59861,0x161db028d2b,0x1c559de140c06,0x1c503ce152c66,0x8c488eb69910,0x104b4e110d84],[0x25af6384141ccb1aa0021467c20e8,0x41e93118a3b9a3104a05a0f5421c8,0x1daf53841331634a20021471424a8,0x41e91858a3b9a6290405a0e642588,0x156a131a301d264120f7048e425c0,0x288c184e9438ad309f002cdb482d0,0x34ce83d840a46b1154041c6c888d0,0x612258a119a57220f3ace888a90,0x38f0400814984b2b46c53d130a0c8,0x2071a4c17958e6a16a208dbca2c0]),
(0xc8604e064093c10640bc0300a5168d,[0x8c124cb69d10,0x10b31c4c72405,0xa7039881acc1,0x2038d8973605,0x16831c80625c5,0x104844d3a983,0x60504ae81ded,0x241b5cf80149,0xa473d0b500c3,0x14b790ae69862,0x1003b166488b0,0xa7701060b163,0x10c59c492c006,0xcb2810c788ee,0x807886d3254b,0x6a0be0d71005,0x667148f3a968,0xae380cb1bd01,0x18801c4932e05,0x12a1be0d70824,0xe7946131d4b],[0x41e941c660b9a2628a0590dd0218c,0x1daf53841331634a20029071822a8,0x3e01118e3030ad72d04524dc8250c,0x296030ce52384d641017a4d4c450c,0x41a5409ee1a560204ec3285b480aa,0x41e42b86609da26216a024dc4a08c,0x2022195cb51ccd640807a4dfca288]),
(0xc8604e064093c006c1941301a53685,[0x14b2990c708ef,0x1c559de140c06,0x1883ae0928806,0x14b3144c7010f,0xea4160070d86,0x1411be04281ae,0x1683992c2880e,0x1672a020325cc,0x180488e869970,0x830b5cf82809,0xa03b9660bd03,0x20d491821a801,0x10061c492ae06,0x1c0784cb19ca4,0x140608a683d0d,0x2a1be0d2808e],[0x2dd013ce6525052342060c8301a14,0x240c820ae5b48730c4153c9541a30,0x403111063c16563d4d4b871c228a,0x19d06bc202ad42424871b02f022a2,0x8281b0ae518876c1205bc95422a8,0x10ef4c0201a1425b4ce2b02f04a30,0x29a478d064b165808203b871c5a10,0x201124c77b0ae68d64428ec88294,0x2dd02bce652503134806048348a14,0x100f6c0e6609034956e504834a284,0x40f6c0e6611054896e50c830a288]),
(0xc980483e41028d1c46903c031c00f8,[0x413ac6c0250e,0x2240d6c324e0,0x1a62c1ea48083,0x224b0c35a200,0x1636002768909,0xa402930719af,0x166700412250f],[0x1067334222bc084c16c538a7c00b5,0x2d904bcc3534ee104042a0ba802a5,0x2d437b0c8238b01040d3a4d848225]),
(0xc8604e0640938506c19c03018532c4,[0x1663942e63d00,0x14303e04705a5,0x10b31c412a40e,0xa6039887acea,0x10c02e0929c46,0x107031c582cc9,0x10c3ae0928806,0x180d0753924],[0x30d06bd2e51d031148102cbfc02a3,0x8cb6b08a415e901e0e08c2944503,0x4ce83c4768d2c5a8a801070080a3,0x212b6354411e06015ee08c2888223]),
(0xc90848c64002e111c4714c007380f8,[0x14333c41035c8,0x1052398b30ce0,0x1683b98578c80,0x6e33ca812c01,0xab231c800ce9],[0x18a70823320eb7a48d2c07dc2035,0x31503bd6d725022906101858420b4]),
(0xc8604e0640928506c19c030185b2c4,[0x2d1293078c80,0x620c1e403549,0x3535c521df0,0xa6039887acea,0x74b06d59608,0x1409c682969,0xd80d872152a,0x1ea1802e2988d,0x1401be04285ae,0x811a9307880e,0x62534240260f,0xe05952c3350e,0x10760165838c9],[0x30d06bd2e51d031148102cc0002a3,0x3584185463b90b289f0024788410b,0x102f2c06b708e943586028bec4503,0x4ce83c4768d2c5a8a801071480a3,0x198a08ced809207956e220a048223,0x1807525907846d72085588d688283]),
(0xc8604e0640924506c19c030185b684,[0x2d1292478e00,0xe2624cb68110,0x1ee0a96521803,0x14f70cc00b4a4,0x2d191307880a,0x2d8086463d49,0x107031c682ca9,0x1683992c2880e],[0x250668d602a82e391f0608698410b,0x102f2c06b708e943586028bf04503,0x2001799cb51cac69062824d408283]),
(0xc80c4e0e42131918423c0066141789,[0x10b11c8c72460,0x18819c8b0a440,0x68131c720560,0x8e1ad42419e0,0xa7b9a5184c2,0xe85b1c348440,0x10009d2c1ae0e,0x4342c0e23cec,0x8e10ccf4014b,0x1300350c31025,0x16819c8c0244e,0x83b1c34844b,0x107004434b1d0,0x6272d4f39008],[0xd0b480c1131502b9a77909e0028e,0x20ce4a9b07b0011ac85388a0804aa,0x30c02a06409dee6c12252cab805a8,0x30c029d2e521e46c0620acc100a0e,0x3049194c7691617b810520c481c0c,0x1dc01a4a20b54f5b1048184e84d08,0x186050507489af2920b7301a4540c,0x3c47415cb52420219ac1c0f7480aa,0x2170608834a8206bca77190fc828a,0x192e7c10a694831056c01c6f0888a]),
(0xc806462642130d18469c0076140ee0,[0x28131c700d64,0x876202282c69,0x1624040e23cec,0xe44304b48030,0x480b1c758064,0x20139877ac6a,0x2242c67601c4],[]),
(0xc8a048664002b019c471cc0271801e,[0x6472cc542407,0x22328af035d0,0x1cd2bc413a80b,0xeb220ae03c6c,0x645a0ae498ec],[0x2d273154d7410478c410304b4203c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_62 : OK 16 L17.flatten (d16_1_62.map (fun x => x.1)) := bat_ok (by decide) d16_1_62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_63 : List (ℕ × List ℕ × List ℕ) := [
(0xc8a048664012b019c073cc0271801e,[0x64320ae01d70,0x6b2150e018e9,0x16e218e803c65,0x6441cce61560,0x1643a0ae61860],[]),
(0xc8604e0640d3c106419c030185b2c6,[0x22624cb68110,0x226c1ea4808c,0x1065b1c7100a1,0x418350c50124,0x18b32007124a1,0x1b0225411b040,0x10b331c5100e1,0x10b619212b840,0x41811885192d,0x41621b03292b,0x10b6192238025,0x418350c2192a,0xcb431c50bce2],[0x34ef74085121235198102cae04423]),
(0xc8064b0641038d4c529608300c50f8,[0x413a16e1bcc0,0x4132d0e63ce0,0x832c1ea68109,0x6e408aa381e1,0x1683088e0bc07,0x14523e0d70c08,0x1011386a315e7,0x850c2281de5],[0x44e7c1035018959da429868080c5,0x218a7244d82ca43986f0049dc8285]),
(0xc8604e0640d3c106419c0300a5168c,[0x628102a03da9,0x4559820629e8,0x180d875152d,0x283ae0c2892e,0x498002c42da4,0x8168c500292f,0x107031c64acb0,0x10161c5058125,0x14303e0d70485,0xeb0152c70506],[0x409129e3690c53b90c5c0ad84503,0x25c1110b07ad4d60ce60208104c03,0x358918141138cb411f029c6d45103,0x404115c63a90b4b1f068c7905803]),
(0xc8604e0640d3c106419c0300a1b28c,[0xe2424cb20190,0x24508707a5a0,0x26060d3292b,0x6a03e0d2848e,0x13001188188ed,0x1680192c708e5,0x24848d63e0b,0x432292d7860e,0xe8031c54acd0],[0x30c26a9241a0ef081cb2c08200a23,0x40f1412b71487331a3428ad44503,0x3e01111673152a70dac0207885103,0x1005405a3138c7629f05a4d188223,0x2e7c18269cc9415635106148823]),
(0xc8604e0600d3c106419c0310a5328c,[0x475b001440c9,0x1662a02c008ee,0x10b331c7024a2,0x1653980143d8e,0xab3980e0bd0c,0x1013b0cb808a0,0x1c17986501d4b,0x14303e0d2848e,0xc53ac0e63d01,0x18b3a026488a0,0xe8031c64acb0,0x1cd51023825e2],[0x1ccb181b07a98522441720acc4423]),
(0xc8604e060053c106419c0310a5328d,[0xe2424ce8016c,0x1672b1c8024c1,0x10b331c7024a2,0x20e0254438868,0x10b33987124a0,0x18e59c4928106,0x2050cc581ded,0x283b99058925],[0x31a02216a4bce62c04370440c24a2,0x1ccd180a20b1445c12e7a08446422,0x403110aa6c10c5bce67247286502]),
(0xc80c4e0e42031518463c0066141b89,[0x10b11c8c72460,0x18819c8b0a440,0x818018830d2a,0x18b110e86a460,0x10c38d3059022,0x60139875056f,0x6b4080e23cec,0x20815073392a,0x1001ac27125cc,0xc02a930785ae,0x1075b1c348440,0x43011cf42d4c,0x2591c36a90f,0xc502930785ae,0x6242c0e23cec,0xb110ec7a46d,0x6272d4f41007,0x16a1888c7350f],[0x90c194e982c8d7002f32913800ad,0x30c02212e51de56c0620acac0028d,0xd0b800c1131492b9a77909b0028e,0x11a1039f0599096086a29d17402ac,0x29ac09d6e215e64c00312111805a8,0x30c021d2e521e56c0620acc0c0a0e,0x3140684e8189e92c16671057c0d88,0x186050507489af291706381a4442c,0x41ee6b16a4a0e6290620811888289,0x1d0a5b0b003923104cd23cec0828a,0x18d72ca61a60713d04504568888a]),
(0xc8604e064053c10641941300a5328d,[0x1662b1c8008e1,0xe242e0970186,0xc53ac0143d8e,0x2862e09300e5,0x353e0d70485,0x1653980143d8e,0xc82b98b508e0,0xcb2b988788e0,0x1e872966100a4,0x1068d8951c24],[0x403111063c16563d4d72471c0aa2,0x4ce83c4768d2c5a8a80106cc88a2]),
(0xc8604e0640d3c10640bc030181b28c,[0x436c1ea48081,0x161608a64bd00,0x209604e010d0d,0x816a9237ba02,0x1b04886122980,0x1883ae0930805,0xa185c5699f0,0x60510ae69df0,0x241a930009af,0x1680192c708e5],[0x30d06bd2e51d031148102cc0402a3,0x25cd120b07a961618033907cc0a23,0x25c1110b07ad4d60ce60207cc4823,0x3e03219c501c4b535286046985103,0x4041150c6b92a5bcc780c7a45803,0x2d45209c30358149df04181bc8223,0x8657a5000b88b634c75407288283]),
(0xc8604e0640d3c10640bc0300a5328c,[0x62684895020f,0x626848a4be00,0x83ae092918e,0x1cc3992b28901,0x1b01254460c01,0x1b00a54361002,0x6a03e0d70485,0x2453440825e3,0x10b0192c708e5],[0x25cd120b07ad41618033907d80a23,0x1c096a8433048f2b90c5c09b41823,0x25c1110b07ad4d60ce60207d84823,0x827180a84914e5bd8d8186585103,0x40611c8848d4e5bd8d81468c5803,0x182c4006b509c76bc85824d088223,0x6e83c246896941d855186248823]),
(0xc8c048e640037141d270ce0001cc1e,[0x1c7221662bc60,0x64414c7831c0,0xce41c0352c8f,0x645b1c7014c9,0x148115ee81c20,0xe622d0e63c60],[]),
(0xc8604e064053c10640bc0300a5328d,[0x10b3b1c6008a9,0x1662b988788e0,0xe242e093018e,0x60505c581ded,0x180d875152d,0x4532d4f601c8,0x43535c1825e4,0x2621b03112b,0x1401be0d71025,0xa07186f38548,0xa63ac2043d8e,0x18e32d4f41447,0x20f6a54361022,0x2510ce821ed,0x101b4e92302a,0x72a02c740cb,0x107031c64acb0,0x40410ce82969,0xc3505c569df0],[0x41ee6b16a490a7408600991741822,0x182e41070789876a8a05a4dd01a22,0x3dc750a051ac80684c84b0d701c22,0x31af2b8e65a92208e0022072822a2,0x10a14092b50dcc69a0f01cd68450a,0x1cc1111a3031455c12e7a07c04c22,0xca609d6a611b003d28708d745422,0x18272a4707898e6a16a010dc45822,0x10071a4b07998e6a16a088dfc5c02,0x861225cb034cc2c1077a8e8882a2,0x4ce83c4768d2c5a8a80106c888a2,0x208c184cb515c76bc40824db48a22]),
(0xc8604e0600d3c10640bc031185328c,[0x10c38566808a0,0x1063ac2c008ae,0x168331c7124a0,0x1076152b33801,0x5305c778d0a,0x6a03e0d70485,0xa63ac2043d8e,0x2b31c4c72505,0x1ea00cc5685c4],[0xc0f24165404c23a5ae530bc002a3,0x18072a45078d8e6a16a090db01823,0x25c0194907ad4d608e60a07bc4823,0x1d0f8380b0b126290626a8fdc8283]),
(0xc8604e060053c10640bc031185328d,[0x1072b1cb024c1,0x47424ce8016c,0x168331c7024a2,0x1683b986488a0,0x18e3ae0928906,0x18e32c07424a2,0x626a9247ba00,0x2050cc569df0,0x16141c4e2992c],[0x30d06bd2e51d031148102ca5c22a2,0x2d4c33608388241bd207143b424a2]),
(0xc80c48c64810556058111063d36009,[0x2d818e863d20,0x1c61bc011216a,0x242a5c061d70,0x861018b5246d,0x1a1498e803e0c,0x42b0f05b523],[]),
(0xc80648e644023d705a10c83007fc00,[0x412216e2bc60,0x6412cac0242e,0x4122d0e63c60,0x831156c42420,0x101138a351c8f,0xf539a612ce1],[0x31ea8256e3b50428403118edc0293]),
(0xc81849866010f121c87304ce60001e,[0x4131d30734a0,0x1e53b8030ac82,0xc53b9840ac62,0x4750410795ae,0x413b9af28146],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_63 : OK 16 L17.flatten (d16_1_63.map (fun x => x.1)) := bat_ok (by decide) d16_1_63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_64 : List (ℕ × List ℕ × List ℕ) := [
(0xc80c48c648105560d8118063d36009,[0xe68200153d2d,0x2d341ea61d09,0x411bcab301ca,0xc053462431f0,0xe6434300254f,0x151c6e415f0,0x62039857ac8a,0x4615b059d22,0xce1bc0a5a041,0x20702548285a4,0x4615a911e03,0x42892c1b56e],[0x23624e520a0f72cc86a86e041a1,0x14ca0260c4356e190223bcb2c4521,0x396a024a61b58808a043bcb288225]),
(0xc89849864002f141d07308c8180cde,[0x837b8083994b,0x835b986780a7,0x6472d06780a7,0x6472d4f280e6,0x6471ccb530af,0x1e7539a122c43,0x22535c7025f0],[]),
(0xc8604e0e4093c10641bc0301853685,[0xe80b1c582cc9,0x228350c50124,0x61810e05392d,0xe80b1c581809,0x1664144073d87,0x8d80c400bd2a,0x2090b50c208e3,0x180d875152d,0x2090b08d40867,0x10c49c4b81801,0x1662810c788ee,0x1a41a93078820,0xcb2a1e0389cc,0x12a0c08d60868,0x2080d072392a,0x1003b0cb808a9,0x900a54d38868,0x82ac27325cc,0x1253b0704342b],[0x25cc180b07ad4d088e641082c1a11,0x34ef740851212351981580ae02055,0x1ccb181b07a98522441438acc2189,0x94c6b8e41ad26416000bd06c8055,0x101124cb231c568e0f3a8e488291,0x25cc100b07ad4d184e64108088a11,0x1ccf830a20814458d2e434844a089,0x25c112cb07814d60ce6410804a281])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_1_64 : OK 16 L17.flatten (d16_1_64.map (fun x => x.1)) := bat_ok (by decide) d16_1_64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c16_1 : OK 16 L17.flatten (d16_1_0.map (fun x => x.1) ++ (d16_1_1.map (fun x => x.1) ++ (d16_1_2.map (fun x => x.1) ++ (d16_1_3.map (fun x => x.1) ++ (d16_1_4.map (fun x => x.1) ++ (d16_1_5.map (fun x => x.1) ++ (d16_1_6.map (fun x => x.1) ++ (d16_1_7.map (fun x => x.1) ++ (d16_1_8.map (fun x => x.1) ++ (d16_1_9.map (fun x => x.1) ++ (d16_1_10.map (fun x => x.1) ++ (d16_1_11.map (fun x => x.1) ++ (d16_1_12.map (fun x => x.1) ++ (d16_1_13.map (fun x => x.1) ++ (d16_1_14.map (fun x => x.1) ++ (d16_1_15.map (fun x => x.1) ++ (d16_1_16.map (fun x => x.1) ++ (d16_1_17.map (fun x => x.1) ++ (d16_1_18.map (fun x => x.1) ++ (d16_1_19.map (fun x => x.1) ++ (d16_1_20.map (fun x => x.1) ++ (d16_1_21.map (fun x => x.1) ++ (d16_1_22.map (fun x => x.1) ++ (d16_1_23.map (fun x => x.1) ++ (d16_1_24.map (fun x => x.1) ++ (d16_1_25.map (fun x => x.1) ++ (d16_1_26.map (fun x => x.1) ++ (d16_1_27.map (fun x => x.1) ++ (d16_1_28.map (fun x => x.1) ++ (d16_1_29.map (fun x => x.1) ++ (d16_1_30.map (fun x => x.1) ++ (d16_1_31.map (fun x => x.1) ++ (d16_1_32.map (fun x => x.1) ++ (d16_1_33.map (fun x => x.1) ++ (d16_1_34.map (fun x => x.1) ++ (d16_1_35.map (fun x => x.1) ++ (d16_1_36.map (fun x => x.1) ++ (d16_1_37.map (fun x => x.1) ++ (d16_1_38.map (fun x => x.1) ++ (d16_1_39.map (fun x => x.1) ++ (d16_1_40.map (fun x => x.1) ++ (d16_1_41.map (fun x => x.1) ++ (d16_1_42.map (fun x => x.1) ++ (d16_1_43.map (fun x => x.1) ++ (d16_1_44.map (fun x => x.1) ++ (d16_1_45.map (fun x => x.1) ++ (d16_1_46.map (fun x => x.1) ++ (d16_1_47.map (fun x => x.1) ++ (d16_1_48.map (fun x => x.1) ++ (d16_1_49.map (fun x => x.1) ++ (d16_1_50.map (fun x => x.1) ++ (d16_1_51.map (fun x => x.1) ++ (d16_1_52.map (fun x => x.1) ++ (d16_1_53.map (fun x => x.1) ++ (d16_1_54.map (fun x => x.1) ++ (d16_1_55.map (fun x => x.1) ++ (d16_1_56.map (fun x => x.1) ++ (d16_1_57.map (fun x => x.1) ++ (d16_1_58.map (fun x => x.1) ++ (d16_1_59.map (fun x => x.1) ++ (d16_1_60.map (fun x => x.1) ++ (d16_1_61.map (fun x => x.1) ++ (d16_1_62.map (fun x => x.1) ++ (d16_1_63.map (fun x => x.1) ++ (d16_1_64.map (fun x => x.1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (ok_append b16_1_0 (ok_append b16_1_1 (ok_append b16_1_2 (ok_append b16_1_3 (ok_append b16_1_4 (ok_append b16_1_5 (ok_append b16_1_6 (ok_append b16_1_7 (ok_append b16_1_8 (ok_append b16_1_9 (ok_append b16_1_10 (ok_append b16_1_11 (ok_append b16_1_12 (ok_append b16_1_13 (ok_append b16_1_14 (ok_append b16_1_15 (ok_append b16_1_16 (ok_append b16_1_17 (ok_append b16_1_18 (ok_append b16_1_19 (ok_append b16_1_20 (ok_append b16_1_21 (ok_append b16_1_22 (ok_append b16_1_23 (ok_append b16_1_24 (ok_append b16_1_25 (ok_append b16_1_26 (ok_append b16_1_27 (ok_append b16_1_28 (ok_append b16_1_29 (ok_append b16_1_30 (ok_append b16_1_31 (ok_append b16_1_32 (ok_append b16_1_33 (ok_append b16_1_34 (ok_append b16_1_35 (ok_append b16_1_36 (ok_append b16_1_37 (ok_append b16_1_38 (ok_append b16_1_39 (ok_append b16_1_40 (ok_append b16_1_41 (ok_append b16_1_42 (ok_append b16_1_43 (ok_append b16_1_44 (ok_append b16_1_45 (ok_append b16_1_46 (ok_append b16_1_47 (ok_append b16_1_48 (ok_append b16_1_49 (ok_append b16_1_50 (ok_append b16_1_51 (ok_append b16_1_52 (ok_append b16_1_53 (ok_append b16_1_54 (ok_append b16_1_55 (ok_append b16_1_56 (ok_append b16_1_57 (ok_append b16_1_58 (ok_append b16_1_59 (ok_append b16_1_60 (ok_append b16_1_61 (ok_append b16_1_62 (ok_append b16_1_63 b16_1_64))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H2 :=
  c16_1

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H2.leaf
