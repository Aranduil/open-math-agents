import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H2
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
private def L15 : List (List ℕ) := [
[0x7f83fc3fc7f9feffff0000000,0x1278600083c87a1ff0001e7bfc0,0x81fff000001f87e3f3f7ff8000,0xa43e4e080143e704047f001df8,0x124c600091c93a8f98004fc01f8,0xa0fe7808010ffc0001f3effc00,0x13e060000fc1f87e3f3f7ff8000,0x11f0700007c0f83e1f1f3effc00,0x11e070000fc1f87e3f3f7ff8000,0x1238600083cc7b1ff000007bfc0,0x987e3c100207e00f0f01e7bfc0,0x1807b8021c0c03e1f00f1e7bfc0,0x121c600091cc3a8f3800f001df8,0x9f8603d003c00e00f0f1e7bfc0,0x1807b802600383e1f00f1e7bfc0,0x124c608091ca3a8f98204fc01f8,0x1e00007c07df07c01f1f3effc00,0xa3c641c2013c60e80e03039df8,0x18781c03001f801e0f0f1e7bfc0,0x1258610083c87a1fb040981bfc0,0x1f0007807800f83e1f1f3effc00,0x10f838039c0c001e0f0f1e7bfc0,0xa43e4e010143e7040c07039df8,0x124c608091ca3a8f98208f061f8,0x18f038038000f83e1f1f3effc00,0xc0fcf81002706001f1f3effc00,0x119c7000f006398e070771c1df8,0x1238620083c87a1f7080e07bfc0,0x180fb003001f07c01f1f3effc00,0x119c7000c1c6398ec0c071c1df8,0x1238620083c87b1ff000007bfc0,0xcc04e010610c4c005618cc5871,0x8c7d9c2003c001e0f70e07bfc0,0x10f83803e003801e0f0f1e7bfc0,0x1278600083cc7a1ff000007bfc0,0x119c70003e06398ec7c70001df8,0x1f80003c03c079e0f0f01e7bfc0,0xcc04e010610c4c0072486a4c38,0x18781c0203f801e00f0f1e7bfc0,0x1403c6009611c70e005871381f8,0x1c079c01c03801e0f0f01e7bfc0,0x110fe001781f043e001f3effc00,0x124c600091892a8d98004dc01a9,0xa07e3c0c0187fe000001e7bfc0,0xa4664c080146660434ce00168c,0xa07c7c080187fe000001e7bfc0,0xcc04e010610c4c0046486c4d1e,0x93c641d2030c0c087f80039df8,0x978603d403181810c031e7bfc0,0x93c641d2030c0c107e03039df8,0x978603c403183810c031e7bfc0,0x93c641c2030c1c107e03039df8,0x8f8603c80238700700f1e7bfc0,0x99c621d1023c6008747f001df8,0xb38603c600f831f8f00007bfc0,0x1498400d23146660034ce01b31e,0xcc04e010610a4c0032486a4c38,0x124c60049189328d98014dc05a9,0x978603d002786000f8f007bfc0,0xcc04e010610c4c00323888d0ac,0x1246604090c91a878c10476431e,0xcc04e010610e48803608ec5c18,0xcc04e010610c4c202628ac50ad,0xcc04e010610e4c803648ec4c18],
[0xc0fcf81003801c01f1f3effc00,0x3f8463e1c3c001e0f00007bfc0,0xcc04e010650c4c005608ccd831,0x9f8483d00338300000f1e7bfc0,0x8c7d9c2000f831f8f00007bfc0,0x1438460083d07fe0000f1e7bfc0,0xa4c65808114c6c0031bc6c5026,0x141c4c0101e03980c7c771c1df8,0xa4664c080546660424ce00968d,0x10784c0103fe00600f0f1e7bfc0,0x1438460103d07ce1800f1e7bfc0,0xa4664c090146660034fe603300,0x101fe001f03e007e3f3f7ff8000,0xcc04e0106104cc002628ac14e4,0xa4664c080946660404ce00968d,0xa986b0000c99d863ccc618001e,0xcc04e010610ccc202628ac50a5,0x181c270201f003f1f8070e39df8,0xa4664c080946660414ce0132c6,0xcc04e010610ccc2026388c50a6,0xc1fff000000007e3f3f7ff8000,0xcc04e010610ccc202638ac50a4,0xa4664c080946660014ce01b2c6,0x178040e0f006398e070771c1df8,0x499cb0d4c36001e3ccc6180000,0x18381e0203fc00e00f0f1e7bfc0,0xa4664c080946660414cc2132c6,0x1826380208cc0347134c389f01e,0xd805c000ce1800ec4886759220,0xa8c698000c8dcc698e006c5026,0x99c621d103800708747f001df8,0x1a06230280c98660cc03679b31e,0xcc04e010650c4c003628ac54a4,0x983e1e12038000e78e03039df8,0x1a06230280c98467c00c679b31e,0xa4664c0809466604149e213286,0xcc04e010650c4c005618cc5831,0x9cc611d0838013047274fc01f8,0x181c380211cc030f4738f001df8,0x87c681d4026007138c00e39df8,0x181c380241c6018f07c071c1df8,0x8f8603c802c04e1800f1e7bfc0,0x93c641d2027043087f80039df8,0x978603d402e04610c031e7bfc0,0x93c641d2027043107e03039df8,0xcc04e010c1184860c441740f06,0xb38603c603c001e0f70e07bfc0,0x188c238221f002f0f8870039df8,0x8f8603d002e04610f001e7bfc0,0x181c330031d83e0ef8f80001df8,0xcc04e0106108cc006228a95438,0x8f8643d002604610f001e7bfc0,0xcc04e010610ccc206228a95031,0x3f8463f800f801e0f00007bfc0,0xcc04e010610ccc206238a95030,0xcc04e0104d09cc00464909e138,0xcc04e010650c4c001228895033,0x121c2c0301c60180c7c771c1df8,0x103c380211cc030f4738f001df8,0xa41e43088149e384063d88401e,0xa43e4e09032027087c07039df8,0xa46448480906e60404cc2132c4,0xa07e3c0c03801e00f331e7b300,0xc07cfc1001f861e00001e7bfc0],
[0x1403cc0130250030d8b80f381f8,0xcc04e0506104cc0026288c14e4,0x1411cc0130248018cc9c469f01e,0xcc04e050610ccc0026288cd0a6,0xd804c0d0c019986c4886141226,0xcc04e050610ccc2026288c50a6,0x1403cc0130244060f0a80e79fc0,0x1826380260011b47134c389f01e,0x138020cd0ce60018c38f6160300,0xcc0ce010610c4c0036288c50e6,0x188c218380043af0f8870039df8,0x188c218380043af1e0073039df8,0x981dc020c26000ec4886141ee0,0x1403c181c03400306787c0c61f8,0x1a0c260218103c0e6067cec61f8,0xcc0ce010610c4c0036288c54ac,0x182c380260013b0f275871381f8,0xcc0ce010610c4c0036288cd0a6,0x1803b8023808c2f0f8870039df8,0xcc0ce010610c4c0036288cd4a4,0x1803b8023808c2f1e0073039df8,0x4c0ce000650c4c2026288c50a5,0x188638021c0419667373980331e,0x1803a6029820c40f8078f039df8,0x4c0ce000650c4c2026288c50a6,0x1270600087c8fa3fe0003effc00,0xc81cc0d0c11858004c46741238,0xcc04e110610a4c0036086c5c38,0x10cc3803860c008e27474fc01f8,0x10d838038c0c001e4c0f981bfc0,0xcc04e0104d09cc00c2490a601e,0x10f03803e003002e0f171ebbe00,0x10f03803e003003e1f1f3effc00,0xcc04e0104d09cc00c24903af00,0x11e070003c01f87e3f3f1e78000,0x103c26027810c73060070e39df8,0x1a0627024c101e60cc03679b31e,0x18701c0207f801c01f1f3effc00,0x10cc38030e0c008e27474fc01f8,0x1e0000fc0fde07803f3f7ff8000,0x107838037001801f0f301e7bfc0,0x7e030ff0fc000003f3f7ff8000,0x1441c0c190380018b3f0181b31e,0xcc04c110610e4c003608ec5c18,0xcc04e110610e488036086c5c18,0x981dc020c26001e44884940fc0,0xcc04c110610e4c803608ec4c18,0x10781c02f02181800f0f1e7bfc0,0x148641c0a0d41e784083e060cde,0x141c470081d03df100380e39df8,0x981dc020c26001ec08c6160fc0,0x11e030c3cc00781e0f0f7ff8000,0x12866100a0c599673c43998001e,0x18c0103c83dc7ce00070e07bfc0,0x1980031d01f83980383871c1df8,0x129823027c30001f0f001e7bfc0,0x1980203d03e60060f0f01e7bfc0,0x12602c03f00180600f0f1e7bfc0,0x919d33240078267cc00061b31e,0x919d33240078660cc03061b31e,0x10b838031c0c001e4f0f9e03fc0,0x833d662800f04c007070ec61f8,0x30f987df83f0000001f3effc00,0x919d33240078466cc0f061b300],
[0x10664c0108f861802313469f01e,0x1411cc0124260018cc9c469f01e,0xb41c4f2103182184c43f800cde,0x101e4c0120f980188343e060cde,0xb41c4f2103182184cc07818cde,0xcc04e010c11248608079120f18,0xb41c4f2103182194083e060cde,0x10784c0102fe00600b07163ade0,0xcc04e010c118c8a08469381a31,0x1f0001e007c0fbc1e01f3e39c00,0x7c0463f8003801e0f70e07bfc0,0x10664c0108fe00382313469f01e,0x8d1d932043c0046134c389f01e,0x118640c110f980188343f800cde,0x1f00007c07cf03c1e01f3effc00,0x11e0403104f861802313469f01e,0x983f0e03006398ef8f80001df8,0x101e430140e78019cc300618cde,0x863cce1003e000e070771c1df8,0x10664c0104f861802313469f01e,0x919d330400f8660cc03061b31e,0xcc04e010c11a48e08479980e18,0xa83c7e20036007138000e39df8,0xcc04e010d118486044391a0e38,0xcc04e010d11848604479180e38,0x1e3b3e3f000380e38380001df8,0x1980218d182460268f93c064300,0x11987000c304789e8343e003fc0,0x11987000c304799883c0601bfc0,0x11867000f0071926231318e701e,0x103c7000c6183d0e60e03039df8,0x1186700033071926e393008701e,0x11e070003301783e2f1f469c000,0x10f0580007fcc00e07070effc00,0x10f01863e003c00e07070e39df8,0x118641c120f980988343f800cde,0x1205e0109c0d82e10b049622de0,0x161843004f107e18f0031e78cc0,0x1203e080960cc2b107208f061f8,0x103c4e0101ef043060070e39df8,0x101e470180e78219cc300618cde,0xc81cc0d0c1185800c8c6778300,0x126060208988b24dc0085cac609,0x126060208988b24bc0085cac209,0x47c131cf1d83e7000000001df8,0x13c0201e7800c0f078070e39df8,0x11e010e33019c00e070771c1df8,0x13c021839800c00e0778f039df8,0xcc04e0104d0a4c00860989f01e,0x178043000cc0781ef0f01e7b300,0x13c0606019c338ce671f3ec6000,0xcc04e01065094c004618cc5833,0x11e0500231f80070070771c1df8,0x161847000f107e18f0031e78cc0,0x1403cc010e21c180d8b80f381f8,0x16304e001e00fc30071f3e39c00,0x160641c0c31c1c863070f800cde,0x13c001e3980cc00e0760c039df8,0x160641c0c31c1d8030707818cde,0x178041c0c304789e8343e003fc0,0x1260602088c8ba4744081e9d200,0x18e0101c81de3c70003871c1df8,0x178041c0c304799883c0601bfc0,0x17804070f0071926231318e701e],
[0x181c0f01c039c18007070e39df8,0x160c4380c6183d0e60e03039df8,0x10785c000f3981800f0f1e78cc0,0x18e0101d803e0070073871c1df8,0x10785c000f1f81860f0f1860cc0,0x1618470303101a07c0301e7bfc0,0x181c201d01f801803f3f7ff8000,0x180381e2180cc0fe7f67ce00000,0xb03c5e220033af0f88700001f8,0xb41c4f210059a787c43980001e,0x1cc0101c81d304c01878f039df8,0x1530460306003c0e181f3effc00,0xb03c5e220033af1e00730001f8,0x1c60081c41e1c20f38c071c1df8,0x107c7000c6183d0e60e00039df8,0x833d662800c3c0e6060c0c61f8,0x11387000c304789e8343e003fc0,0x8c3d96208303b01205871381f8,0x111c7000f006394e072731c01f8,0x13c041c203fc001e0f70e07bfc0,0x113c4603060f04c180070e39df8,0x983f0e0301e078038380e39df8,0xc07e03dc03801e0f0f01e7bfc0,0x126060208948b24dc0095cac201,0xcc04e01065094c005618cc5831,0x919d33240161a670cc0618331e,0x1260602089c89a47c00c5e9c300,0x3cc07e01fc3f8ce67070e00000,0x184c1c0211f8013047274fc01f8,0x18581c0203f801600f4c981bfc0,0xcc04c110c11a48e08439980e18,0x863cce100383980c0c071c1df8,0x184c1c0211f8013047278f061f8,0x981dc02182460268c90c07cf00,0x93c4e1e002cc40e0060c039df8,0x181c130241e60271f8000e39df8,0xcc24e010c118486044391a0e38,0x181c1c0211f800f08747f001df8,0x1838380063cf831f8f00007bfc0,0xc81cc0d18130518108cc6643c0,0x181c170241e60071f8000e39df8,0x18380e0283ec04e0000f1e7bfc0,0x181c1c0211f8013047274fc01f8,0xcc04e0104d0a4c0082490a601e,0x1898130203e604610fc01e7bfc0,0x7e067018e00380e073871c1df8,0x10f8403f800f831f8f00007bfc0,0x1898130203ee04610f001e7bfc0,0x1426460108d11c998023269f01e,0x1980130203ee04600f301e7bfc0,0x18781c0203f400e00f8f007bfc0,0x1938160203f000e1800f1e7bfc0,0x1260603088c89a47c00c56bd200,0x141c4c0101c639f0c7c70001df8,0x1260600c8b08e259c0035ee40c0,0x148640c110d41e187043f800cde,0xcc04e0506109cc004608ccd832,0x1260603088c89a4744081e9d200,0x1403c1812614c40e60e700c61f8,0xa8668c010c87c66ccf00603300,0xa8668c010c878e6ccf00603300,0x1c0386601e03c0fe7f67ce00000,0xa8c698001c8fcce98e00ec6000,0x14e0401d0e11c780073871c1df8],
[0xa8668c010c27ce68cf00603300,0x148641c120d41e187043f800cde,0x148641c120d41e187083e060cde,0xa8649c000c27ce68cf00603300,0x141c470101d83e70c0000e39df8,0x1403c3814614c50e60e700c61f8,0xcc04e010c11a48808439980e1e,0x18c0218087d0ffc0001f3effc00,0xcc04e010610d48405600e4d860,0x18c0218087e0ff00601f3effc00,0xcc04e010610dc8604608ec5c20,0xcc04e010610dc8604618cc5822,0x18e038038001f87e3f3f7ff8000,0x124c6080918a328d98204dc05a9,0x124c608090ca1a87982047c10e6,0x1241e080960ac2b1832071190e6,0x124c6080918a328d98014dc05a9,0x124c6080918a328b98204dc05a9,0x1241e080960ac2a9872071190f8,0x1246608090c89a878c2067e001e,0x1246608090c89a871c2067e001e,0x9981c3d03e78000c0c01e7bfc0,0x1246608090c89a278c2067e001e,0xb30381e01c0c301801f3effc00,0x1246608090c89a279c2047e001e,0xd805c000ce1a016c08c6760206,0x1246608090ca9aa71c20676001e,0x9981c3e03e60060c0c01e7bfc0,0x124c6080914a328d98214dc01a9,0x1246608084ca1a878c3067e001e,0x1241e080850ac229832071380f8,0x1246608084ca1a278c2067e001e,0xcc04e010610d4c405620e4d060,0x124c6084918a328d98214dc01a9,0x1246604090ca1a878c10476431e,0x1258600c930a6299b0031f9b300,0xf807c003807003e1f1f3effc00,0x124660c090ca1a871c2067e001e,0xcc04e010650d48405608ec5c20,0x124660c090ca1aa79c20476001e,0xcc04e010650d48405618cc5821,0x1241e090960ac2a9872071180f8,0x198020cd0d242016c38f6160200,0x3f003fc3fc7f83e1f1f0000000,0x124660c090ca1a279c2047e001e,0x124660c090ca1aa71c20676001e,0x7f0387f87c00000001f3effc00,0xcc04e010650d4c404628ccd023,0xcc04e010650d4c4016388c5026,0xcc04e010650d4c404618cc5023,0x124c608090ca1a879820c0a1cf8,0xcc04e010650d4c405628ec5420,0x1246608090ca1a878c20c084f1e,0x198020cd0d262016c78b6140220,0xcc04e010650d4c405618cc5021,0x124c608090ca1a879804c0a1cf8,0x124c608090ca1a0f9820c0a1cf8,0x1246608090ca1a279c20c0e4c1e,0x1241e080960aa2b18320c81e0f8,0x120e608090ca9a871c20676001e,0x1246608090ca82878c20e060cde,0x124c6080918a2a8d9820c2c19a9,0x1241e080960aa2b10720c81e0f8,0x1241e080960aa2a98320c81e0f8],
[0x1241e080960aa2a98720c01e0f8,0x12986100a304791f33c0607b300,0x1246608090ca9aa71c20e060c1e,0x7e04ce33001c07007070e39df8,0x124c608081ca1a879824c0a0cf8,0x1241e080950ac2b18324c81e0f8,0xcc0ce010610d48405608cc5c28,0x1241e080850ac2298320c03e0f8,0xcc0ce010610d48405608ccd821,0x1246608084ca1a278c20c0e4c1e,0xc81cc0d0c11a508088c6778200,0x1241e080950ac2a98320c81e0f8,0x124c609090ca1a879824c0a0cf8,0x124c6084918a328d9821c2c19a9,0x124660c090ca1aa79c20c060c1e,0x1241e090960ac2a98720c01e0f8,0xcc04c050610d4c404628ec5428,0xcc04e050610dcc404628ccd022,0xcc04e050610dcc404628ccd420,0xcc04c050610dcc404628ec5420,0x124660c090ca1a279c20c0e0c1e,0x124660c090ca1aa71c20e060c1e,0xcc04e050610dcc4046288cd424,0x707d9c203cc03018070e07bfc0,0x1f80fc01fc3f8fe0f0f1e00000,0x8c3a7838000c3f1f8000039df8,0x1930100d4633190898e300c50f8,0x87c501cc039c180c7c70001df8,0x19181301433780060ff31863300,0x1241e080960ac2b18320a901cf8,0xcc0ce010610d04605628ccd020,0x1246608090ca1a878c20a1070de,0x1241e080960ac2b18304a901cf8,0x1241e080960ac2a98320a901cf8,0x1930101d4633190098e308c50f8,0x1241e080960ac2a98720b101cf8,0x124c6080918a2a8d98208d061a9,0x190611c140f1e100c3fc0000cde,0x124c608091882a8d98208d0e1a9,0x1246608090c89a878c20878331e,0x124c6080918a2a8d98208b061a9,0x1241e080960aa2b18320a901cf8,0x8c3a19e1800c0fe7f78f000000,0xe0fff80000000001f1f3effc00,0xc3c087c81dc07c0001f3e39c00,0x124c6080918a2a8d91208d061a9,0x124c608090c83a87942087260f8,0x1930103140f36121805c061cc1e,0x1930100d46331909804730c50f8,0x124c608090ca3a8f942087060f8,0x190610c140f1e18180700660cde,0x12986100a304791f338c819b300,0x1246608090c89a279c20878301e,0x191813014337800703f0186331e,0x1930100d46331909846330c50f8,0x190601c140f1e08083bc8060cde,0x124c6080914a328d98218d061a9,0x1241e080950ac2b18324a900cf8,0x1901918146223901846330c50f8,0x1901918145331901846330c50f8,0x1241e080950ac2a98320b101cf8,0x1241e080850ac2298320b120cf8,0x87c631d0021c600c7c70001df8,0xcc0ce010610d4c4016288cd026],
[0xc81cc0d0c11a58808c46740238,0x1258600c930a6299b003981bfc0,0x1241e090960ac2b18324a900cf8,0x18c0206091d13f3000474fc01f8,0x124660c090ca1a878c30a1030de,0x124c6084918a328d98218b061a9,0x1246604090ca1a878c10a70701e,0x198023000fc1ffe00f0f1e78000,0x192610c140f1e10083bc8180cde,0x124c609090ca1a87942087260f8,0x1906118144e2e101906c061cc1e,0x1930101d46331901804730c50f8,0x1930107140f36101805c261cc1e,0x124660c090ca1aa79c20870301e,0x190611c140f1e101c03c0618cde,0x1930101d46331901846330c50f8,0x1241e090960ac2a98720b100cf8,0x124c609090ca1a8f942087060f8,0x1246604090ca1aa79c20870701e,0x1226620088c91a474c8039830de,0x124660c090ca1a279c20878301e,0x1226620088c91a274c80389f01e,0x81fcc1c301e3f8e383871c0000,0x124a608090ca3a87942087060f8,0x124e608090ca9a879c20870701e,0x19181301433780070cc31863fc0,0x121c640081c6398ef8f80001df8,0x1901903158307921508c067fc00,0x190c118141b2890106e030315a9,0x1203e2008e0ac27107804f381f8,0x190c118141f2a10103e03019cf8,0x1930101d463319011887c0c50f8,0x190611c140f1e10103f01860cde,0x1901907158307901508c267fc00,0xd805c100ce1a016c0886f58220,0x190601c140f1e08143b09800cde,0x1901907154307901900fc07fc00,0x1930107140f2e101039cc01cc1e,0xcc04e010690c4c006218c8d829,0x121c630081c83a8f78807001df8,0x1a18030c83e79c19c0331863300,0x190611c110f3e10103f01800cde,0x1980230102e058603b277738120,0x198020c120e218188f4fe003fc0,0x198020c120e600188fcc601bfc0,0x18c0218085e0bf0060171ebbe00,0x18c0218083e07f00600f387f0c0,0x18c0206091e23f0018474f061f8,0x186020c180e8181930c01e7bfc0,0x1930101d463339011887c0c61f8,0x18c0218085e07f0060171ebbe00,0x1930101d463339011867f0001f8,0xcc04e010710c4c0046486c4c1e,0x180390e1b021fa0138077ff8000,0x1b00260007c0f8ce6767cec6000,0x18302060a1e43cc018f80039df8,0x190611c150e3e101c03c0600cde,0x192610c140f1e101803c8780cde,0x186024c0c3e07f8030001e7bfc0,0x83ffe000003f8fe7f7ffe00000,0x1f00078007c0f83e1f1f3effc00,0x13c060001fc3f8fe7f7ffe00000,0xd01d80c1b230039806fb8040c0,0x1219a8333c081e00f00c1e7b300],
[0x121c630081c83b8ff8000001df8,0xcc04e0106d0c4c003618cc5822,0x123c620091c83b0fb8408001df8,0x1e000e001fc3f8fe7f7ffe00000,0xff87fc7fcffbffff000000000,0xcc04e0106d0ccc006618cc5822,0x1930021d463339011887c0c61f8,0x198020d90c66001cc68d6148201,0xcc04c050690ccc006608ec5c20,0xcc04c050690ccc206608ec5820,0xcc04e0104d07cc8102ca05cf00,0xcc04e0104d07cc8102ca85ce00,0xcc04e0104d03c901064b01ed20,0xc81cc0d0d1185800c8c6778200,0x1930023140f36101805c261cc1e,0x1a18070083e79e00f00f1863300,0x1930027140f36121805c061cc1e,0xcc04e0101d05c901060b03ed20,0x198020bd0726004653a33964000,0x1930021d46331909846330c50f8,0x190603c150f3e101803c0600cde,0x1330201f81c70231806730c61f8,0x136020e38e0e000f00070e39df8,0x13182433c3038106c0c07818cde,0xcc04e0105d05c901464b01ec20,0x10f0201e61d304cf801830c61f8,0x198020bd07248046c3b319e0000,0x10f0201e61d303cf980000c61f8,0xcc04e0105d03c901064b01ec20,0xcc04e1104d03cc81028a05ce20,0xd804c0d0b00f98650a03964c00,0xcc24e0104d05cc01428a05de20,0xcc04e0104d07cd8106ca81ce00,0xcc04e0105d05cd0142ca03ce00,0x198020bd07268046d3a31964000,0x4c24e0005d05cc81028a05ce20,0xc81cc0d0b10e58020a0397c0c0,0xcc0ce01059074901160b037401,0xcc24e0104d05c901460b03ec20,0x13c0209f81cc00b0385871381f8,0xc824e0104d05c901460b81fc00,0x10f0281e61c304cf801830c61f8,0xc81cc0d0b10e52020b01ff8000,0xcc24e1104d05c981060b01fc00,0x1a18070083e79c19c0331863300,0x181c1c0031dfc1f007070001df8,0x1918030d433780070cc31863fc0,0x1901827158307921508c067fc00,0x190603c140f1e18140b01818cde,0x190603c150f3e10103b01800cde,0x184c098101e7c40118870039df8,0x1928023140f36121039cc01cc1e,0x190e038140f3612103d0181cc1e,0xcc04e0104d05858142cb03cc00,0xcc04c1104d05cd01068a81de20,0xcc04e1104d07cd01068a03cf00,0xcc04c1104d07cd01068a81de00,0xd804c0d0b00f9a6d0a01964c00,0xcc04e1104d07c981068a01de00,0xcc04c1104d07cd81068a81ce00,0xcc24e0104d05cd00468a03cf00,0x4c24e0005d05cd81068a01ce00,0xc81cc0d0b10e5a020d01f64c00,0xcc04e0101d05cd01068b03cd20],
[0xcc24e1104d05c981068a01de00,0x1606408c331e05202f1f469c000,0x123824324f3001064343f800cde,0x1630401c3e18c53067e700001f8,0x1303a703f0003870383871c1df8,0x1618420c1f186498b373980001e,0x10f8303333098207fc000618cde,0x16c0401ce603c4306060c039df8,0x10f0401c9e0f3ccf801830001f8,0x10f8303333098407f00c0618cde,0xcc04e0105d05cd01464b01cc20,0xcc04e0105d05cd0142cb03cc00,0x18e0181c0ffe3870383871c0000,0x11f03063e003000e18070e39df8,0x184399805e333a309887c0001f8,0x107c0c1fce06398ec0c00001df8,0x127024623e30000e87870039df8,0xcc0ce010690d4c005608ccd821,0x180e3802600303c1431c1ee3cc0,0x180b3802600303c109161aaba01,0x180b380260030bc148151cb3a09,0x130220cd0ce60010c38f6160300,0x180b380260030bc148051cb3a41,0x180b380260030bc148151ab3a01,0x188618c220f182184343f800cde,0x1809b802600323c148071e9af00,0x188618c220f18218c0c07818cde,0x188618c220f182184383e060cde,0x188618c220f18218c0837878cc0,0x1809b802610303c14c13169bf00,0x180b3802604303c109161caba01,0x188618c220f18218838381e0cde,0x188618c220e382184343f800cde,0x188618c220e38218c0c07818cde,0xcc04c0d0610ccc004608ec5c30,0x188618c220e382184383e060cde,0xcc04c0d0610ccc204608ec5830,0x188618c220f2021883439980cde,0x1780409cc606c170c0a00f381f8,0xc81cc110c11858008c0676031e,0x188618c230318218c0c07818cde,0x1809b80261030349481316bae20,0x1630421cd818c5300787c0c61f8,0x1809b80261030309481316bbe00,0x1809b802610303490c1316bae00,0x10f0481c1e0f3ccf801830001f8,0x180b3806600303c148161ab3a41,0x1809b812600303c148131e9bf00,0xcc04c05059074d01068b235401,0x180b3806600303c148161aaba01,0xcc04e1104d07cd01068b03cd00,0x180b3806600303c148151cb3a09,0x180b3806600303c148051cb3a41,0x180b3806600303c148151cb3601,0x1816300ec00607802f1c5ee40c0,0x180b3806600303c148151ab3a01,0x18099812600323c14817169ae20,0xd804c0d0b00f9a6d0b01960c00,0x1809b812610303c14813169bf00,0x1881a183800460a7e01c266701e,0x1809b812610303c1481316bae20,0x1886230380019b99c330618331e,0x1881a0c3800660e7b04c060331e,0x18b0203380049ab99c03c01cc1e],
[0x188321838044c2cde0180cc45a9,0x1881a1838104c2c7e0180ec50f8,0x1881a1c380046267f00c061b31e,0x1881a1c3800460e7b04c860331e,0x180399822633010e98e700c61f8,0x10f8480f0c161f800c03186331e,0x121e280f33098207cc00679801e,0x180399826033010f806730c61f8,0x180399822633010f1887c0c61f8,0x1881a0738407021f8c50267fc00,0xc824e0104d05cd01468b81dc00,0xcc24e0104d058581468b03cc00,0x138000cd03e68040ccac0718300,0x1107c3004cd67f86300c6183300,0xcc24e1104d05c981068b01dc00,0x1a062c0230019866f0f01e7b300,0x107c241f4e06018fc7000001df8,0x1a01a602071304a00c6cb81cc1e,0x1a01a60214106438606cb81cc1e,0x107c301f0e060600c7c70001df8,0x1a30207260101c27806cb81cc1e,0x1073a46381c702f0f88700001f8,0x1a01a7020c106618303079e0cde,0x10e3a0e3f000387e3f3871c0000,0x1a01a1c2131c06800c33e60331e,0x198020cd0d260016c38c6160206,0x1a01a1c2501064998033e60331e,0x1438420f03180480b373980331e,0x1a81a3020c10641930c079e0cde,0x100bb802610303c1481316bae20,0x11039601963c3840205871381f8,0x1407c3010ce18180f3f31863300,0x127c201f0e060600c7c70001df8,0x100bb802610303c94813169ae20,0x10f8480c4f179be70c00186001e,0x100bb802610303c94c13169ae00,0x1811b802130c01394c13c68701e,0x181c1f0201fe007038070e39df8,0x1603c0e031de07803f3f71c0000,0x182c380208cc010f235471190f8,0x182338020e0c0b3138464dc05a9,0x1821b8020e0c2331384347a00f8,0xfc241f4e06018fc7000001df8,0x182c380209cc0306275471180f8,0x18239c012e293880b8588f001f8,0x18239c012e213880b8788e001f8,0x1803b8021e0c017158278e001f8,0x1821b8020f0c01392c53476001e,0x182c380209cc010f235471180f8,0x1821b8020f0c01383c53476001e,0x1821b8420b0c03192c4347640de,0x182338060e0c033138464dc05a9,0x182338060e0c033138464d881a9,0x1821b8120e0c033138434fa00f8,0x182c381208cc0307235471190f8,0x1811a0327030805f231c5efc000,0x182198420b0c83192c4347640de,0x1813b802160c017158278f001f8,0x1803a3024e30014f27c031c01f8,0x1811a0727030005f231c5efc000,0x182198420b0883192c4367e001e,0x1841a1c2433000e78370980331e,0x1013b8020e0c037158078f001f8,0x1821b8420f0c03192c4367e001e],
[0x1841a1c2533000e78330980331e,0x182c381209cc0307235471180f8,0x1b0021e019cc3b319860c0001f8,0x1b00263013c39b6170038603300,0x198020f10ce61e00cccc618001e,0x1b00219c07ccc3c1e0070ec6000,0x1b0021f01ccc1b194c30e00001e,0x1843a182463000cf8760c0c61f8,0x879833cc3199e66c0c00003300,0x1601c3c0c3198660c0c0061b31e,0xb8010f00ce61800cccc618001e,0x1811b84270006199c01c469f01e,0x1829b8020b0c01383c53476001e,0x1807a3024c30418f07c06141fc0,0x1803b062e00303c0781f3e39c00,0x100fc983060c3c0f8078f039c00,0x1811b842470601990cc0469f01e,0x1829b8020b0c83392c43476401e,0x1047c1c0c0d99ce68c4ce003300,0x1813b8024606017138c00f381f8,0x1881a2338003003f8c50267fc00,0x1843b8025804c1f160980039df8,0x100fce001e0fc73060070e39c00,0x1043b8023800c1f160980039df8,0x1881a2c390006267b00c866331e,0x1881a2338403021f8c50267fc00,0x1886230f80018399c330618331e,0x1980233103e19980f0b3001b300,0x1980230d0ce1e1805cac210001e,0x1980230d0ce1e180dcbc010001e,0x1980223d13238106b3f0001b300,0x18319c41073918808c4ca60701e,0x1821a0b3800c809e3f4f5f80000,0x1881a2738403021f8c50067fc00,0x1882a3838000c2cde0180cc45a9,0x1883a3838000c2c7e0180ec50f8,0x18a8223380009ad99c03c01cc1e,0x1889a3838000e2c7d00c066701e,0x988034d08e1e180ccac010001e,0x988034d08e0e180ccac010401e,0x1107c7000cd67f86300c6183300,0x126060408b096259c01056e40c6,0x126060408b086a59c01054ec485,0x126060408b096a5bc11054e4085,0x18279c012c383890a8708e01fc0,0x126060408b496259c01154ec085,0x126060408949624bc01054e408d,0x126060448b09625bc11054e4085,0x1260e0408b096a59c11054e4085,0x184c198201e7023087870039df8,0x18339c0126213880b8788e001f8,0x1260604088c91a47c0105039318,0x126060408b096259c01046e40de,0x1260604088c91a0fc0105039318,0x126060408989324bc01052b4271,0x126060408989324bc11050b4271,0x1260604089892a4dc01052b4271,0x1260604089882a4dc01012b4631,0x10139c012e383880b8588f001f8,0x1260604088c83a47c01018bd218,0x1260604089892a4d811050ac231,0x1260604088c93a4fc410509c238,0x12c060809302789f83505904f00,0x1260604089c91a47c01450bc238],
[0x126060408949324dc01152b4231,0x12c0608013d2649823535f04300,0x1260605088c91a47c01458bc218,0x1260605088c91a47c410509d238,0x126060448989324bc11050b4231,0x1260605088c91a4fc410509c238,0x1241e080930a62998320591c3c0,0x1262604088c93a47c410509c238,0x207ac330c001e00c0c0679b300,0x1262604088c93a47c410509c318,0x126060408b096259c00356e40c6,0x126060408b096259410256e40c6,0x126060408b096253c00256e40c6,0x126060408b096253c10254e40c6,0x126060408b09624bc10254e40cc,0x126060408b086a59c00254ec485,0x10339c012e293880b8588e001f8,0x126060408b086a59410216e4484,0x12c060809602d8b783547101026,0x18b0223220f002b8ec83201cc1e,0x1881a2c2233002e0b38c801b31e,0x1260604083496259c00354ec484,0x12c0608016d2c4b007577701020,0x18b0223220f082d8ec83201c0de,0x1881a2323830821e8fd0007fc00,0x126060448b096259c00354ec484,0x126060448b096259c00356ec084,0x126060448b096259410256e4086,0x1881a2c223220266f3cc000331e,0x126060448b09625bc10254e4085,0x126060448b096253c10254e4086,0x1881a382273002a6e38c006701e,0x126060448b09625b410256e4084,0x1260e0408b096a59c10254e4085,0x126060408b096257c01056e40c6,0x126060408b096257c11054e40c6,0x126060408b096255c2104ae40cc,0x126060408b086a17c01054ec484,0x12c060809602d8af83547101c20,0x126060408b086a17c11054e4484,0x126060408b086a55c21058ec485,0x126060448b096255c01156e4086,0x126060408b092a55c2104ae408d,0x126060448b096257c01056e4086,0x126060408b086a55831058ec484,0x126060408b086a17c21058ec484,0x126060408b086a17c31058e4484,0x126060408a496255c21158cc086,0x126060408a496255c21152e4086,0x126060408a496257c21058e40c6,0x1260604082496217c21058e4486,0x126060048b096255c21058e404d,0x126060448b096255c21152e4086,0x126060448b096255831058ec484,0x126060448b096257c21058cc086,0x126060448b096217c21058ec484,0x126060448b096257c21052e4086,0x181191609612bf08205b7701020,0x126060448b096257c31058e4086,0x126060448b096257831058ec084,0x1240e0408b096255831058ec484,0x1260e0408b092a55c21058e408d,0x1260e0408b086a55c21058e4485,0x1260e0408b096a55c11058e4085],
[0x1260e0408b096a55c31058e40c4,0x1240e0408b096a55831058ec084,0x1260e0408a496255c21058e40c6,0x1260e04089496255c21058e40cc,0x1260e0408b496255c21158e4085,0x1260e0408a496255c21158e4086,0x1260e0408b496255c20158e40c4,0x1260e0408b496a55c21058e4085,0x4c1916c96d2a70820587101c20,0x188183c223220266f3cc000331e,0x1886230e0cf00398cf336183300,0x1227cc021c207e00b0709e03fc0,0x1260604088c85a4fc41046de120,0x18a1a2c223300266c38c018331e,0x19301603000fc03e1f070e39c00,0x1889a382233002a6e38c206701e,0x1260605088c85a4fc41046de020,0x190c1383000fc20f87000039df8,0x190c1383200bc20f07803039df8,0x1883a382263022c6e39808c50f8,0x1107c4c300d663993003679b300,0x1809a2323830821e8fd0007fc00,0x1821a2c223220266f3cc000331e,0x10a1a2c233300266b38c018331e,0x1089a382273002c6d38c006701e,0x1089a382273002a6e38c006701e,0x198020fd0726004653a33960000,0x180bb8026203035150072e7de00,0x18039c0312183960a8708e01fc0,0x18059c1310185960b0709622de0,0x18119c43101899188c4cc68701e,0x126060408b085a59c01054ec484,0x126060408b095a59c01056e40c6,0x126060408b085a59c01016e4486,0x10139c0308183930b8588f001f8,0x1891a0323030805f231c5efc000,0x126060408988724b88104cf6049,0x1260604088c07a47881446ff000,0x126060408b087a59831058fcc00,0x1260604089495259c01146e408c,0x12c060809300f89f134c7980c00,0x1260604081c85a47881446ff000,0x12c0608013d0e498234f79800c0,0xcc00e4104d064c003608663f00,0x126060448b095259c01156e4086,0x1260600c8b08e259900358fcc00,0x1260605088c85a4788144ede020,0x1260605088c85a4788144efe000,0x1260605088c85a478c1046ff000,0x1811913087127e20204f7f80000,0x126060448988724b89104cf6001,0x1260601088c85a4f8c1046de100,0x1260605088c85a4f8c1046fe000,0x1262604088c07a47881446df000,0x1262604088c87a478c1046de100,0x1262604088c87a478c1046df000,0x1262604089c85a47881046de120,0x18039c031818393038c04ec01f8,0x1262604089c85a47881446de020,0x1262604081c85a47881446df000,0x4c1913c87d26620204c7980c00,0x18039c031218396028c01f81fc0,0x1262604081c87a47881046df000,0x1262604089c07a47881446de000],
[0x138020fd03e6006053a33960000,0x18059c1311185960b0c01782de0,0x18119c43141919188cc0266701e,0x18139c031018393038c04fc01f8,0x18079c0310183960a8c80f81fc0,0x18139c0310183970b8c00fc01f8,0xcc00e1107101cc01828a05cc06,0x981dc020f26006650a0396001e,0x1887a3020c30418f07c06141fc0,0x110fc183060c3c0f8078f039c00,0xc81cc0d0f10658030a039780c0,0x1260600c8b08e239c00358fcc00,0x1260605088c85a17c0144ede020,0x1260605088c85a17c0144efe000,0x1260605088c85a17841046be020,0x126060448988721bc0104af6001,0x12c060809602d8b783547101c20,0x1242604088c85a17c01446ff000,0x126060408988721dc8104ab6049,0x1107f0004f161b87300079e0cc0,0x1262604088c87a17c41046de100,0x1262604088c87a17c41046df000,0x126060408b087a1fc31058e4c00,0x1260608083c8e239d0201f60cc0,0x1260604081c85a17c81446bf000,0x100fc380c61bc5f007870039c00,0x1260600c8b08e239d003587cc00,0x1260605088c85a1fc81046bf000,0x181191308710ff20204f5f80000,0x1260605088c85a1fcc10469f000,0x1242604088c85a17c81446bf000,0x1262604088c07a17c814469f000,0x1262604088c87a17cc10469e100,0x1262604088c87a17cc10469f000,0x1262604089c85a17c810469e120,0x1262604089c85a17c814469e020,0x1262604081c85a17c814469f000,0x4c1913c87d0e720204c5980c00,0x1262604081c87a17c810469f000,0x1823b8026203835170078e41fc0,0x98180fd0c261818cccc6180000,0x1203ac0330018410f0a80e79fc0,0x1241a1c3031800e0b373980331e,0x1930120f20131a3098e308c50f8,0x190612c32011e086c3fc0000cde,0x12c060c09302789f134c7980c00,0x104fcc003e1bc5f007870039c00,0x12c060c09302783f834c7980c00,0x12c060909602d8af83547100c20,0x182192c02f05fe18b3738060000,0x12c060c0930278bf934c5900c00,0x190611c32011e20683bc8060cde,0x12c060909602d8af87587100c20,0x12c06040930278bf934c5904c00,0x12c060c09302783f934c5980c00,0x12c060c0930278bf134c7900c00,0x128860809302789f134c7980c00,0x12c0e0809602a8bd86587101809,0x12c2608090c0b8b798434726020,0x10d838038c0c00980f4c1f9b300,0x10c1b80380cc00b0345471180f8,0x12c860809302f89f934c5904c00,0x12c860809300f89f934c5980c00,0x10c1b80380cc00a8385471190f8],
[0x128860809302f89f134c7900c00,0x10c63802870c00a62353476401e,0x12c860809702789f834c5900cc0,0x12c2608091c2d8b798434705020,0x58192cc2fc5e618b0708078000,0x10d838038c0c0098434c878331e,0x190613c32013820683bc0060cde,0x10cc3803860c008c6146c2c19a9,0x10c63803830c00863013c0e0c1e,0x193012732002e20693ec001cc1e,0x10cc3803860c00862407c0a0cf8,0x10f03803e003002c0d161caba01,0x10f03803e00300380f1c1ee3cc0,0x10f03803e003002c0d161aaba01,0x10cc3803860c20866043c0a1cf8,0x10f03803e003002c0d151cb3601,0x10c63802870c0026604360e0c1e,0x10c63802870c00a66053c064c1e,0x10c63802870c00a66053e060c1e,0x10c61843830c80866043c0e4c1e,0x10f03803e003082c0e151ab3a01,0x1198300f0cd801188cc0667b300,0x10c63843870c00866053c064c1e,0x1198300f0cc461808fc36063300,0x10f03803610300260f13169bf00,0x10f03803610300260f1316bbe00,0x1901938320131a3114e00ec50f8,0x190612c32011e08703f01860cde,0x104e3803870c00866053c064c1e,0x11e0300fc0c160382c1c5efc000,0x126060408389324dc0184af6049,0x193012332012e227038cc01cc1e,0x190612c32013828703b01860cde,0x193012332012e027039cc01cc1e,0x193012332002e227138cc01cc1e,0x190612c32003e28743b09800cde,0x1901938321131a3118e006c50f8,0x10c23803e10300260b1316bbe00,0x190613832413620703e0181c0de,0x190c13832053c20d06e030315a9,0x10d23803610300260f1316bae00,0x1901923324107ac1608c067cf00,0x190612c33011e20703b0199801e,0x1930120f21131a311883c0c50e6,0x1901938301131a3118e00ec50f8,0x1930121f21131a3098e300c50f8,0x1901923304107ac1608c267cf00,0x1901938321131a3118c406c50f8,0x190613832413620703d0181c0de,0x190c13832053c20d06c130315a9,0x1901923324107ac16090067cf00,0x190613832413620710e0181c0de,0x1901923304107ac1508c267fc00,0x190612c31011e20740b09818cde,0x1901938301131a3114e00ec50f8,0x4c44e0003d03cd01060a03de00,0x190611c32011e20743b09800cde,0x190611c31011e20683bc8060cde,0x1918130f00d782180ff31863300,0x71878004f041a194083e060cde,0x730618181c8c2309887c039df8,0x4f06180e6103cce00070ec61f8,0x4f06181e01038ce18070ec61f8,0x126060408349320bc0184cf6401],
[0xf8033e031c0380ef8f80001df8,0x126060448389324dc0184af6009,0x730638181c8c23098870039df8,0x730638181c8c23180073039df8,0x76067018e00380f000771c1df8,0x71861c1c3041906c0f0181b31e,0x7c0648181c2c0b038074f381f8,0x4f0698061e0c30f98000039df8,0x193012732002e207138cc01cc1e,0x76074003e00387138c00e39df8,0x730720019c8c00e8787c0c61f8,0x5e07000ce003f80070771c1df8,0x126060448389324dc0194af6001,0x190603c32003e28743b01800cde,0x1918130f00d782190cc31863fc0,0x1901927324107ac1508c067fc00,0x190613c33011e20740b01818cde,0x1930121f21131a311483c0c50f8,0x4e1e40d3c10641fc0301863fc0,0x5f06181e00038ce18070ec61f8,0x190893832013c20d06e030315a9,0x1260605082c91a0fc01846ff000,0xa41e4c012141e6048c05838fc0,0xa41e4c012141e6048c45018ee6,0x126060408a896259411256e4046,0xa4364c01214366048c15031789,0xa41e4c012141e600cc05838fc0,0x126060408a886a59c01254ec405,0x1928123320136207039cc01cc1e,0xa4364c012142e6048c15031b89,0x126060408b095a57c01458dc006,0x192012c32011e20703f01860cde,0x190e13832013620703d0181cc1e,0x190a13832013c20703c43019cf8,0x192612c32011e20703c01980cde,0xa4664c010d4666043c046633c0,0x1928123320136027039cc01cc1e,0xa41e4c013141e4848c05818fc0,0xa41e4c003141e6848c05838ec0,0xa41e4c013103e6048c05818fc0,0xa4364c012542e6048c15031b81,0xa41e4c013143e6848c05018ec0,0x1260605082c91a4fc41846de020,0x1260605082c91a4f841846fe000,0xa41e4c013143e4848c05018fc0,0x126060408ac96259c01356e4006,0xa41e4c003143e6848c05038ec0,0xa41e4c013103e6848c05818ec0,0xa41e4c013143c6848c45018ec0,0x192812332012e227038cc01cc1e,0x1219a7013cd07c19c0331863300,0x110893832053c20d06e030315a9,0x112612c33011e20703b01980cde,0x1109923324107ac1608c067cf00,0x1262604083c91a47c00c46de100,0x1260604082c96213c01254e4406,0x112612c31011e20703b09980cde,0x126060448a896259c01254ec405,0x126060448a89625bc01254ec005,0x126060448a896253c01256e4006,0x110e13832413620703d0181cc1e,0x181191509612df0024577700020,0x112612c33011e20703c01980cde,0x126060448a89625b411256e4004],
[0x1240e0408a896259c01254ec405,0x1240e0408a896259c01354ec404,0x1240e0408a896a59c01254ec005,0x10782c02f0019e660c0c1e7b300,0x1260e0408ac96259c01354e4006,0x1031a60251101f06601828c50f8,0x1240e0408ac96259c01354ec004,0x101e27023c10679830300618cde,0xa4c65800194c6c00686c0c45a9,0xa70640c06170606189806dd026,0xa46658000d466c00383a0670de,0x10780c0cf0f981860c0c1863fc0,0xa4c65800194c6c0068682c45a9,0xa4c65800194c6c00586c0c45a9,0xa41e58006141ec014988819cf8,0xa4c658001948ec00686c0c45a9,0xa986b0003099d870cc0618331e,0xa70640c0616260e189806ddc20,0xa4c65800154c6c00586c0c45a9,0xa4664c01094666042c2606168d,0x1833b8026003c17158278e001f8,0xa4664c01094666042c2226168d,0xa4664c01094666042c2424b2c6,0xa4664c01094666042c2226b685,0xa4664c01094666041c2606168d,0xa4664c01094666041c22263685,0xcc04e2104d05c881060a85de20,0xa4664c01094664242c2604b2c6,0xa4664c010d466604383818331e,0xd804c0d0f00f98650a03960c00,0xa4664c01094664242c2426b2c4,0xa4664c010942e6242c2606328d,0xa8c69802108dcc7846036c5026,0xa70643004d686180393187fc00,0xa4664c010d666e00383600331e,0xa41e43014149e3860e0181cc1e,0xa4664c00054666001c2606b685,0x10c1b80308cc00a8385869180f8,0xa4664c010d4666043c22263684,0x10c1b80308cc00a8385471190f8,0xa68643000d686180393187fc00,0x10d838030ccc00980f4c1f9b300,0x10c1b80309cc00b0345471180f8,0xa4664c010d4664242c260632c6,0x10c638030f0c00863353676001e,0xa4664c010d46e6242c26063284,0xa4664c010546e6242c26063285,0xa4664c010d44e6242c26063286,0x10c1b81308cc00b0385471190f8,0x1198300e1cc460988f4fe003300,0x1043b80308cc00b0385471190f8,0x104e38030b0c00a62353476401e,0xa4664841094664242c2606b2c4,0x104e38030b0c00a63353476001e,0x199e1c0c0c4789e8c4ce003300,0x12c0608016d2c4b023577701020,0x106638034306002723c0469f01e,0x104e38030f0c00863353476001e,0xcc04c0d071064c01060a666c06,0xcc04c0d07106cc01060a46e844,0xd80481d0e00d986c0a431a0c20,0x103c3a035800c00f0798c039df8,0xcc04c0d07106cc21060a666804,0xa4664c010d47e6640c06063300],
[0x10f03062e6003c0e60070effc00,0xa49e47018151e5850c0181c01e,0x105c38034606004f07a00f381f8,0x105c38034606004f27c00f381f8,0x121c2c00fe063f8007070001df8,0xfc6e001e00fc3e60070e39c00,0x111c1503800bc00f80078e01df8,0xcc0cc0d071064c01060a466c06,0xc81c81d0e10c58020a437b8020,0x107c38037800c00f87180039df8,0x105c38034e06000f27c00f381f8,0x126060808508da29c02037c0c26,0x1260600c8b096259c0035ee40c0,0x1260604082896a15811058ec805,0x1230621084c89a2f6480909ae20,0x123062008708e239608086e4c1e,0x1230620084c89a0f6480989e118,0x126064008b01785ec3935980300,0x1260604082c96217c01058e4c06,0x1260604482896215c01158e480d,0x1260600c8509c229c00370d9c20,0x1260604482896215c01152e4806,0x14c0408c9610a706205871200e6,0x1230621084c89a276084909e138,0x1260600c8b096259c0035f803c0,0x1230621084c89a27608490bf018,0x1230621084c89a276480909e138,0x123062048588b22d218090ae031,0x1230621084c89a2f6480909e038,0x1221e2008b0962594380a160fc0,0x1232620084c8ba276480909e038,0x1232620084c8ba276480989e018,0xcc24e2104d05cc00460a07cf00,0xcc24e2104d05c881060a05de20,0xcc0ce25059074c01060a075601,0x120c6200918a324d388063c01a9,0x130621cc0fcc63074330e060000,0x12186200930a621f3380679b300,0xcc04e2101d05c901064a01ed20,0x120c6200918a2a4d318071c01a9,0xcc24e3104d05c881060a05de00,0x120c620081ca1a47388471a00f8,0xd80484d0b00f986c0b019e0c00,0xcc04c2101d05cd01060b03cd20,0x1206620084ca1a672c8079e001e,0x120c621090ca1a47388471a00f8,0x120c621090ca1a47148071c10f8,0x198020bd07268046c3b019600c0,0x120c621090ca1a4f388071a00f8,0xd804c4d0b00f926c0a019e0c00,0xd80484d0b00f9a6c0b01960c00,0xd824c6108c0d9b0c0a00f1d020,0x1206624090ca1a673c8059e001e,0x5884c0c0f0079a6c0a01960c00,0x120a620090ca1a47388471a00f8,0x1203e200960aa271238047190f8,0xd824c1d0e00d986c0a031a0c20,0x120e620090ca9a473c80796001e,0x1203e200950ac27123804f180f8,0x120e620084ca1a472c8079e001e,0x120e620084ca1a472c9059e001e,0x1288608013d26498334f7f80000,0x419923ca3d264e10073e003300,0x12c2608015d2c4b0275b7700020],
[0x12c8608007d26498334f5f80000,0xcc24c2104d05c881060b01dc20,0x4c24c2005d05cc81060b01ec20,0xd884c4d0b007926c0a019e0c00,0x1230620087089a396080c0e4c1e,0x10f03801e60cc00e07070effc00,0x1230620084c8e22f2480c0be018,0x1260600c8e09c271c00368d8c26,0x126064008b01985ec3c35980300,0x1260600c8b08e259c00358fcc00,0xc81cc410b10e5a020c01f60cc0,0x114c1182b820c60007870039df8,0xcc24c2104d058581460b03cc00,0x110c1602e020c0c060070e39df8,0xcc0cc25059074d01060b035401,0x11987000c306611ec083619b300,0xc81c84d0b10e5a020b01f78000,0x1618033333101e00f00f061bfc0,0x1230620087087a394380c0e3cc0,0x119830330f0418868f4fe000cc0,0x11867000c0c29946c030396001e,0x118c7000c1c61946c0a029c10f8,0x118c7010c0c61946c0a029c10f8,0x11863040c4c61946c0a0396401e,0x1119f00083cc62998033e01b300,0x1618073333101a07f000061bfc0,0x118e7000c4c69946c0a0196401e,0x126060488b096259c01254ec405,0x123062008548722d4881c0b3601,0x126060488b096259811254ec405,0x983dc020e26004ec0a031c01f8,0x126064000bd0e45903c05ee40c0,0x983dc020e26004ec0a031a00f8,0x11e0301fc1c1c07038387ff8000,0x3cc798007c0f80e0767cec6000,0x907d80e1c2c00998033e01b300,0x907d80e1c2c00994033e603300,0x989dc420b248046c0a019e001e,0x11867000cc078146c083187b3c0,0x1181f000cc078158c48c0658fc0,0x14c01863e603000e07070effc00,0x11f03062e6003c0e00070effc00,0x11837000cc478150c0880a71b89,0x117030623e00390e1f9f0039c00,0x14f018626630000e07070effc00,0x1181f010cc078150c4880659ee0,0x1260600c8b098259c0035f98300,0x1230621084c8c2276480c09e138,0x1181b010cd078150c0880e58ee0,0x1230621084c85a2f4880c0bae20,0x1083f000cc078158c4880658fc0,0x103c7000c618350a60e030315a9,0x10787000cc18641ec0c31863fc0,0x1031f000d818a5300383c0c50f8,0x1230621084c8c22f6480c09e038,0x1212620084c8c2272480c0be038,0x101e7000c30a1d0670b01860cde,0x10367000d8089d061c8ca01cc1e,0x10367000c3089d0650e0381cc1e,0x1212620084c8e2272480c0be018,0x103c7004c618350c60e030315a9,0x1083f000cc07a150c4880658ee0,0x10367040c3181d0660e0381c0de,0x103c7004c618350c60e022315a9],
[0x101e7100c3181d0630b09980cde,0x1007f040c0db05c00c8c267cf00,0x10367040d8181d060c8ca01cf1e,0x10367040d8181d061c8ca01cc1e,0x103c7010c6181d0644e02819cf8,0x118670000f078146f0a318780c0,0x101e3100d3181d0630b09980cde,0x103e7000c3181d8630f01800cde,0x102e7000d8181d260c9cc01cc1e,0x1023f000d818a5300383c0c50f8,0x102e7000d8189d260c8cc01cc1e,0x100ff000c4db05a00c8c067fc00,0x7998cd83e87981c0301863300,0x118670000bc71960e3b018e00c0,0x1306600c1b0f03c1500f381c0c0,0x126060608989324dc0185af4041,0x1181f0100cc7815074a80e58220,0x1260606088c91a47841856bd020,0x1181f0100cc7815034a80e78200,0x126060608989324d41185af4041,0x1181f0100cc78150b4ac0678200,0x1260606088c83a47c01856fd000,0x1260604c8b096279d0035878c00,0x307998c78ca9b01100c3867000,0x1260605088c91a4fc41846de020,0x1260604c8b096239d003587cc00,0x1998c3cc3df87e000001e7b300,0x87c13e101f9c000c7c70001df8,0x1181b0100dc78150f4ac0658200,0x1182f0000d878150f0a80c70609,0x307943dbc2f800100001e7bfc0,0x1248600c8b096259900358fcc00,0x1268600c8b09e259d0035878cc0,0x3879c3dfc3f800000001e7bfc0,0x1182f0000d878950f0a80c70209,0x11e0701030c19856332f6160300,0x11e0301031c19856332b6141220,0x123062008388aa2d6088c0aba09,0x1182f0000d878952f0a80c70201,0x1260606081c91a0fc01856dd020,0x1183f0000dc7a150f0a80658220,0x30781bc78ca9bc1500c3804000,0x1230622081c8ba1f5080c07de00,0x160641c023d81d863cfc0000cc0,0x160641c023da1d063cbc8060cc0,0x160641c023ca1d067cbc8000cc0,0x160601c013d81d067cbc8000cc0,0x160601c013da1d063cbc8000cc0,0x162640c023d81d063cbc8180cc0,0x1260644088c1783ecccc469c000,0x123062008348b22b6088c2b3a01,0x12186500a0c4789e7c3ce000cc0,0x1250640081c1f83eb8d80f38000,0x1270640081c4f83ef8f80039c00,0x12706400a1c0f83e78783039c00,0x160640c093ca1c87803cf800cc0,0x161847008cc07e060c0c1e7b300,0x16c04070e0c31c266060a06701e,0x1260607088c91a0fc41856dd000,0x123062048388b22b6088c0b3601,0x160641c083ca1c87803cf800cc0,0x161807004cc87c070c001e7b300,0x4cc107c1fc33bc1f8070e00000,0x138020c3cc0260988343f800cde],
[0x1461cc013301e0663c3c618001e,0x160e46009b031cc01363a60401e,0x169843008cc07c070cc01e7b300,0x1036460098cae7c01c03260401e,0x1212620082c8ba276088c0bae20,0x120c6200898a324d188063c01a9,0x101e470083c7e79830300618cc0,0x1232620083c89a27608cc09af00,0x10c641c083cbe4f980038600cc0,0x101e070043cfe59930000618cc0,0x1033c60087cf3f0e601830c6000,0x1c0606c060ca1b797c008000cde,0x1c0606c180e21b61700c9800cde,0x1c18030d832861e1f0031860cde,0x1c0181b1e028801e1f6cb81cc00,0x1c600c0c0f2060663c3c679801e,0x1c0606c180e20361700c9818cde,0x1f0001b060c898c6536cb80401e,0x1306618060c89b071360a06701e,0x1306600c780a83c1500c381cc1e,0x1301e060780a23c144030ec50f8,0x10bc38031e0c000e1f073e39c00,0x1d8000cc3c2600660f0f1e7b300,0x1c180631832263074330e000cde,0x1c06018d80e09bc1500f3e67000,0x1c060781e02880c65303266701e,0x1c06060de02880c65360a06701e,0x11e070000cc1e0783c3c679801e,0x1c180631832203074330e060cde,0x1078043d8ce99999cc00061b300,0x11e010cc33e618180f0f6183300,0x1c6004cd8c29801f030c1e7b300,0x13c0601c1e03c0f07867ce001f8,0x1c0605c180e21b61700c9800cde,0x1c18070d832861e1f0001860cde,0x1c0605c180e218787c0f9e00cc0,0x1c180701832861e1f0031860cde,0x1c0601cde02a00787c33e60001e,0x1c601c0c0f2060603c3c679801e,0x1c18170003c81867330c1e7b300,0x1c18070d83280187c30c1863fc0,0x1630423018c89d065cec200401e,0x1f00017060c89bc1500c381cc1e,0x1c18070d83286187c3301863fc0,0x1618430c0f18641ef0f31860000,0x11e07000c0c1e0783c3c679801e,0x10781c0cfc3981800c0c1860cde,0x101e17003f0e601f0f300618cc0,0x11e0700ccc01e0780c0c679801e,0x1c18070d80e819e1c030186331e,0x123062008708e339e00306e3cc0,0x1603c38006d8c53063e308c5020,0x162642c013d81d067cbc8000cc0,0x16604c0c3301e01e3c3c6180cc0,0x16c0487060c31c266060a06701e,0x1206624088ca1a671c8059e001e,0x160649c003ca1c87803cf800cc0,0x1461dc003301e0663c3c618001e,0x160e4e001b031cc01363a60401e,0xb03f8001e00fb018078f039c00,0x1260600c8b09625fc31058e40c0,0x1230e2008588ab2de00812b3a01,0x1232620084c83b27e008189af00,0x1780408cc606a170c4a007190f8],
[0x1232620084c8bb27e408109ae20,0x178040b0c0c2994650a0396401e,0x178040b0c4c61966c0a019e001e,0x1232620085c89b27e004109ae20,0x178040b0c4c29946c0a0396401e,0x46190bc8bd96780101358e4000,0x160c4380c618350c60e030315a9,0x178040ccc306611ec083619b300,0x8cc161d01e3c4019860c039df8,0x160c4380c618350c60e022315a9,0x178040f0c0c6186650a0396001e,0x178040f0c0c29946c0a0396001e,0x160c4380c618350c41e030315a9,0x16064380c3181d0650e0181cf1e,0x1262606089c91a57c814469c020,0x178040f0c0c2994650a0396001e,0x126060488b096255c2104ae404d,0x178040f0c0c29866c0a0396001e,0x17800070c4c61946c0a0396401e,0x126060488b096255c21158ec405,0x178000f0c4c61946c0a039e001e,0xb06398218009b011063a66701e,0x16304230d8181d06108ca01cf1e,0x178000f0c4c61966c0a019e001e,0x99811cd20f860008343980331e,0x160c4380c618350c41c130315a9,0x178000f0c4c29946c0a0396001e,0xb30187c07cfc30180070e39c00,0x160c4380c618350a60e030315a9,0x1601c380c0d8c52860c406c50f8,0x1700c0e0c186314cc0a131c01a9,0xb1825c260001b07430c980331e,0x170240e0c0c61946c0a431a00f8,0x150840b0c0c61966c0b019e001e,0x16064380c3089d0650e0181cf1e,0x178240e0c1c61946c0a031a00f8,0xe6030cc0cd806003c3c79e001e,0x10364e0018cae7c01c03260401e,0xb1821ce10cc0307430c980331e,0x1701c1c083cc62998033e01b300,0x81e21ce10cc0367730c980001e,0x1630420cd808a530078388c50f8,0x158840b0c4c61966c0a019e001e,0x160642c0c30a1d0670b08060cde,0x16064380c3089d0650e0381cc1e,0x10784c0c0f1f86660c0c1e78000,0x160642c0c30a1d0640b09980cde,0x86610be08f801802f1f469c000,0x836507220f800c08f9cc01c0c0,0x1601c230c4db05a00c8c067fc00,0x160642c0d3181d8030b01818cde,0x1023ce0006cf1f06601828c5020,0x661f0c003d806003c3c79e0cc0,0x1601c380c1d8c52860e006c50f8,0x100fce0018cc7f061c60a067000,0x819d02e31380068c78b6140220,0x83e26c260021b67730c980001e,0xb982c3203201980c0c01e7bfc0,0x1260e0488b086a55c21058e4405,0x81e503e30380060cc8f61180c0,0x10a648c013cde4f980038600cc0,0x103e4e0013cde69830038600cc0,0x1601c230c4da85c00c8c267fc00,0x83e25c260001b67730c980001e],
[0x109e4b0043cfe59930000618cc0,0x160642c0d31a050630b09818cde,0x1033ce0007cf3f0e601830c6000,0x99812ce20e066008343806331e,0x836407e60301b191c60a01cc00,0x126060608989321dc8104ab6049,0x1601c230c4da85a00c8c067fc00,0x126060608989321dc8114ab6009,0x160642c0d31a058030b01818cde,0x819d03e30382060c38b6160300,0x1601c380c1d8a52860e006c50f8,0x86610be04f801802f1f469c000,0xb0c581e180c3b018060c0c61f8,0x8d841cf80027b194c038603300,0xb30381c07c3c301801f3e39c00,0xb30187e01ccc30180070effc00,0x861d08ec021c108d8b401200f8,0x81bd02e30380068c38f6160200,0x87850cec0207980cc8f001b300,0x1601c270c0ca85c01c8c067fc00,0x863d09ec021c180d8b801001f8,0x81bd02e30382060c38b6940220,0x863d09ec021c180d8b401000f8,0x160603c0d3181d8030b01818cde,0x12706060a1c83a3f78803039c00,0x160603c093181d8630f01800cde,0x9cc161e01e304306060c039df8,0x101e380203cc0307433ce060cc0,0x1262606088c93a17cc10469e100,0x160a4380c6181d0644e03019cf8,0x16084380c3181d0650e0181cf1e,0x1262606081c91a17c814469f000,0x160c038026d81d0654f80819c20,0x130620c380cc0301403c9980cde,0x162042c0c3181d0670b08060cde,0x160602c023ca1d067cbc8000cc0,0x160a4380c6181d0644e02819cf8,0x1630023038c89d065cec200401e,0x162642c0c3181d0640b09980cde,0x9cc1e1e01f300300060c039df8,0x1226620098c89b478c40208701e,0x1226620098c89b479c40808701e,0x12706400a1c0fa3f78803039c00,0x122c620019c93b4fb84080001f8,0x121c630089c83a8f58a031001f8,0x122c228019c83b4fb84080001f8,0x1618030c0fd8641ef0f31860000,0x123c620091c93b0fb84080001f8,0x103c620091c93b4fb84080001f8,0x18581c02133801604c0f1f9b300,0x12186130a0cc1a87700ce003fc0,0x18419c0216380106543869180f8,0x18419c1215380106583871190f8,0xc1984f1832861e1f0031e78000,0x181c070280083e70c0000e39df8,0x160e038023d81d065cec201cc00,0x1403838026d8c52863e300c5020,0x18461c0210f801184330c080f1e,0x107c4c0231e1c78007070001df8,0x184c1c0211b801304661c2c19a9,0x18461c0210f80118136060e0c1e,0x18419c02153801065864c81e0f8,0x18461c0204f801384360c0e4c1e,0x18461c0214f801385360c064c1e],
[0x120e628084ca1a472c9019e001e,0x12486080930a629990209980cde,0x124460408989324d88104af6049,0x18419c12053801065860c03e0f8,0x124460408989324b88104cf6049,0x184a1c0210f801304764c0c0cf8,0x817d072303800465cac271c000,0x817d07230388046ccac271c000,0x142602c033d81d863cfc0000cc0,0x184a1c0210f821304360c0c1cf8,0x18419c02163801065834a900cf8,0x184e1c0210e881185360c064c1e,0x184c1c0211b8013045268d061a9,0x18419c02163801065438b100ce6,0x11c6700060c29cc01360a06701e,0x1318420e4331810643b3806331e,0x1318420e43318106c0b3187b300,0x81fd032303800665cac2718000,0x1318420e5031810643b3806331e,0x10f0401e860f070e60183039df8,0x18419c12153801065838b101cf8,0x1318420e503182194083e060cde,0x1330401e263302309887c039df8,0x1228620082c8ba175080c03ec20,0x1780401c3e07c1f0c7c70001df8,0x184a1c0210f80130472787060f8,0x180e1c0210f801185333a70301e,0x1099c2338009991e4f8c8183300,0x111e700013ca1f00433cf800cc0,0x180a1c0210f8213043238f060f8,0x10f0486201df04ce00070ec61f8,0x10f0580201df00ce18070ec61f8,0x11e050020e3e000e38380e39df8,0x703a61e1e0003c1e0183039df8,0x10784c03030f87803c031860cde,0xf0066001e003bc1e0183039df8,0x703c61e1800c3c1e0183039df8,0xe060c3c0cde078030301e7b300,0x1228620083c8ba1f5080d03de00,0xbc03e021800c00e0778f039df8,0x11e0501e0e26060038380e39df8,0x81fd07230380046ccbc0798000,0x126460408989724dc8104ab4241,0x1228622081c8ba0f5088c07de00,0x10f8480f030f83873c001860cde,0x1264604088c87a47c81046bd200,0xc3849c1601c041e000f1e7bfc0,0x1238620082ca5a177080c802de0,0x817d0b2303800265cac271c000,0x1264605088c95a4fcc10469c200,0x1264405088c97a4fcc10469c200,0x817d0b234380026dcac071c000,0x122c628081ca3a4f7880b0001f8,0x1138700083cc62998033e01b300,0x1238622081ca3a1f6880e001fc0,0x11166040c0c61966c0b019e001e,0x1119f000c306611ec083619b300,0x1506460300c284c18063a66701e,0x11c1c03304cc67001c60a07fc00,0x12784c020cde06060c0c1e7b300,0x11c1c07300cc67001c60a07fc00,0x1506444300c284c18063a66701e,0x1079cc030c1e01860f0f1863300,0x105e700023d81d863cf00060cc0],
[0x150e460304c304c18063a66701e,0x105e700023ca1d067cbc8000cc0,0x1047f00038ca85c01f8f2067000,0x1803ae009e033f0e0078f0001f8,0x1803ae0198033b0e1878f0001f8,0x1076700023c89d065cec201cc00,0x183c380061cdc30f47008001df8,0x189c230181f1c18100c00e39df8,0x107c0c1cfe1e3f8e00000001df8,0x18079202400782e18f00007bfc0,0x180396621e2c000f9f60c039c00,0x182194c243238107b340980331e,0x181397024625000fc72031c01f8,0x18119702c0260046931c18e701e,0xce04b0103107c470030611b3c0,0xc16507030e600465faf2104000,0xc0e483118531700106cb40404d,0xce04b0101d05c5100346940ee0,0x18039662862c000f8760c0ffc00,0x18139702c025000ec73831c01f8,0x1076704023d81d065cec201cc00,0xc0e483518931700106db404045,0xc0ec83118931700116db404005,0xce04b1100d07c5900306140fc0,0xdc0460d0300f8a66360a067000,0xc0dc82d19132700106bb804006,0xc16487110d21f20204fd884c00,0x1898130202e604610bc0163ade0,0x188c118221e3053107e00039df8,0xc09c82d19130700142bae44220,0xc1e483110d21f00301fd880c00,0xc09c82d191307100467a644300,0xc16487110d21f00205c5f040c0,0xc16487110d28700204ff800cc0,0xc09c83d181227101063ae45200,0xc09c83d181327101067a644300,0xc09c83d181327101067ae44200,0xc16407d30061e26ccac2104c00,0xc0bc82d181307101427a664200,0xc0bc82d181307081063a645220,0xc0bc83d181307101063ae45200,0xc0bc83d181307101067ae44200,0xc09c83d18132700102fae44200,0xc0bc82d18130700142fa664200,0x183c160201ecc4c01f070e39c00,0xc0bc82d18130708102ba645220,0xc0bc83d18130700102bae45200,0xc09c82d19134700146bae04220,0x1033c86260033f0e6078f0001f8,0x130c401ee023c00e601f3e39c00,0x187c1c0201f6007007c70001df8,0x1a1c2c0031c7c78007070001df8,0xfc07e07e0e3b8fc7000001df8,0x43c261fe000003e1f78f039c00,0xc30261de000c03e1f78f039c00,0x2079c313c3e000033331e7b300,0xc03f8007800c0ce671f3ec6000,0xa01dc003c3e001833331e7b300,0xc03d8607803c0ce671f3e00000,0x183c061f800f003e1f183039c00,0x113c401ee023c40e0067ce001f8,0xde03c0101c1c180070771c1df8,0x9839c1d3039c000c0c071c1df8,0x983d01e3021c600c0c071c1df8],
[0x983d01e3019c780000071c1df8,0x20f887c9e1c3f000078f039c00,0x4179331c8f80020cc9c469c000,0x41b93c1c1f80010f0a80e78200,0x51984cc43c863e1c0001e7b300,0x433899d81f003c0181f3ec6000,0x3f81fcfc1f87e00f0f1e00000,0x71c5f000fce380e073871c0000,0x863cce30001f87ec7c771c0000,0x18038ce33001f87ec7c771c0000,0x3fa78381c0c3f1f8070e00000,0x447bc012cc38098b3738003300,0x883c8e030163bf100000001df8,0xa0d89e0981c1f000478a819c20,0xa31886c861f0608001b2ec5020,0xa07898c941c66200063a667000,0xa36098c84d8e7000063a60401e,0x46393e1c1f9c000c0c00001df8,0xa6600fc0cde1e063c3c6180000,0x26393e1c1f9c000c0c00001df8,0x433a66187f003c1e0070ec6000,0xa0f898c981c67001063a667000,0xa07e1c040107ce100b09e03fc0,0x186010318c2662070fc0611b3c0,0x198010c1233980864c83e00331e,0x198010c1233980860fc06663300,0x1980103024d8e0e023c0581801e,0x1980107138386006d093187fc00,0x1980107134386006e093187fc00,0x186010198c242a110ec06149b41,0x18601019886632110ec16141b41,0x1860101d8c261a110bc02941ee0,0x1301a4c3b0007a610cc0679b300,0x11821181253b00069883c0c50f8,0x1860101d8c261a110fc06960ec0,0x1860101d8c223a110fc06940ec0,0x1860101d89261a110bc06160fc0,0x198011c133398006cc0f661b300,0x1860101d8d261a110bc06940ee0,0x1980108d2e381888b45887000f8,0x1860101d8d243a110bc06160ec0,0x186090198c2632130ec06141781,0x198010b124f8e080a343990401e,0x1830260306101f00601b28dd026,0x1b0003304f36626033c3618001e,0x1b0001cc43f19a18ccf00603300,0x1818130583251201c031185328d,0x4c7c7c183f383018000007bfc0,0x1b0001cc53f19a988cb08603300,0x1b00019c47f33a3098e00ec6000,0x198000f128f86020b343998001e,0x1b0001cc53e39a18ccb00603300,0x198090c1233118808cc2606b2c4,0x1b02018c46f31a3098e00ec5020,0x1b2000cc43f19a188cb08783300,0x1b08018c43f29a188ce02667000,0x132000cc53f39a188cb08603300,0x198110c1233888808c4ce01168d,0x19811085233980808c49e0132c6,0x19811085233980808c4dc2132c4,0x198190c1233980808c4ce01b2c6,0x198190c1233980808c4ce01b6c4,0x198010c1233920808bc0605af06,0x198010c122b910828cc1606328d],
[0x198010c122b910820dc06263285,0x198010c122f918808cc060632c6,0x198010c522b910808cc0626b285,0x198010c522b910808cc1606328d,0x198010c522b910808dc16063285,0x198010c522b918808cc0626b284,0x198010c522f910808cc16063286,0x19881181233a80068c0fc6670c0,0x198010f12cf0e080a353990001e,0x198190c1233980808c4ce01bfc0,0x198410d120f940808347e840ee0,0x1882108d2e381888b45887000f8,0x198410d121f160808347e040ec0,0x198490c121b940828646e041781,0x118810b124f8e080a343990401e,0x1309a43394041a188ce0207fc00,0x198190c1233918808c4ce01b3c0,0x198010b120f860a033c0791801e,0x11a010c1333b80068c0f661b300,0x198010b120f8602033c0799801e,0x198010b120f860a03350791801e,0x198010cd233980800fc0667b300,0x1980109d2638188034c447c00f8,0x198010f120f860803350791801e,0x1980103924783080a8c80d81789,0x419a5339c04021e8fb0801b300,0x1980102d25383880a8c80781ee0,0x1980102d2d383880a8c807a0ee0,0x119010710cf960808353b90001e,0x1980103d2c386080a3c319833c0,0x1980103d25381880a8cc0781ec0,0x119010712cf1e0808353990001e,0x321a5339c041a188cb08003fc0,0x118190c123f998808c4ce01b300,0x1b00007c58f07aa1900cc667000,0x1882102d2c3818802cc80fa0ec0,0x1882102d2c381888acc80780fc0,0x1830123184e2e2018c60a01cc1e,0x1b0001c043f19a198070981b300,0x180612c190e3e201b04c9800cde,0x180c131189e5a201c03807180f8,0x1860108d86251a0923c029c10f8,0x180e130188e56201c03c279801e,0x180e130188e56221c02c271c01e,0x186010f180e562013cc0279801e,0x198010e120f9c088834469180f8,0x198010b120f960a013c0791801e,0x1980102d2a38188034c80fa0ee0,0x198010b120f960a01350791801e,0x1980102d2a38188834c80f80ee0,0xc8648b100d09ca100a03f7c000,0xc07c5c0802a0461800f9e03fc0,0x1b00007c54f07ac1900cc667000,0x1182102d2b383880b0c807a0ec0,0xd1841cd03027b07433cf800000,0xdc0461d0600f8ce6760c0c6000,0x1b0000cc43f1989980701e1b300,0x89e5b0200c782783fc31860000,0x833f60086033cc0071f3ec6000,0x847f0c09004789e3c7ce000cc0,0x859fc00130599e08fcc001b300,0xc19cf01031e060630301e7b300,0x1119a302b0c987e00c03186331e,0x907c3c24001e27930c01e78cc0],
[0x1980108d2e31188894e006c10f8,0x198010b128f160a013e0381c01e,0x1b0001cc53e39a19c0301e03300,0xc47cac1102386004f8f8003fc0,0x118810b12cf1e08083e0189801e,0x109823027c101f803003186331e,0xcff86061cc38ce6760c0c6000,0xd03cf80060cc73000070effc00,0x867bf030c00781e3f3f6180000,0x1940118007d7c63007870039c00,0x18261c012c386080a370981b3c0,0x18219c010d381880a8748e40ee0,0x18219c012d303880a8748640ee0,0x18231c052c383080a8708a41b89,0x18381c0123398080834ce01b31e,0x182c1c0121b8c080a146b1099a9,0x18261c0124f0e080a0539904c1e,0x10d821338c0c03990f00079b300,0x10c6210f830c0127231041e001e,0x182c1c1120f8c080a043a901cf8,0x10c6214f870c03872310416401e,0x18260c4120f860a0a043b904c1e,0x1858180d433199008cb3807b300,0x18261c4124f8e080a0439904c1e,0x10ce210e870c03a72300416401e,0x1858180c43f19a808cb08663300,0x1059a4338c041a868fb08063300,0x18381c01233980868c4ce0032c6,0x18381c01233980828a4ce01168d,0x18381c01233980868c4ce00168c,0x18c0198007fcc00e0767cec6000,0x13182433b0019a180fc379e0000,0x1301a58383049aa0e08c006701e,0x1870180c46f31a2898e00ec5020,0x18231c012c287082a8708c41789,0x18261c012c287880a370981b3c0,0x18219c010d285880a8748e40ee0,0x18231c052c287080a8708c41789,0x18231c052c287080a8708a41b89,0x1846180c58d0faa0e08c2667000,0x1047a58287041aa6e38c2067000,0xc03ce61180fc03e67070e00000,0xa21e4c083320078838fe060cc0,0x10f0201fe000c0ce671f3ec6000,0x10f0007de60fc0ce67070e00000,0x1846180c58f07aa0e08c2667000,0x1099a2338c0a031f4c00e01b300,0x1858183013f1e206c3f01800cc0,0x1858183053e3e206c3b01800cc0,0x182e1c0108e8e0809363d80401e,0x1858183013e3e206c3f01800cc0,0x1198023f0f1c1c860c4ce000cc0,0x114c201eb8200630078700ffc00,0x1198023f0f1c1c860c40e060cc0,0x18219c010e3118809478c6210f8,0x11e000ffc1c7c1f038380e38000,0x10cc099ef800fc3e00070ec6000,0xc2648cd4009991f8c40e01b300,0x819e430a0310138439341e001e,0x10cc219e7830003e1f070ec6000,0x18381c0103f198808c4fe603300,0x10e608cf3c107a1fc030061b300,0x118383e3f001f87e38380e38000,0x11cc019ef800fc3e00070ec6000],
[0x1870181c47f33a3098e00ec6000,0x180e1c0108f160809363d88401e,0x4cc219ff800003e1f070ec6000,0x18c038021800c0f05778ae01c38,0x1cc099ef800fc3e00070ec6000,0x18c038021800e0f053782e21c18,0x18c038021840c0f0474aa8018e8,0x18c018121800e0f05378a621c18,0x194001e101f700301f9f0039c00,0x18c038121900c0f05378ae00c38,0x1078183053e3e206c3b01800cc0,0x1900066101fc003060070effc00,0x1076240f830702c6d39c000401e,0x1059a4338c041b1e4f708003300,0x1047a58383041aa6e38c2067000,0x18c038021800b8e658733823018,0x10f0601c1e30c0ce671f3e00000,0x1980300e3001a1e0f02c0e60e18,0x18c038061800d0f054592c11421,0x18c038061800d0f054592e11c20,0x18c0b8021800d0f055782c11829,0x18c0b8021800d0f254782c11823,0x18c018061800c8f0543aa811023,0x1059a4338c021b1e4f708003300,0xa58643090320218a3c319833c0,0x1386220fc00260e08343e003fc0,0xa58641890720a0ca8c80d81789,0xa58641890720a0ca8c80b81b89,0x105e210f8c04621ecff00000cc0,0xa4a640c90322206a8c80781ee0,0x18c0b8021800d0f2553aa811025,0xa41e46090320228a0e03039cf8,0x18c0b8021800d8f0553aa811424,0xa41e46091320228a0e03019cf8,0xa41e43094320238a0e0381cc1e,0x18c018121800b8e65873b023018,0xfc207fe60300ce67070e00000,0x1b0020b260029946533cb90001e,0x1079a433b0019a783fc31860000,0x1b0020b260029967433c990001e,0x1999c3130c7e060c0c0000001e,0xa41c47090328218a0e0381cc1e,0xa0a640c90322206a0e00ec60f8,0xa4a640c90322206a0e406c60f8,0xa49e47090320218a0e0189cc1e,0xa49c47090328218a0e0181cc1e,0x10fc201e660300fe7f070e00000,0xa4364c09032025085c15071b89,0x18c238021800b8e65c73b003018,0xa4664c0807202448ac0606b685,0xfc207f660300ce7f070e00000,0x1b0021c260007a984f33e603300,0xa46648c903202608cc060e30de,0xa4364c49032025085c05071b89,0x18c0180a1800d0f05449a811465,0x1b00231202c9806730076759220,0x1b00231202c9802f300b6759220,0x1b00231202c9806f30076758220,0xa06e4c090320a448ac06263285,0xa4664c0903200668fc36063300,0x18c0180a1840d0f05469a811065,0x18c0180a1840d0d25478a811065,0xa03e4c09032225083c05858fc0,0xa42e4c49032025086c05071b89],
[0x1b02230202c98067300f6778300,0x18c0180e1800d8f05478a819822,0x1b00238220c8c137148308ddc20,0x1b0022c21308191f038c801bfc0,0xa43e4d09032025087c05058ee0,0x18c0180e1800d8f05479a811026,0x18c0180e1800d8f05479a811822,0x1b0423020189806d300e2b70609,0x1b04230201c98067300b2f59220,0x1a01a7024c106279330079e001e,0x1b002272380819a713e0006701e,0x1b04231201c98067300b6759220,0x1b04231201c9806f300f6758200,0x1b02238220c8c137188308ddc20,0x1b01a30203098079300f79780c0,0x1b06230200c98067300f2f59200,0x1b2022c22308191f03cc0183fc0,0x18c021808720e700601c1ee3cc0,0x18c0218085a0b70060161aaba01,0x1181c3000d079956f0a80840226,0x1b0020c060ca1b194c30e00331e,0x18c0206091a2370018454d061a9,0x18c0200c9622c70003547100ce6,0x18c0206091a2370018454b061a9,0x18c0380019c338f07878f0001f8,0x18c0200c9611a706005471180f8,0x18c0218085a0770060161aaba01,0x18c0218085a06f0060151caba01,0xa41e4c09232426083c05838fc0,0xa4364c09232426085c15031789,0x10399c0123f198808c4fe003300,0xa4364c09232406285c15031b89,0x487c8cf201382998030981b300,0xa4364c092320a6086c15031789,0x18c021e087e03f3060070e39c00,0x18702460c1e43ec098800039df8,0xa41e4c09332422883c05019ec0,0xa07e4c090321a608cc06663300,0x18601c020f3801803c33799801e,0x18c0b80a1880c8f05478a8090a6,0x18c0b80a1880c8f25478a8010a6,0xa4264c09232426083c45018ee6,0xa42e4c092324a6086c15031b81,0xa43c4d09232626083c05018ec0,0xa11e4b09032023893c0591c01e,0x18181c02133800e08c4be0032c6,0x18601c0209e841802b3457a02e0,0x18601c020b7081822a1d54e4085,0x18c0380013cc18b8635cc0070c0,0x18181c02133008e08a4de013685,0x18181c02133008e08a4dc2132c4,0x18181c0212f800e08c4be022f06,0x18181c02127800e28b4ce013286,0x18181c06133808e08a4ce013685,0x18181c06127800e08a4ce0132c6,0x18181c06137800e08a4ce013685,0x18601c1209e841802b3057a02e0,0x18061c023438013853e0066701e,0x18181c02133010e08d4ae00b685,0x18301c02233081c00f9c067f0c0,0x18601c42073019802c0f58fcc00,0x10c1c1c3030c18e63f707860000,0x18181c06133010e08c4ae00b685,0x18281c020b3099802c1f7878c00],
[0x18c0184213301898604fc6870c0,0x1061c4c3800e187f330c79e0000,0x18181c06137010e08c4ae203285,0x18281c02233081c00f9c067fc00,0x18181c1211f040e0834bd001ee0,0xc2648cd20119a1f80701e1b300,0x18c0184013cc989e634cc087000,0xe0182fcc305e198b3c30180000,0x18620c2208f82190233047833c0,0x18221c020af801902b344f802e0,0x18c0180e0f221878703fe660000,0x18c0180e1631030054586900cf8,0x18601c1205f101801b23373e020,0x18301c4207f800c68c0fa667000,0x198030302cd81966b070807b300,0x18221c020af821902b304f803c0,0x18621c020ae821902f3047803c0,0x18601c2203b0818025164cee001,0x18601c42073101800f2c1fe0cc0,0x18601c0a097081822c1c54e408d,0x18381c0203f80066cc0f661b300,0x18601c220bb0818025165cac209,0x18601c2603b0818026164af6041,0x18c0184e173103004c5c5904c1e,0x18181c0e13f800e08c4ce603300,0x180e1c8218f800989343d88401e,0x18301c42273801c00f8c067f0c0,0x18601c0e097081802c1c54e40cc,0x18181c2212f020e08347d001ee0,0xb1838d9827020e9b9808c5020,0xb603b1982702388f83201c0c0,0x9982cd8c252216c7c41140300,0x701c13f840c0098605cc6070c0,0x166057330107a5910032704c00,0x9e03f19c2782188fc30000cc0,0xb60371982702388f83001c0c0,0x13605731810fb198003a01cc00,0xbe03f18c278218cf830000cc0,0x18c0018e86031f066078a8010f8,0x1830060e860c1fc0071828ddc20,0x18c001b280c2e7186063a60401e,0x18600cc203d987860c0c79e0cc0,0x18180732c0c667e00c00061bfc0,0x1822060e860c1fc0071828ddc20,0x182606c280cd8479400c9980cde,0x18a000f280c3e7604c0f9e00cc0,0x9b82ad8d258216c3c00940220,0x9782f188e51a38ccc001800c0,0x8f82bd8b24e206d3e00064000,0x1e18fc2cc0679f80c0c0000cc0,0x17807f23309807f0c030618000,0x11e07f24c06629fc0000600cc0,0x87834c932460c6a3e00004300,0xf803fcb0e660663c0f0000000,0x1130066087fc00f000070e39c00,0x1f87f0ac2981994c030618000,0x1606420ccc1c1d800c4c601bfc0,0x9e03f19c259a188cc0001801e,0x1186420f0c04789eb3738003300,0x1186420f0c047998b3f0001b300,0x1a0c078201cfc0ce7f070e00000,0x33c407f980cc00e0767ce00000,0x10cc401e9800fc3f8067cec6000,0x118c421f1818c53060e00039df8],
[0x103c481f6003c4c0181f3e39c00,0x8d835d90e51a2898c00106020,0x1660409cc6183c4ec0a031c01f8,0x1660404cc3191c26c09018e701e,0x160c421cd8183d0e188030ffc00,0x18cc198201e3c00e1f67ce00000,0x118643030c047998b3f0001b300,0xae03bda3247ac053832004000,0x1198403f3001f87ecfcf6180000,0x114c401e3800f93e67e700c6000,0x1126420e1c04789eb3738003300,0x1f86f1ac2b801f0c038660000,0x1cc0198007f0c00e0767cec6000,0x1b80036209e60070c7a701001f8,0x1b8001f220e060e08f4fe000cc0,0x63c407e3800390e7fe73000000,0x798fc1733e00660f030003300,0x18602c0c0fc787863c3c1860000,0x9783cd91e61a60a8c00840300,0x12e07b127ec64c18013001cc00,0x98370603006314cd8b803005a9,0x98370603046314cd8b801005a9,0x989f07030061946ccac210401e,0x98670c0301e05063033187b300,0x9583cd92e43a60b0c01021220,0x9583cd92e63a60b0c41001220,0x981f060311e0540143807190f8,0x2f87b1a72c60c760130604000,0x97833c97256226a3c02104000,0x98c71800198c53060e00c315a9,0x8d8580e11019959700f8640300,0x8d8580c0101b951700b8620220,0x8c1d8300400f947432c9884000,0x98670c000ca651870b00618cde,0x981f03018089d061c8ca07fc00,0x83c460e8000dc364478a819c20,0x80dc78280031cc6141b2ec5020,0x981f03014181d061c8ca07fc00,0x98670c01018651870b08018cde,0x831c632800a87c01303266701e,0x98670c010d8659830f00600cde,0x981f03014181d260c9cc07fc00,0x981f03014089d061c8ca07fc00,0x80dc78281031cc6181b2ec5020,0x8c1d832040f03c1500c381cc1e,0x81e4f0200c6619e3c3c6180cc0,0x831c63284007c3e6063a667000,0x8365e02040318d85c63a60401e,0x8c1d8321001f947532cb900000,0x79bc0c33c781e0cccc0003300,0x8c1c1f280027c1f403cf800cc0,0x829c632800c1f066060a06701e,0x829c632800c1e266060a06701e,0x829c63280089f066060a06701e,0x8a8407e80031cc7800f3e67000,0x829c472800c1f066060a06701e,0x8a1c1f2800c67184330e000cde,0x1f8f0c33e660663c3c6180000,0x887c7c280099e660c001e7b300,0x8c658c200c3e1990f706618000,0x8c1d83214017967433c9900000,0x9b0703020ca85c01c8c201cc1e,0x998730003d98466c0c31863300,0x98670c030ca651870b00000cde],
[0x98c700c2808a470072337d9020,0x9a8707020db05c00c8c201cc1e,0x98670c020d8641e303379f8000,0x98360442818344a18383df0009,0x9e070300cce85401c2c071801e,0x8c670c090ca64998030e000cde,0x8c659c200c3e3190f706618000,0x8c1d8e21101db064734b100020,0x831f030a40299c06cdc060401e,0xa60300e030186003c3c679801e,0x81e630d4001e199cc33618001e,0x1fe30c0f08619fcc336180000,0x8c1d8e21101d90f4334b100020,0x8f0580e040379d1540b2e04200,0x81e5b0240c660790f3061180c0,0x8f0583200c3e3c1530c3e00c00,0x81bdb024206386f0f306140200,0x81e530c400e62793300618001e,0x8f0583204c36261430c3e80c00,0x8f0583204c361e1431c1e00c00,0x8f0581a044371d3500d2c04201,0x89e530e800e62793300618001e,0x8f0583204c361c7500f3804000,0x9e0503e0c0665400f3c21180c0,0x8f05832048361c5500a380c04d,0x1c841c060c562986320800031e,0x851d8300401f987239019e0000,0x307e0cc630a636170038603300,0x79bc0ccf0781e0c0c0186001e,0x1e1b03c371e05401c2c01040c0,0xc19cf0c0318661e303079e0000,0x861fc0c0c0781e0cccc000331e,0x1e1b03c371e85400c2c01040c0,0x1818033120e78018fcbf0018000,0x18600c3180fe001830036183fc0,0x18380c0da03980864cc0180331e,0x9e0503e0c0663a01f2c0700c00,0x1b0001e019f33b018078f0001f8,0x9e0503c0406e7a00f2c0704c00,0x1980214118207d001f8fa07fc00,0x79833f33181e06f0f00003300,0x9c1d0f210059f063c701878000,0x186028004c087f8030001e7bfc0,0x8e1582a040363c1500c380c84d,0x8e1582a040363c1500d380c845,0x8e1582a04036bc1500d3804845,0x8e1582a04036bc1510c3a04805,0x1059f000c31c1d803070181b31e,0x130381e39800fb018078f039c00,0x1183e0803600f87ed8b80f38000,0x889d87208027b87600c7880c00,0x1261cc010f386000333379e001e,0x8b4582e04035bc150073624120,0x33c398219c0c00e077ffe00000,0x33c39801fccc00e0767ce00000,0xde05c0001e03980383871c1df8,0x1918050d602b84064c0c980331e,0xb0c3862084c1305056088cd0a5,0xb0c2866180c1307046088cd0a6,0xb0c2866184c1307046088c50a6,0x1c100e010612a6800334b100cf8,0x1c100e0107126680132cb904c1e,0x1c100e0103526680132c9704f04,0x1c100e0503126680122c950ca46],
[0x1c108e0103126682122c9504b0d,0x1c108e0103126682122c9704b06,0x1c100e0103125e80102b9904306,0x1c100e0101d2468010288f041f8,0x81e20f23028011fcc3061180c0,0x1c100e010652c6840538af01c30,0x836217260201b198f60a01cc00,0x1c100e1103d21e80182397261c0,0x1c108e010612c6860438ad01872,0x833a19e6020c30f9f60c0c6000,0x1c100e010692ce800639ab01821,0x83601bc60c8ff186360a004000,0x1c100e0506d2c6800638ad09822,0xb0634320c060181c030611b2c6,0x1c100e0504d2c6882038ad01c38,0xb0634320c060181c0302312686,0x1c100e0d0592ce822038a911032,0x1c200c1d0b059d0670a88858300,0x18219c112d34381070a88060ec0,0x1c100e1105d25e80102ba724220,0x1c108e090592c6822038ab11038,0xb21b60e23038061b04c800331e,0x1c4011300ceb8106f08f001b300,0x1c40093d1c099e06b0cc0603300,0x1c40087d140b1e06e09c0667000,0x1c200c2d0a15870004709621ee0,0x1c60083d0c099e86b08c0663300,0x1c42086d180b1e0ee09806c5020,0x188190f0b3307b81300c6798000,0x1c100e4107d26680032c9f80c00,0x1c308c190614c74240588c019a9,0x1c210c350855870440709a032c4,0x1841987158381900e09c007f0c0,0x1c140e4105d23e9020279f80200,0x1c20148007e538b06787b006000,0x1c2004e101c5f970678780c0000,0x436260d83f003c1500c381cc00,0x78630cdf0c60000303079e001e,0xcc0383180c303c1500c381cc1e,0xcc038c183001b074030e01b31e,0xcc0383104c303c1500c381cc1e,0xc0637014c00181f0f0079e0cc0,0xa2c66008192d70021577101828,0xe1c03fcc1c6398ef8f80000000,0x1c108831509c04185315b90680c,0xc305180c13420301898c05d0e6,0x582dc083166106030286141e70,0x16060cc03f078166cc8f0018000,0x10e188f2c3c787e000001860cc0,0x3838f1dce1fc18000000001df8,0xa30660082930f02142ca464a0d]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_0 : List (ℕ × List ℕ × List ℕ) := [
(0x291b26010a8d9821c2c19a9,[],[0xe6b16a4a0e62906208114c0015,0xd7314b48cc0390a8105148002a,0xe6b16a4a0e6290620811540055,0xd7314b488a138c8830114c0068,0xe6b16a4a0e629062081158006a,0xe6b16a4a0e62906208115c0071,0xd7314b488a138c883011540078,0xe6b16a4a0e2314830051480085,0xd7314b488a138c883011580095,0xe6b16a4a0e6290620811600115,0xa5a5ae60cc0390a8105134012a,0xe6b16a4a0e6290620811640151,0xd7314b488a138c883011600168,0xe6b0a702146590620a51640170,0xb525cd620e2314830051340185,0xe6b16a4a0e62906208116c022a,0xe6b16a4a0e6290620811780268,0xa4a18e6802b3904628c6b40285,0xd7314b488a138c883011780415,0x9521cc698e50888058c6b4042a,0xd7314b488a138c8830116c0485,0xe6b16a4a0e62906208117c0605,0xe6b16a0a507314831011800621,0xe6352a11905190e0584ee40622,0xd7314b488a138c8830117c0628,0xc735491006b41c86284ee40681,0xb525cd620e6290620811600815,0xd7314b48cc0390a8105134082a,0xb525cd620e6290620811640851,0xa5a5ae608a138c883011600868,0x5381cd62146590620a51640870,0xe6b16a4a0e2314830051340885,0xe6352a418e51048302c6980911,0xd7314b488a119d040191580915,0xd7314b48cc0390a8105120092a,0xe6b16a4a0e6290620811900931,0xe6352a40480308672ac5f40938,0xc7354941cc520c4102c5f40945,0xc4254d70023594463906340946,0xa6b98848027594c2190714094a,0xe6b16a4a0e6290620811980950,0xe6b16a4a0e62144100d0640951,0xb635c950444018674151980954,0xc5b52e51c0810cc12151980958,0xc7354940c40390262ac6980960,0xd7314b488a138c883011900961,0xc7354940c40390262ac6900962,0xe6b16a490602a0e20991580968,0xd7314b48480388a830d0640970,0xe6b16a4a0e2314830051200985,0x93a0c21b5c12b1645010440986,0x74a046190aa72d8d081044098a,0xe6352a418e51048302c6900991,0xd5390c48963098a03907140994,0x8625aa71967088a01906340998,0xe6b16a4a0e6290620811ac0a0a,0x50814b610473250d70d0500a60,0x12816a634ce1212438d0500c11,0xd7314b488a138c883011ac0c84,0xe6b16a4a0e6290620811b40e00,0xe6b16a4a0e6290620811b80e01,0xe6b16a4a0e6290620811bc0e02,0x5311cc024e81896a0b4d100e04,0x62918e028613ac49434d100e08,0xd7314b488a138c883011b80e20,0xd7314b488a138c883011bc0e80,0xb525cd620e62906208116c102a,0xb525cd620e6290620811781068,0xc735494002b3904628c6b41085,0xb525cd620e6290620811ac110a,0xa5b0a1010473250d70d0501160,0xe6b16a4a0e230064095130120a,0xe6b16a4a0e6290620811d01228,0xa5a5ae608a138c883011782015,0xe6352a418e50888058c6b4202a,0xa5a5ae608a138c8830116c2085,0xb53025034ce1212438d0502111,0xa5a5ae608a138c883011ac2184,0xd7314b488a138c883011d02405,0xd7314b490c138c081151302484,0xb525cd620e62906208117c3005,0xb505cd62507314831011803021,0x9509cc69905190e0584ee43022,0xa5a5ae608a138c8830117c3028,0xa4898e6806b41c86284ee43081,0xb525cd620e6290620811b43100,0xb525cd620e6290620811b83101,0xb525cd620e6290620811bc3102,0xe600a6224e81896a0b4d103104,0xc700c5228613ac49434d103108,0xa5a5ae608a138c883011b83120,0xa5a5ae608a138c883011bc3180]),
(0x330271105a0f30086141ee0,[0x22538e32240d,0x4142923238e0,0x221a1c051127,0x674810162845,0x417292369c04,0x1233804163905],[0xe6b16a4a0e6290610091680254,0xe6b16a4a0e62904100c8dc0688,0xe6b16a4a0e62904100c9c806c0,0xe6b16a4a0e6290031051ec1051,0x93896a191ac2a1c10188d41803,0xe6b16a4a0e6290610092802128,0xe6b16a4a0e6290610092842214,0x93996a191ac2a1c1008a2c2a04,0x93996a191ac2a1c10088d42a08,0xe6b16a4a0e6290620812883011,0xe6b16a4a0e6290610092a03210]),
(0x4331c030e1802313469f01e,[0x64501072b52b,0x834012a6ace5,0x83401496ace5],[0xe6b16a498a4120e100cf600164,0x52250602d4209d83734ccc0185,0xe6b16a4a0e6284041891940241,0xe6b169520e620c41014f400243,0x52250602d420b0e36b8ccc0245,0xe6b16a4a0e62840418919c0291,0x1035c51a488399425b10500415,0x93b9a2098a30218a22cb880425,0xe6ad462b0610248241c7700445,0xb539ac39848484032146e80461,0xe698ac5906101d424a06980505,0xe698ac5906911d410206b80524,0xe698ac59d4920c410205600560,0xe698ab61d43104044a05780641,0xe6b16a4a0e6094831011a40960,0xe6b16a4a0e6284041891a80981,0xe6b16a4a0e628c410111b009c0,0x3114ca61d6e684044a06f40a41,0x312d853990e684045251140a81,0x7329682b12e68c410109941013,0x1035c51a488399425b10cc1015,0xe69c0a484851898832c9b81025,0x62a5041a96101d827346b41045,0x62b9a41b16911d4102075c1064,0xe6b16a4a0e6284041891c01091,0xe6988a495874040312cb401860,0xe6944a4b0871840832c9e81881,0xe6b02b52507314831011c418c0,0xe6b16a4a0e6284041891c82091,0xe6b16a4a0e628c410111cc2290,0xe6b16a4a0e628c410111d42380,0x93b9a8618aa2040312cd642520,0xb235ca2a4c838c410310c42610,0xe0b58b52507314831011d82700,0xe6b16a4a0e628c410111e42980,0x9214ca59d8e68c410206d02b00]),
(0x43e1c01fc18e07070001df8,[0xa6229a758109,0x86515070352b,0xc54100a6ad27,0x85425a652ce0],[0xd7212520407328625b0fe810c9]),
(0x49832008383e9ff80039c00,[0x88014413b866],[]),
(0x4b0304017a592c135efc000,[0x83139a602425,0x4128064599ca,0x83098ae6a440,0x41201c532c6d,0x411b9a4580c5,0x83709262b401,0x41714c35a880,0xa01394b23023,0x83018a16b849],[0xe6b16a4a0e6290610091dc0094,0xe6b16a41cc520c49004bb40095,0xe6b16a4a0e628c41010c04009c,0xe6b16a4a0e629061008c580194,0xd7290c4aca43984100cc980294,0x849d8b12883315a1038c880894,0xd71d4c12c8331501024d800a14,0xc598a71b901009444b49501085,0xe6b16a49d03110c1014c581094,0xc5a92e41cc520403134d8c1203,0xa4ad8d720e6290610090f41284,0xb620e5199ca104044b4a842061,0xe6b16a4a0e628c410112f42160,0x34a0c559dca6840c1109642441,0xa4ad8d720e628c41010dc42460,0xa4ad8d720e629061008ce42814,0xe6b16a4a0e6290610092fc2904,0xe6b16a4a0e628c410113002920,0xa1ad8d7250731481008ec42c10,0xa4ad8d720e628c41010e702c20]),
(0x41e1c037003007873039df8,[0xe6500855b528],[0xe6b16a489073142020cf640129,0xe6b16a4a062398202911e00209,0xe6b1695106241cc1014f48020b,0xe6b16a488e829820190f640229,0xe6b1695106241c20314f040289,0xe69c8a494203306242caf00409,0xe6ad46290626250101c728040b,0xe6ad462892460c2041c7780429,0xe6948951ccc0806242cae004a1,0xe698ac590623a8204a05580509,0xe698ac590ea188204a069c0521,0xe698ab610623a8204a057c0609,0xe6b16a4906241c203151b00909,0xa4b96c690c541c4100c6b00918,0x62a504188ec52c207346c41029,0xe6a48c5a06251c203145b41089,0xe6948951ccc0806242cac810a1,0xe6b16a4a0c520c4101d1f410e0,0xe69c8a494203306242cafc1809,0xe6b08b525073144100d2001818,0xe6ad462906261c204247282089,0xc5b9a741062524203151d42209,0xe6b16a4a083398410152082288,0xe6b16a4a0833984101520c2308,0x93b9a8618202906252cd5c2501,0xb434ea4b8c520c41030d482680,0xe2358b525073144100d2142700,0xe6b16a4a0c520c4101d2242900,0xb539ac39862290204247e42901,0xe6b16a4a083398410152282908])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_0 : OK 14 L15.flatten (d14_1_0.map (fun x => x.1)) := bat_ok (by decide) d14_1_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_1 : List (ℕ × List ℕ × List ℕ) := [
(0x290f230182a79c20c060c1e,[0x9430a219c24],[0xe6b08712146195610250680154,0xe6b16a4a0e6094831011fc0e00,0xe6b16a4a0e628c410112043110]),
(0x330271105a0f30086141fc0,[0x41539036a480,0x4342921238e0,0x22510e87006d,0x411a9272010e,0x620a1c438149,0x2250dae40087,0x22538e36a404,0x4140c09238ea],[]),
(0x44e0b03801f007c00e39df8,[0xc5010e86a989],[0xe6b16a2a50208083398d880141,0xe69d8b5250520c410192100700,0x9214c742963130207345680849,0xe6b16a4a0e520c410192181440,0xd71d0930c45228205b0ecc1809,0xe2a96c6a50208083398be81841,0xb514c74a1a2080837304442841,0xe6296d3a50520c4101866c28c0]),
(0x330261105a0f30086160fc0,[0x22539036a480,0x22521c33a480,0x41711236a00a,0x1422040871c6d,0x41539036a487,0x415346e3a488],[0xe6b16a4a0e6284041888200151,0xe6b16a4a0e62904100c8e00688,0x131cad429696388010c5981051,0xe6b16a0a507314831012a81608,0xe6b16a4a0e6290610093042214,0xe6b16a4a0e6290610093082a04]),
(0x48c3100859168bb08122de0,[0x414b9a322007,0x41239a838c09,0x222250d70c07],[0xc598a720c48729a10249e008a4,0x4194e608128729a262c94c0a05,0xe6b16a4a0273148310123010a4,0x419ca662c48729a10249e01224,0xe6b16a4a0e6290610092381304,0x72998340924729a102d1a82504,0x94296c734e6290610092382884]),
(0x4b830008393e1ff80039c00,[0x88281a130c47],[]),
(0x49830208292c85e010b3a41,[0x4028d8e4910d,0x9710a20a86b,0x1c0490a20b06b],[0x52016230d0a731213b4580004d,0x9514c10116d1b107138204004e,0x219985010e972d4d404520024c,0xe6b16a4a0e629062004cc8030a,0xe6b16a4a0e60948310122c0449,0xe6b16a4a0e6290620812340521,0x35098b304e8215cd480a2c0708,0x15018b310e8115cd48c6780710,0x218185310e972c2d4287980720,0x2158610ce972d4d404520084c,0xe6b16a4a0e62904100cffc08b0,0xe6b16a4a0e6290620050dc08c2,0x189860910972d4d3940ec08c4,0xd71d4c08964198a8024d9c0a0a,0xe6b16a4a0e6290620812480a12,0xe6b1662914740c4102445c0a30,0xe6b16a4a0e62906208124c1085,0xe6b16a4a0e62848310125010b0,0xe6b16a4a0e62906208125410c2,0xe6858b52507314831012581105,0x3635424142b311203b81d01121,0x94296c734e62904100cffc1230,0x94296c734e6290620050dc1242,0x12198200d0972d4d3940ec1244,0xa4ad8173507314831012582085,0x82894d1b02b311203b81d020a1,0xc6a5005b88231c2550c2542130,0x94296c734e6290620812342421,0xc6b8895202202cc3394be42510,0x94296c734e629062004cc8280a,0x60ad821a8e8215cd480a2c2c08,0x622d800a8e8115cd48c6782c10,0x62158010ce972c2d4287982c20]),
(0x360260d0e01e6360a0670c0,[0x64701450a5a2,0x22400643392c,0x64700aa125a1,0x448c412b90a,0x8124cc1ac24,0x9220aa0ac62],[0xe6b16a41cc52040910c8740151,0x4298685b1c9508e103449002a4,0xe6b16a4a0e628c410108780550,0xe6b16a4a0e628c410108e40710,0xe6b16a4a0e628c410109e40780,0x7418647358b484022a81dc0851,0x429c6862dcd484023282680911,0x521cc862dcd484031283a40d10,0xe6b16a4a0e628c410111740d40,0x17358b52507314831012900d80,0xe6b16a4a0e6290610091f010a4,0xe6b16a4a0e628c410112a814a0,0xe6b16a4a0e628c410112c41620,0xe6b16a4a0e628c410112c81680,0xa6ad877150930c41010a30180c,0xe6b16a4a0e6284041892cc2051,0xe6b16a4a0e628c410112d42a00,0xa691877150930c4102ca302a10,0xa41d842b9a64840312ca302a20,0xe6b16a4a0e6290610092e03024,0xe6b16a4a0e628c4101130c3220]),
(0x48c3100859168bb08122f06,[],[0xe6b16a4a0e62902310123c0053,0xe6b16a4a08639461008bcc0068,0xc6a0ae31c014a9621901f40069,0x29d8b7348650c224a0cb40251,0x22ad86424ea23461038bd40268,0x30c495048571dac5a0cf00341,0xe6b16a4a0e6290610092400348,0x4194e608128709aa5b094c0431,0xe6b16a4a067308012903a80451,0xe6ad8a0148638c22424c440521,0x9194e8588866a9c10309640704,0xe6b16a48507314831012440740,0xe6ad870148650c224a0cb40851,0x84998b114ea23461038bd40868,0xd728ec4240b214c3104d040891,0xb620e548c466a9c1010a7408a4,0xd7290c0a48b298e3100f0008b0,0x84998a2144b1b4e10383f00a0c,0xe6b16a4a08638861014bec0a48,0xe6b16a4a0e62906100925c108c,0xe6b16a4a0273148310126010a4,0xe6b16a4a0e62906100926410b0,0xe6b16a4a0e629061009268110c,0xe6b16a4a0e62906208126c1121,0x84b0ea6b80b214c3104d041211,0x9194e85b0466a9c1010a741224,0x14b10a6b88b298e3100f001230,0x38cad310224b10b538c6c1301,0xe6b16a4a0e6290610092701304,0x94296c734e629061009268208c,0x94296c734e62906208126c20a1,0xe6b16a4a0e609483101274210c,0xc6a0ae31c0b088835241f42121,0x2a98b7348638c22424c442421,0xe6b16a4a0e6290610092782504,0xe6b16a4a0e62906100927c2540,0xa0a4430188571dac5a0cf02841,0x94296c734e6290610092402848,0x6234a301c224b10b538c6c2881,0x94296c734e6290610092702884,0xb120e548c866a9c10309642c04,0x90a96c73507314831012442c40]),
(0x330271105a0f24086140fc0,[0x22711235200d,0x41510e868c0e,0x22021c351127,0x411a1c44a807],[0x8398a3139ac580245244e00151,0x3218482ad8e4a8203b42440251,0xe6b16a4a0e62904100c8e80688,0x8398a2239ac5a461028844082c,0xe6b16a4a0e629061009298088c,0x23998868c855a5c10288440c88,0xe6b16a0a507314831012c41608,0x8608a6235c74ad4100c0e01803,0xa6b0ce3892b2910100c8e8202c,0x8219c3604a24a9603b42442111,0x860ca6235c74ad410080e02a08,0x860ca6235c74ad410080942a10,0xa6b0ee4102b315231012c43028,0xe6b1644a0453286101d2a03210]),
(0x166087c3f8cfe0070e00000,[0x62391c12a8c0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_1 : OK 14 L15.flatten (d14_1_1.map (fun x => x.1)) := bat_ok (by decide) d14_1_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_2 : List (ℕ × List ℕ × List ℕ) := [
(0x483310091946939c80e701e,[0x41718a84b407,0x22339a839409,0x41339a041527,0x22700c92b4e8],[0xe6b16a4a0e62906208128c0045,0xe6b16a4a0e4118a100d2400047,0x30c495048b415c7634cf00065,0x419ca662d21021c253497800c5,0x419ca662d2a121c10349b000e4,0x329d8b7348911941020e500264,0xe6b16a4a0e6094831012940360,0x9194ed080827190a5b09b80415,0xe6b1662906101d424a03a80445,0xe6b16a4a0e62906208129c0505,0xe6b16a4a082098e3014cb40845,0xe6b16a4a0e6290610092a408a4,0xe6b16a4a0e628c410112b00a60,0xe6b16a4a0e6290610092b410a4,0x30c495048b415ac3b8cd41105,0xe6b16a4a0e6290610092b81114,0xe6b16a4a0e6290610092c01224,0xe6b16a4a0e628c410112d01320,0xe6b16a4a0e6290610092d820a4,0x30c495048b415ac3b8cf02105,0xe6b16a4a0e4118610152402124,0xe6b16a4a0e6284041892dc2411,0x76b163489c4299410212782504,0x72998e4112a6840312d1e42510,0xe6b16a4a0e628c410112e42540,0xe6b16a4a0e6284041892e82841,0xe6b16a4a0e628c410112ec2860,0xa22d0d31ca970403130f842890,0xe6b16a4a0e628c410112f028a0,0xa2390762d2628c41034b3028c0,0xb4a0ed2914670403130a502c10,0xe0b58b52507314831012f82c40]),
(0x330261105a0f34086160ec0,[0x41711235200d,0x22021c351127,0x41039036a48a],[0xe6b16a4a0e6284041888240151,0xe6b16a4a0e62904100c8ec0688,0xe6b16a4a0e6290610092ac082c,0x829dc4599a21a58102899c088c,0xe0b58b52507314831012bc0984,0xe1316a4a0e62906103492809c0,0xa419877152312da10103c00c88,0xe6b16a4a0e6290031051f81051,0xe6b16a0a507314831012c81608,0xe6b16a4a02731483101328202c,0xe6b16a1a0853092101d2ac2150,0xe6b16a4a0e6290610093042214,0xe6b16a4a0e6290610093302320,0x238d0c69965525c10103142a00,0xe6b16a4a0e6290620813383011,0xe6b16a22447314610212cc3028,0xe6b16a48507314831013403030,0x7418642b92b628410341dc3050]),
(0x33007110620730086140ec6,[0xa110e870c2d,0x10011c8a4ac2c],[0x21a4c43a905635610388d40154,0x22206d619693b8a10280e001a4,0xb0a88e69cc941583100a3001c4,0x740cc4139ac5a4a1028284042c,0xd7258a1a0e629162080fdc0434,0x21a0ce3912b634a10282840454,0xe6b16a4a0e628483100dac0950,0xe6b16a4a0e62904100ce1809a0,0x311d644a905634c10388d40c50,0x4130ad419693b8610280e00ca0,0x15b58e51cc941483100a300cc0,0x93896a191ac2a0c10388d41428,0xa6ad870b8a849883100a301608,0x8608a6235c74ac610280e01610,0xa6b16e21cc941423100b9c1803,0x748cca111ac2a1610388d4202c,0xd5102e61cc941563100b9c2103,0xd504875b8a849983100a30220c,0xc41066135c74aca10280e02214,0x9635687282531c83100dac3028,0x963567728662a041010e183210]),
(0x48c31008590e8bb08182de0,[0x4171069034e8,0x414906e020ed,0x414b9a33a004,0x834880e6a0e1],[0x94296629047639a100c46810a4,0x84998a214475b9a100c3f02124]),
(0x360261d0c03e6760c0c6000,[0x620810532487],[]),
(0x41e0e02f043060070e39df8,[],[0x550c4462d27418207347a800a9,0xe6a0e62912c188205a878c0221,0xc520cb188ee081252347b00223,0x62b9a4188ea62c204a07180229,0xe6948762c62328204a07540289,0xe698a462cea188204a071802a1,0x521d864292b1882073437c04a1,0x7325a808062728a462c4740a09,0xe6b08b525073144100d3140a18,0x7614861892b4282073437c1029,0xa59cc92910e188206b03181421,0xd73168524c520c4101c3e41460,0x9628c8188203b8a45b44401809,0xb6392a20cc541c410344501818,0x9628c8188ee080a45b43701821,0x969cc872862080a462c4742281,0xc239ab315075244100d3142380,0xa32588080ee188a45b43702421,0xa325883b820188a45b44402481,0xe4ad8a41cc520c410344502580,0xe6b16a3152820c4101d32c2820,0xc520cb188ed080a44b87b02821,0xe6b16a41cc520c410253342860]),
(0x260ee020e4c01360a06701e,[0x165680640a5c2],[0x8398627358b011450a420c00a5,0x8398836b989128a102c49004a4,0xe6b16a4a0e628c41010e1c0b40,0xb2b5cc41d4930c41010b180b80,0xd7304b400a60a88919d3381025,0xd7308b488c71a8a10211f010a4,0xd511cc3992828c4102cb9c180c,0xe6b16a4a0e629062081378220c,0xe6b16a4a0e6290610093802224,0xd52c8c3992828c41038b742260,0xd52dcc3992828c41010b982c00,0xd52dcc3992828c41010b9c2c10,0xc3248d2a96838c41038b982c20,0xd7308b488c71a8a10212e03024,0xe6b16a485073148310138c3050,0xe6b16a0a507314831013903060,0xe6b16a4a0e628c410113943420]),
(0x48c3100859188bb08182f06,[0x414b9a45a007,0x8070469134e8,0x41725043b40b],[0x22152c434e61a9610388fc0344,0xe6b16a4a0e6290231013100413,0xd4144922dc7628610180e00528,0xe6b16a4a0e6290610093180720,0xe6b16a48507314831013200740,0x44ac45721ac3a8c100c8d40898,0x83a8652192d7316100930c108c,0x24146621dac4a96103892c10a4,0xe6b16a4a027314831013b810b0,0xe6b16a4a0e6290610093bc110c,0xe4144b225ac3a8c100c8d41218,0xe6b16a4a0e6290610093d81304,0x94296c734e6290610093bc208c,0xe6b16a4a0e6290610093dc2124,0x45a4456a1c7628610180e02428,0xe6b16a4a0e6290610093ec2520,0x86b125110e61a9610388fc2844,0x94296c734e6290610093d82884,0x94296c734e6290610093182c20,0x90a96c73507314831013202c40]),
(0x33067010720d30096141b41,[0x1441b50112c0e,0x6a2082869c0e,0xa20d6111da8,0x8a68d611200e,0x6a010e86844e],[0x8398a3135cc481440ac2440252,0xe6b16a4a0e62904100c8940650,0xd731235a0253094401d1ec1052,0xd230232812b3284e41d1ec1412,0x8219c3604a24a8076ac2441610,0xe6b02b52507314831013802106,0xd731225a0053054419d2883012,0xe1b10b3882a310ad4813803028]),
(0x498300c8e1389ce006e3cc0,[0x414b94b23003,0x417258b1a804,0x64039a50a502,0x644b9a50a002,0x410258b23943,0x201258b229c3,0x410394b22583,0x837250513401,0x83025050b9a2],[0xe6b16a4a0e62906100931c0047,0xe6b16a4a0e628c40204c6400c5,0xe6b16a4a0e628c410113240430,0xe6b16a4a0e628c41010db40530,0xe6b16a4a0e628c41010e2c0630,0xe6b16a4a0e628c41010e680710,0xe6b16a4a0e6290610092500a14,0xe6b16a4a0c720c410144d80a30,0x94296c734e628c41010e2c0c30,0x94296c734e628c40204c641045,0xe6b16a4a0e628c410114581300,0xe6b16a4a0e6284041894601301,0x2510cd394695b101038ed01304,0xe6b16a4a0e628c410114641310,0xa694c822cee60c4102545c1320,0xe6b16a4a0e628c4101147c2130,0x94296c734e628c41010db42430,0xe6b16a4a0e628c410114802503,0xd638cb524a438c4102108c2510,0xd728cc4256428c4101d2742520,0x94296c734e628c410114582880,0x94296c734e6284041894602881,0x72b4c4128695b101038ed02884,0x94296c734e628c410114642890,0x45a0c5534ee60c4102545c28a0,0x94296c734e628c41010e682c10])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_2 : OK 14 L15.flatten (d14_1_2.map (fun x => x.1)) := bat_ok (by decide) d14_1_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_3 : List (ℕ × List ℕ × List ℕ) := [
(0x170230c8601f33006183300,[0x12208068290e6],[]),
(0x48c31008590e8ba48182de0,[0x22239a848c07,0x1209c740d2d,0x41710684b407,0x410106e4a0ed],[0xe6ad8a0148732123104c440069,0x209d860250a5b9a32910fc0245,0xe6b16a4a0e41840231529c0341,0xd4144922dcc3a8c100c0e00423,0xe6b16a4a066394410103f00468,0x419cae535283304102c9ac0498,0xd4140922dcc3a8c110c79804a1,0xe6b16a4a0e6290231013480518,0xe6b16a4a0e6290620813700891,0xe6b16a0a5073148310137c08a4,0xe6b16a4a04731461010dbc1098,0xe6b167194465250101105410a4,0x52196a42427639a310137c10b0,0xe6ad874244a314610110ac1118,0xe6b16608807525032910ec1205,0xe6b16a4a0e6290610093c41224,0xe6ad864240a388232910fc1301,0x84998a214075b9a3104c442121,0x86b963288e4519210311142488,0x511d6a1a126639a10103f02520,0x5199871250a5b9a10110ac2844,0x51996a12127639a1010dbc2884,0x40956a3a126639a31013482c40,0xc118ae4b5483906102c9ac2c80]),
(0x4633800c18c65360a06701e,[0x1206a0a412c61],[0xe6b16a4a0e60948310133c02a0,0xe6b16a4a0e628c4101135004c0,0x31150a3a48e6840662d19c0511,0xe6b16a4a0e6290610093540854,0xe6b16a4a0e6290610093581054,0xe6b16a4a0e628c4101135c1850,0x610d8a2250e684072ac9a42411,0xc2150a3a4ce68c4102cf442510,0xe6b16a48507314831013602850,0xe6b16a4a0e628c410113682c10]),
(0x4781863cc00e07070effc00,[0x109580c723545],[0xe6a4a40810c3986252cd240029,0xe6aca4189893290101c7e0002b,0xe6a0e64b0a4080625a88b80099,0xe6b0e65a8a418921021344009b,0x62a4623b14b4102073474800a9,0xe6b128398a4080625a912c0199,0xe6b16a291281882039934c0221,0xe6b16a29128080e3118f5c0223,0x94194b188ec214207345740229,0xe6998b3a8a4080624a07040299,0xe6b16a4a0e608062290f7402a1,0xe6b16a29128080623991c40a21,0xe6b16a41cc520c410252000a60,0xe6a4a40810c3986252cc701029,0xe6b0e65a8a4188204a13641081,0xe6a4e6430620814522cb681083,0xe6a0a44b06231c205a87801089,0xe6a0e64b0a4080625a87641099,0x7324a44314b080627346cc10a1,0xc5a8a44a0e60806273510c1181,0xb63883315076a4410284501188,0xe6b14941cc520c4102d3141198,0xe6a4e61890c080a452cd281821,0xe6b16a4a0e6104a41813841860,0xe6aca418987518204247e02029,0xa4392d188e6080a45b0d502219,0xd639282916a080623991d82221,0xe2358b525073144100d3882618,0xd638c541d6a20c410252142620,0xe6b14941cc520c4102d3a02860,0xe6b16a41cc520c410253a42a00,0xc5b9a8290e6080624a87fc2a01,0xe6b16a3152820c4101d3ac2a20,0xe6b14941cc520c4102d3b02e00]),
(0x49830248b12c96e012aba01,[0x9090a3509cb,0x807258112963,0x14b94b2b083,0x1c0090a36092b],[0xe6b16a4a0e62906208136c0031,0xe6b16a4a0c71046520136c004a,0x94296c734e628062090c6400b1,0x94296c734c710465010c6400ca,0xe6b16a4a0e6290620813740131,0xe6b16a4a0c710465201374014a,0xe6b16a4a0c710065204ca40231,0xe6b16a4a0e629062004ca4024a,0xe6b16a4a0e629062004cd0030a,0xe6b16a4a0c710065204cd00311,0xe6b16a4a0c710065204db00431,0xe6b16a4a0e629062004db0044a,0x94296c734c710065204ca40831,0x94296c734e629062004ca4084a,0xc598a720dc80804a6a495008a1,0xe6b16a4a0e62904100d03008b0,0xe6b16a4a0c70804520d03008c2,0xc598a720d0e5344102495008c8,0xe6b16a4a0e6290620052540a12,0xe6b16a4a0e628062090c641031,0xe6b16a4a0c710465010c64104a,0x428416b963310a76249501130,0x428416b86b3b0a62249501142,0x419ca662dc80804a6a49501221,0x94296c734e62904100d0301230,0x94296c734c70804520d0301242,0x419ca662d0e534410249501248,0x43086509d0d5396c48136c1300,0x43086509d0d5396c4813741301,0x39462219a86256a704ca41302,0x394622190d5396c484db01304,0x43086509da86256a7013741308,0x394622190d5396c484ca41310,0x3086509d0d5396c490c641320,0x3086509da86256a710c641340,0x94296c734e6290620813742031,0x94296c734c710465201374204a,0xd7044a02163310a762495020b0,0xd7044a0206b3b0a622495020c2,0xe6b16a4a0e43144100c714210d,0x398412910d5396c48c7142509,0x94296c734e629062004cd0280a,0x94296c734c710065204cd02811,0x1394622190d5396c48136c2880,0x1394622190d5396c4813742881,0x43086501da86256a704ca42882,0x43086501d0d5396c484db02884,0x139462219a86256a7013742888,0x43086501d0d5396c484ca42890,0x1394620190d5396c490c6428a0,0x139462019a86256a710c6428c0]),
(0x331270105a07300c6141fc0,[0x2250dc4401a7,0x6a121a43ac20,0x22510e87006d,0x8a1350302c2e,0x4a08dcd38088,0x143409640b407,0x142090e87006d],[0xa2312e594c810c2069c5c00251,0xd52c2461cc9415c3100b742103]),
(0x460f800cc0f054608819cf8,[0x86a4c4128a1,0x1204356120c45,0x220258b40d4d,0x415812863543,0x224814b6b103,0x414816a1b10d],[0xd718ea010a91882c5a0cd402a1,0xe6b16a4a0e62902310139802a8,0xd7194501d012086b62526c0341,0x532ce2435c9191810286f40348,0xe6b16a4a0e62906100939c0388,0x60342971caa62d0410d26c04c1,0x71352570d4662c810204e404c8,0x623505708ea62c61024e3804d0,0x41b0e968965339410210b00514,0x3120ce49c8c52da10152d80590,0xe6b16a4a0e6290620813a80845,0x6220ad481875a9c31051180861,0xd71947010a81882b624c640a21,0x6234a8701475b123104cec1045,0x13946e010cb531a2424c3c1049,0x72b4c1711485b123100edc1054,0x430869004ea62d056b8c301061,0x15146e010cb3b1a24a0ca010a1,0xe6b16a4a0e6290610093b41114,0x70b448701465b123290c801821,0xe6b16a4a0e6290610093c01844,0xe68d4b208c829d81024a741860,0x32a48e4094b331a101d2702114,0xe6b16a4a0e6290610093c82308,0x6234a8709475b12100cdd02414,0xe6b16a4a0e6290610093f42504,0x6234a8709475b12100d0ac2608,0x31348971cca62d010152682700,0xe0b58b525073148310145c2e00]),
(0x48c31008391e8fa88181fc0,[0x430b9a848087,0x4309127681c8,0x4371121434e0,0x432040d3a50e,0x6270409434e4],[0xe6b16a4a0e53088100d3180423,0xc5a5454186e21c41034e2010a8,0xc594ce19047424205349641209,0xe6b16a4a0e62904100d4a81228,0x9194e858886730205349642111,0x44b0c569d0b5384100d4a82510,0x7425c458cca2b041034e202540,0x91b8856190b3a841034e102848,0xa639671a0c42a441034e102888]),
(0x131270007a0734086140ec0,[0x140110e86ac2e,0x60121a43ac29],[0x21acc43a905639210348d40154,0x271c6a62d054b4c10100e001a4,0x471ca242d834b4c10280940454,0xe208e61b165525010341b4048c,0x37358b5250731481008a3004c4,0x7610401b5c84acc12a80ec1015])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_3 : OK 14 L15.flatten (d14_1_3.map (fun x => x.1)) := bat_ok (by decide) d14_1_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_4 : List (ℕ × List ℕ × List ℕ) := [
(0x40f3800c63074330e060cde,[0xc5580643b54c],[0xe6b16a4a0e6290620813cc0215,0xe6b16a290410250730d39c0285,0xe6b16a4a027314831013d0028c,0xe6b16a4a0e1018a41893d40405,0xe6b16a4a0e530c820053cc0415,0x3115483316101d2473519c0445,0x3121c65a8a1024e46352d80505,0xe6b16a4a0e520c410193e0050c,0xe6b16a4a0e3118a10113e40544,0xe6b16a4a0e628c410113e80550,0x311ca9435c6504045b0f680851,0xd7194720c4b6040542531c0a11,0xe6b16a4a0e6290620813f01015,0x311ca9435c6504045b0fd81051,0xe6b16a4a0e628c410113f81053,0xe6b16a4a0e6290620813fc1055,0xe6b16a4a0e520c410194001070,0xe6b16a4a0e3104062914041071,0xe6b16a4a0e3118a10114081074,0xe6a1874a963114810183a01143,0xe6b16a4a0e3118a101140c1144,0x74b106539a102c43214a041145,0x7431664b5ca20c410153f81150,0xe69ca6408696040b228fd81151,0xe6b16a4a0e6290610094101154,0x63a92c5b5c520c4102097c1843,0x21b4c971d056040b228fac1851,0xe6b16a4a0e520c410194181870,0xe6ad073148103123128a442144,0xe6b16a4a0e520c4101941c2280,0x6220ab4b9a100c4a3b0d8c2281,0xe6b16a4a0e3118a10114202284,0xe6b16a4a0e1018a41894242405,0xe215483316311d210351cc2444,0xc221c65a8a1024e31352f02504,0xb51ccc435c520c410248c02540,0xe6b16a4a0e3118a10114282604,0xe6b16a4a0e31040629142c2a01,0xa334ec725010148312cb002a80,0xb31d49435c520c41030f8c2c40,0xe0b58b52507314831014302e00]),
(0x49832008383e1f78f039c00,[0x620b9a548088,0x62704a443409,0x61008a4439a9],[0xe6b16a4a0e6080a311124400a3,0xe6b16a4a0e6080a31113200423,0x961486520ee080625b53981121,0xe6b16a4a0e6188202914c41221,0xe6b16a4a0a4188203994cc1301,0xe6b16a4a0e4080622992442121,0xc6b8a952c20410623986d02409,0x742965224cc080627353482421,0xe6b16a4a0e620c410154d02520,0xe6b16a4a0c520c4101d4d42580,0xe6b16a4a0c520c4101d4d82818,0xa4ad8d720a4080623992f82881,0xa2b8c76248342c41034b4c2888,0xc41cce524832b44102cb4c2c08,0xe2358b525073144100d4f82c80]),
(0x460f8000d8f05478a819c20,[0x410356922065,0x80a9a459849,0x22035481a485,0x22024885b543,0x410354819125],[0xe6b16a4a0e62902310141402a8,0x5419cd5118b3892100d3300330,0x610d2e21d4c2ada10213dc04c8,0x5419cd1918b389210288980944,0xb731071a4c56888102929809c0,0xd718ea5b10520c410252500cc0,0xe6b16a4a0e6284831014340d04,0xe6b16152507314831014381054,0x53a4833356a62041038ec010a8,0x5419cd5118b3892100ca2c1130,0xe6b16a4a0e6290610094401144,0xe6b16a4a0e6290610094481160,0xe6b16a4a0e62906100945011a0,0xd628a44a1623986103821011c0,0x63ac8d5098548d010388841844,0x63ac82520ac1a5a10388d818a0,0xa40d27238cc289a102d3bc1904,0xe6b16a4a0e6290610094701980,0xe6b16a4a0e6290620814742015,0xe6ad49111073146c00495c2019,0x6234a8189475b02e0250fc2209,0x72b8c920d68634410290f42228,0xe6b16a4a0e6290620814882405,0xc72d02510a648ce1034a282414,0xc72d07508c51a4810352ac2418,0xe6b16a4a0e6290620814982601,0xc72d07508c51a4810348fc2608,0xc6a928290e6588610381702610,0xe6b16a4a0e6290610094a02c04,0xe0b58b52507314831014a42e00]),
(0x49830308992693e018bbe00,[0x644b94b0b002,0x6e010a25a42c,0x123201c25942a,0x414948e6a060,0x647258b12801,0x417148943460,0x37258b12881,0x22039a51a504,0x41a58b0b942,0x830258b13941,0x640394b12581,0x41014836b928],[0xe6b16a4a0e62906208143c0049,0xe6b16a4a0e62904100cc08004b,0xe6b16a4a0e629003104c6800c9,0xe6b16a4a0e6290610094440134,0xe6b16a4a0e62906208144c0149,0x94296c734c718881014e300234,0x112d8742544198056b8c8c0249,0xe6b16a4a083308e10152b40314,0xe6b16a4a0e6290610094540430,0xe6b16a4a0e6288610104d00434,0x84b0eb00944198256b8cc40449,0xe6b16a4a0e62904100cdbc0530,0xe6b16a4a0e62904100ce340630,0xe6b16a4a0c718881014e300834,0x849d8b08944198056b8c8c0849,0xe6b16a4a0e62906100949c0a14,0x9429662918768c410384680a30,0x94296c734e62904100ce340c30,0x94296c734e629003104c681049,0x96148650dc7081025b53a81141,0x50cad310495a02c3b8ce81301,0xe6b16a4a0e6290610094e81310,0x94296c734e6290610094442034,0x94296c734e62906208144c2049,0xa198854b1c7081025b53a820c1,0xe6b16a4a0c3208e101525c2130,0x94296c734e62904100cdbc2430,0x63a1a34888b530a1039044250c,0xd728cc425632144101d2782520,0x94296c73483308e10152b42814,0x6234a3028495a02c3b8ce82881,0x94296c734e6290610094e82890]),
(0x478380031836171b2ec5020,[0xe03356910d01,0x63b54811121,0x22035c539066,0x22035c538c86],[0xd718ea62c042a503104cd40229,0xd719455b0e00a12410d26c0251,0xe6b16a314831040941d3cc0261,0xd71d0a62c8532423100eb402a8,0xd718ea62c8249461020e3802d0,0xd71d465b0622a1210104e40350,0xd718aa62c070a50410d26c0431,0xd719475b0802a123104cd40445,0xe6b14b298641002941d3cc0461,0xd71d465b062221210144e404b0,0xd718ea62c8241461024e380530,0xd71d485b0a430523100eb40544,0xd718ea62c442a50100cdc00898,0xd719475b0822a12100cdc00914,0x8499875a8822b5c100ce440990,0xc690ab718433a9210210941098,0xe6b16a4a0e62906100948c10a8,0xc69165338623a5410210941114,0xe6b14b424c728c8100948c1144,0x8499875a8822b5c100ce781190,0xe6b16a4a0e6290610094901814,0xe6b14b424c728c810094901818,0x940d6a61845235c101d2681888,0x940d4b330a2239a101d2681904,0x91b8a7321a252d81010a8c1980,0x800c2b12889339a53b09502209,0xd719475b0822a12100d4442228,0xd71d465b02012123290c6c2241,0x800d6150924335c53b09502405,0xd71cca62c0112503290c6c2421,0xd718ea62c442a50100d4442444,0x8499875a8802b5c31051042601,0x3239063944d53161024a842620,0x3238c829da252d81024a842640,0x909d885a8a4335c31012f42e00]),
(0xc3cc3df87e000001e7bfc0,[],[0xa4b9ac58c4101cc5220458030f,0xb5250731483708206b03400311,0x62a0e4188207292c5b43c80313,0x941ccb50820638a41b44540317,0x8398a41a92c588207343c80331,0xd62d4941cc520c410394680333,0x73250b538a4188206344540371,0xe6a92c59cc520c4102045803f0,0x9439a731483608205a946c0411,0x62b16418820729283b47d80413,0x62b1641a0ea488207353140431,0x83b94d498a460c4102c4cc0510,0x73312858820714835341a00511,0x5231ab5250730c410382e40530,0xe6a507308205948362946c1011,0xc598a418820720ea4b53141013,0xc598a41a928388207347d81031,0xe520ed48c41018a462c4cc1101,0xc6948b50c41025073382e41103,0xc49cc859483508207341a01111,0x94296730820714836347681411,0xe6b16a49cc520c410214781500,0xe5212d38c41018a462c4c81501,0x84b94d398a460c4102c4c81510,0xe5a92838c41018a46b04b81c01,0xa4b968398a468c410304b83410,0xe6b16a49cc520c410214843c00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_4 : OK 14 L15.flatten (d14_1_4.map (fun x => x.1)) := bat_ok (by decide) d14_1_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_5 : List (ℕ × List ℕ × List ℕ) := [
(0x48c3100839168bb08982de0,[0x4171069034e8,0xe900c82585ca,0x414b9a022067,0x204b9a23a064,0x123380415b5ca,0x127181c25102b,0xe04b94b13061,0x414906e6a0e0,0x22025041b9a7],[0xd728ec4240b20825198d040059,0xe6ad874244a31461010dcc0158,0x94296c7348638402194e3c0251,0xe6b16a4a0e4198410152a40348,0x44ac45721ac3a8610188d40413,0xe6b16a4a0e6290620814940425,0xe6b16a4a0673040229045c0451,0xe6b16a4a0e62840220d3700511,0xe6b16a4a0e6290620814c80a41,0xe6ad8710406525032910e81025,0xe6b16a4a04638ca1010e3410a4,0xe6ad874244a31461010dd01118,0xe6b16a4a0e6290620814ec1211,0xe6b16520c4a3212101d3c41218,0x24b0c32910a5b9a101cbf41308,0xd728ec104065a5032911082025,0xd71d4b4a0066082329111820a1,0xe6b16a4a0e6290610095102424,0x94296c734e4198410152c02848,0xe6b16a4a0e62906100951c2888,0x91a96c73507314810094c42c40]),
(0x33067050720d30086141b41,[0x143110e86840e,0x6a2082869c0e,0x1401a1a40ac47,0x342922238e1,0x10101c8a4ac6c,0x107004436254b],[0x8398a3139ac5808a0a46440152,0x7418442b82b628606a46440429,0x7418442b82b62869680678088a,0xe6b16a4a0e62906200521c1052,0xe6b16a4a0e62904100d2881428,0xe6b16a0a507314831012e01608,0xe6b16a4a0e62904100d3381640,0x4130cd385694380a28c0ec1844,0xd731235a0053094438521c2029,0xd731225a0053054438d3382105,0xd730245a44638d454012e02106,0xd731225a0053054438d2882112,0x2230e0304a84a9ae58c0ec2a01]),
(0x58320c027b07433cf800cc0,[0x41035c91a0e4,0x6401d4512cc1,0x64034cb11d41],[0xe6b08331c4b525010153540154,0xd7198b4148a38403124db40550,0xe6b16a4a0e520c410194ac1280,0xe6b16a4a0e520c410194b0144c,0xe6b16a4a0e520c410194b41540,0xe6b16a4a0e520c410194b81940,0xe6b16a4a0e520c410194bc1c40,0xc1248641ca37040a5b52fc2051,0xe6b16a4a0e520c410194c02070]),
(0x4a611827c60007870039df8,[0x85419aa3a40b],[0x821cc962caa08062734a9002a1,0xe6a0e6290624b0205a88cc0489,0x7239a9418ac080625a8b7c04a1,0x83b9a6290624b0205a88d01089,0xe6a4ec418a40806252cd581281]),
(0x49832000fa0f0798c0ffc00,[0x622840d4248e,0x622b9a142480,0x85121a072861,0x850a1a35804e,0x62704a403509],[0xd7290c49165080c311cf0000a3,0xc598a71890e224205349e000a9,0xb620e5188ce22420534a742029,0x94296c69cc570c410114a82428]),
(0x58c23009981f030c1e7b300,[0xc54b50b0a802,0xa65a548680e1,0xc56a54b12001],[0x622062095a9030eb5391180055,0xd7198b19d4221521020dc00254,0xe6b16a49483120e10194dc0e04,0xe6b16a49cc520c410214e0120c,0xe6b16a48c48398a10114e41214,0xe6b16a49483120e10194f01604,0xe6b16a49cc520c410214f41d00,0xe6b16152507314831015002103,0xe6b16a4a0e3104062915042141,0xe6b16a49cc520c4102150821c0]),
(0x320e60d0e2196010c07f0c0,[0x64501027242d,0x140221a512c61,0x414256c19804,0x83521c0124a1,0x41020cc22d23],[0xe6b16a4a0e628c410108f80690,0xe6b16a4a0c720c41014e2809c0,0xd731235a0a61288009d21c1025,0xe6b16a224e62840810d2cc1601,0xa6b0ee4116628c410252c41620,0x963568728a638c41010dac180c,0xe6b06b525073148100938c210c,0xe1b10b38946215a10253802124,0x961168728a638c41034dac2a10]),
(0x4981603f003018070e39df8,[0x128380855b8ca,0xc7480855350b],[0xe6b162525073142020cf9400a9,0xe6b16a29128188203994fc0621,0xd7314b4a0a4188203994fc0681,0xa6a5cb41cc520c410313340b80,0xa6b1cb41cc520c410253340c60,0x62a504188ec52c207346d01029,0x74b8cd0810c2906252cd341221,0x46396d41cc55244100d3b01260,0xe6b08b525073144100d3a01818,0x5324883b06252c207346d02089,0x93b9a6430202906252cd342481,0xc239ab315075244100d3b02580,0xd7316441d493144100d3a02818]),
(0x40f2300879f9cc300618cc0,[0x22035cb22923,0x220254b239a3],[0x6530ab70d283840d1112980451,0x8499a51b0eb51041038e440454,0xe6b16a4a0e3118a101150c0544,0x5219a84ad4c38403138e2c0c50,0xe6b1073148b50c410254dc0e10,0x53a56a20c466840c438ed81211,0xe6b16a49cc520c410215181230,0xa4b16e68c48398a101150c1414,0xe6b16a4948838c410195201610,0xe6b16a49cc520c410215241d00,0xa22565399a31040c438ed82141,0xa4b16e6948730c4102151821c0,0xa4b16e6a0e520c410195202540,0x73310e6ad4520c410254dc2c40,0xe6b16a4a0e6288241815282e00]),
(0x320e60d0e2196010a07fc00,[0x41220aa4ac60,0x144195026802e,0x8a28c227200d,0x64129200b905,0x41220aa60069],[0xe6b16a4a0e61148100c83401a4,0xa2b12e59903209a101c36002a4,0xe6b16a4a0e628c410108a806a0,0xe6b16a4a0e62906100922010a4,0xe6b16a4a0e628c410113401680,0xe6b06b5250731481009390210c]),
(0x483310089946938c80e701e,[0x22339a849407,0x22498ad3a00e,0x227250533407,0x413250d3940e,0x22718a83b409,0x224b9a53a006],[0xe6b16a4a0e6290620815140045,0xe6b16a4a082298e100cbec0047,0x4194e60812c5a1c253494c0055,0x419ca662d21021c253494c00c5,0x10194b4a06521d827343ac0245,0xe6b16a4a0e620c410152b00360,0xe6ad8a080e9418a220d4c80415,0x9429662906101d827343ac0445,0x942d460806521d827343ac0845,0xe6b16a4a0e1018a220d4c80885,0xc598a720d21021c253494c1045,0xe6b16a4a06511cc101149c10a4,0xe6ad8a2886941cc101149c1114,0x94296c734e1018a220d4c81205,0xe6b16a4a0e628c410115dc1320,0x51298b7346941cc101149c2094,0xe6b16a4a0822986101cbec2124,0x942d4c314ee68c410115dc2510,0x942d4c310ee68c410152b02540,0x94296c734e620c410152b02860,0x94296c734e628c410115dc28a0]),
(0x331271105a0724086140fc0,[0x22510e868c0e,0x220286871c8d,0xe04256c11461,0x103380416112b],[0xe6b1644a045328e100c8ac042c,0xe6b1644a045328e100ca38048c,0xe6b16a4a0e62904100c8ac0650,0xe6b16a4a0e62904100c9000688,0xe6b16a4a0e62904100ca3806c0,0xe6b16a4a0e62904100d2a01428,0xe6b16a4a0e62904100d3041444,0xe6b16a0a5073148310130c1608,0xe6b1644a045328e100d2a01610,0x963567728662a081008e181803,0xe6b02b52507314831013942103,0x7414ca139ac5a4610108d42828,0x960967728662a081034e182a08,0x7414c91386b629a10108d42a10])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_5 : OK 14 L15.flatten (d14_1_5.map (fun x => x.1)) := bat_ok (by decide) d14_1_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_6 : List (ℕ × List ℕ × List ℕ) := [
(0x4f0300c1e0783c3c679801e,[0x18b5002243927,0x149600e80b562],[0xe69483131610292839952c0045,0xd70c45220ea4840c59952c0051,0xd7040312ce9514cc220d540055,0xe6948c58c41029283995300105,0xe69ccc5948a48c410215340113,0xe68c4c5840a4a0e62915380115,0xe6a50c59cc520c4102953c0133,0xe6948c58c41029283995400135,0xe68c4c5a921020e62915440145,0xd70c4b530894040531d40c0151,0xd7040b5304521cc940d3b40155,0xd71cc94040c50c4522d12c0313,0xd7040521d6930c4c428c500351,0xe6ad43114c10250c21d40c0445,0xd73165220ea484031195300450,0xd73163118a83840a4915440451,0xd73163118a83a9210115380454,0xe6ad41025073148c10d3b40455,0xd73165220ea48403119540045c,0xd73167304031292522153404c4,0xd73169404031148732953c04cc,0xe6b16a48c41020e62915480505,0xd728eb6040640c452247040513,0xe6b16a48c48398a101154c0514,0xe6b16a48408398a41895500515,0xe6ad8a38c81019051247240545,0xd7292c598a8384031115480550,0xd728eb61446404032247240551,0xd7292c590662a0e10095500554,0xe6ad8a394831190102470405c4,0xd72d8521d0a304031255300750,0xe6948103103124c75a8c500c45,0xe6a507314831314102d12c0cc4,0xe6948b60c41028c74255300d05,0xe6ad4941cc520c4103156c1033,0xe6948312d810254831d52c1045,0xd7040522cc740c4c4a8a601051,0xd7040312ce9514cc220c601055,0xb61cc5221ae48403128924105c,0xe6b16a4a0e62906208158010cc,0xe6948c58c41029283995841105,0xe69ccc5948a48c410215881110,0xe6948c58c4a4840839958c1111,0xe69ccc5948a48c410215901113,0xe6948c58c4a4a0e10195941114,0x538c466840b53109238f081115,0xe6a50c59cc520c410295981130,0xe69ccc594831040a4a159c1131,0xe69ccc59483129210215a01134,0x838c493114102dcc2b4fc01145,0xc5948a31dcd404031250401150,0xe68c4c5a928384062915a81151,0xc58c4a21dcd414c102503c1154,0xe69ccc59483129210215ac11c4,0xc72507314831040d52d5581301,0xe6ad4941cc520c410315b41303,0xe6a5073148c58c410295b81310,0xe69cc520c4c5840a4a15bc1311,0xe6ad4941cc520c410315c01330,0xa60c41021c521ccd4ac4141341,0xe69cc52316a48c410215c41350,0x1714873358312d4940146813c0,0xd7292c58824198a83815802033,0xc5948730c41039286a89242035,0xe694810312311d0b328a602045,0xd70c45220c95040b61d52c2051,0xe68c41030853254b3a0c602055,0xd7250b504031148733156c20cc,0xd7316730403129252215882404,0xb628c520c41035077250402405,0xd731694040311487329598240c,0xd731673040a48c452215ac2413,0xd73165204083a9231195942414,0xb62883104053350772503c2415,0xd731673040a48c452215a0241c,0xd73165220e10292311958c2444,0xd73163118a1020ea4915a82445,0xd731673292100c4522159c244c,0xd73165220ea484031195842450,0x7424c3130ab70404534fc02451,0x7299a31248c42d41038f082454,0xd73167304031292522159024c4,0xe09cc52250b50c4d6014682c03,0xd71cc940403131652295b82c04,0xd71487304031292c5a15c42c05,0xd7250b50403114873315c02c0c,0xe61cc94354100c4522d5582c40,0xc50403135273148872c4142c41,0xd7148732921031631215bc2c44,0xd7250b50403114873315b42cc0]),
(0x42e1c031c18007270f381f8,[0xa4029a849ccb,0x850216a6a4c7],[0xe6b16a494c241c2020cfa00189,0xe6b16a494c23a020190fa00249,0x83a48a32cac188207353e402a1,0x8135c51a487328205b10840429,0x9418aa590623b0207346b80509,0x8235ca2a4c7188205b10900621,0xe6b16a49d04188203151e40981,0xe6b16a49cc520c4102122809c0,0xd7204921467328205b10841029,0x62a5041a9623b0207346b81049,0xd72089328a7188205b109010a1,0xe6a4e62a1840806252cd601841,0xd7248832ca718820530b901881,0xe6b08b525073144100d3ac18c0,0xc5b9a742924188203151e42241,0xc5b9a73292520c410212282340,0x93b9a8618a40806252cd602501,0x9235cb2a0c718820530b902601,0xc239a942d473144100d3ac2700,0xe6b16a4a0e43144100d5542940]),
(0x48631009394ea79881c01f8,[0x430b9a8380c9,0x43098e9681c8,0x430a50d380ce,0x430b9a63a500,0x414b9a35a0c7,0x221a5063b5c0,0x43098ee68128,0x62705063b409,0x4148da672007],[0x83148748d8a5b841034df42128,0x8394ca20dae5b0410254a82508,0xa62dc7494c820c41034e0c2520,0x931dc85156c20c410351502540]),
(0x7c000cc0781ef0f01e7b300,[],[0xc68c4a5840e414873244140113,0xc68c484840e3296521c3ec0117,0xe6a50c59cc520c410295580133,0xe6948c5a9231040839955c0141,0xe68c4c5a921020e62915600145,0xe6948b628c31040742555c014d,0xe68c4c5a928384062915640151,0xe68c4c5a928398a10115680154,0xc684063946e1212a59148c0155,0xe6948c5a923104083995700171,0xc68c452040e51cc942c4080313,0xe6b165204083a92311955c0414,0xe6b163104062a9283915640415,0xe6b165204083a9231195700417,0xc6a963114873040e4244140431,0xe6b16940c4101cc52295580433,0xe6b163118a1029283915680445,0xe6b163120e62a9210115600454,0xc698e10212a5946e11148c0455,0xc6a123129652040e31c3ec0471,0xe6ad8520407428c312555c04d4,0xc694c940c4b5040e21d4080511,0xd638cb504094148311d4000513,0xd718a83840c5a9231115640514,0xd2b84b60406428e32247440515,0xd62d4e314831040941d4000531,0xd720e62a9231040c5915640541,0xd6384a594610212639148c0545,0x568c86428eb6040e1247440551,0xd6296e121263946101148c0554,0xd63907304031148a5a44140701,0xd639494040311cc522c4080703,0xd638c5204031296849c3ec0705,0xc6a5031040e3148b51d4000711,0xd720e31040c5a9252195700714,0xc6948311cc94040e52c4080c31,0xd61cce4148a584031244140d10,0xc68c494148b5040e31d4000d11,0xd6250e51cc52040312c4080d30,0xd70c483a9252040c5995700d41,0xd6148e329684840311c3ec0d50,0xd7148101cc940c4c5a95580f01,0xd7040520c4c59cc94295580f10,0xe69cc523163129210215741044,0xe6a5073316520c41029578104c,0xe69cc940c410316522957810c4,0xe6ad4100c4732505230b2410cc,0xd6148e32d431250101d4b01144,0xe69ccc5a92520c4102157c114c,0xd71068398a20a92c5804f4130c,0xd638c52250102d4311d4b01444,0xe6b16730c410292522157c14c4,0xe328ed22d81015031254801544,0xd7310521cc312961024d501704,0xd720e41a92c598a20804f41cc0,0xd7148c4296101cc3124d501d40,0x97358b51cc520c410214681f00,0xe6882c598a41a9283804f4200f,0xe68c4101ccc42965224d502017,0xe4948101ccd60c4b5214682033,0xd70c4103167329252215742044,0xc68c4102d452250e31d4b02045,0xd714810316940c47329578204c,0xd714810292730c4c5a157c204d,0xc684031250e32d4521d4b02054,0x67040312d8a3950d2254802055,0xe684031296521ccc424d502071,0xd7040520c473316942957820c4,0xd71cc520c4b52501030b2420cc,0xd7040520c4c5a92732157c20d4,0xe6b1620a928398a41804f420f0,0xe6250b50c4101cc52343c4300c,0xb41cc5229c3125a10302fc3044,0xc50c4522dc102507334410304c,0xe62d4941cc520c410343c430c0,0xc514831250732dc103441030c4]),
(0x58321c007b07433cf800cc0,[0xa601d4462c6e],[0xe6a18b524c520c4101d58c004f,0x311cca22d85484086b8fd8005d,0xe6b08331c4b525010153580154,0x521d2a32d83104086b8fb8044d,0x53b9266b0831040b428df00541,0xe6b16a4a0e3118a10115a40544,0xe6b16a4a0c520c4101d4ac0a80,0xe6b14b424c520c4101d4b40d40,0xe6b16a4a027314831015b01280,0xe6b16a4a0e520c410194b81940,0xe6b16a4a0e520c410194bc1c40,0xe6b16a4a0e6284041895cc2051,0xe6b16a4a0e520c410195d02940])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_6 : OK 14 L15.flatten (d14_1_6.map (fun x => x.1)) := bat_ok (by decide) d14_1_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_7 : List (ℕ × List ℕ × List ℕ) := [
(0x48c310085916cbf00822de0,[0x227106943407,0x22039a941067,0x41239a938c08],[0xe6b16a4a0e6290231015c800d8,0x501c644082a6b9865a513000e1,0x231149734e343161014f280243,0xe6b1662808a388234a0c3c0425,0xe6b16628c8752441020d300458,0xe6b1662808a388234a0ba80461,0xe6b16a4a0473148100cdcc0518,0xe6b16a48488398a3100ed40704,0xe6b166288875250100cd940708,0xc594c81a447729a10109e00710,0x942d471002c31483734c300825,0xe6b16a4a00638823290c741025,0xe6b16a4a047314610114601098,0x43086509c0d4312b53937410a1,0xe6b16a4a0462906101d23810a4,0xe6ad874246a314410114441118,0x94296c734473148100d0d81218,0x419ca662c48729a10249f01224,0xe6b16a4a027314831015f01304,0xd7106c3890b518a10253541308,0x9610a71a84672da10213c01310,0x610d0562d24539a101cf282288,0xe6b16a4a0e6290620815f42441,0xe6b16a4a0e6290610095f82448,0xe6b16a4a0e6290610096002504,0xd638c4388655a9210210682508,0x94296c7340731483104d182805,0xe6b16a4a0e62906100960c2884,0xb128a6410676b98102514428c0,0x26112e5a1a331ca10285782a80,0x91a96c73448398a1010f0c2c04,0xe0b58b52507314831016142c40]),
(0x2c33c001981ec0c0679b300,[0x22680a6229c3,0x41480a623543,0x149080a622c43],[0x83986e6b1655040412435c0151,0x83986e6b164514410241dc0154,0xc3b9a942d4520c41018b200f00,0xd73161018ea2a4831213401054,0xe5a9a101cc520c49430c201830,0xe6b16a4a0e6288241815ec2430,0xe5b1a101cc520c49428c202803,0xe6b14101d0520c4b3253903041]),
(0x58c27001981f030c1e7b300,[0xa6480eb0a902,0xe80254662cae],[0x4308ad70d2009d4c5a0c300055,0xc691c64156219d410250940254,0xe6b10912d4101cc520d4480445,0xe6b16a41cc520c410254e00a0c,0x84996a230e1015a31394640a44,0xe6b1073148312d410255200e04,0xe6b16a0a507314831015d4120c,0xe6b16a48c48398a10115d81214,0xe6b16a49483120e10195e01604,0xe6b16a49cc520c410214f41d00,0x4308ad70d2101d4c5a0c882045,0xe6b16152507314831015e42103,0xe6b16a4a0e3104062915e82141]),
(0x49830608390e87e030ffc00,[0xa9200235b84a,0x1c4014436242b,0x11b9a222505,0xa9201c35882a,0x42b94b1b122,0x61039a22a504,0x8e014496046b,0xa40258b13943,0x850394b12583,0x23008a96b888],[0xe6b16a4a0c511c8100d264002b,0xe6b16a4a0e6080622912300039,0x96148650cee408205b53c00129,0x94296c734c711020194e340229,0xe6b16a4a0e6080a31113b80423,0x942966290ec10c207344680429,0x52196a424ec0806273537c0521,0xe6b16a4a0c711020194e340829,0xe6b16a4a0a4188203997c81301,0xa198854b0ee408205b53c02029,0xe6b16a4a0e4080622992602121,0x84a966290ec0806273537c2421,0x96b94861c833144102ca202518,0x54b0e66a16a20c410394d02520,0x94296c734a4188203997c82881]),
(0x49830308992697e4109ae00,[0x3238ec0a162],[0xe6b16a4a0e629003104bbc004d,0xe6b16a4a0e62904100d46000b4,0x43086509d0d5380b62537400c5,0xe6b16a4a0e62904100cd400434,0xd638cb524a438c410210c02414,0xe6b16a4a0e6290610096382884,0x8218aa588ed7312100d144288c]),
(0x5e02070c18c65360a06701e,[],[0x151449010cb40dc7634ca000a5,0xe6998b5250720c410155a80113,0xe6b0c520c4102d4941d3fc0115,0xe6b0c520c4102d4941d3f00185,0xe6b128398a412d4100d48c02a4,0x4339056898b1840a3a4de00451,0xe6b16a4a0e6284041895fc0511,0xe6b16a4a0e628c410116040550,0xe6b16a4a0e628c410116080a20,0x84996a20cad130e10394600a24,0xe6b16a41cc520c410254e40a60,0xe6b16a4a0e628c410116100c50,0xa4b107315cb20c4103550c0e40,0xe6b16a41cc520c410255d81260,0xe6b16a4a0e60948310161c12a0,0xe6b16a4a0e628c410116281340,0xe6b16a4a0e628c4101162c1440,0x4325a54094b1840c3b8d301441,0xe6b14b3150920c4101d5a41450,0x86b8c562d492040311d5681510,0xe6b16a4a0e628c4101163c1540,0xe6b16a4a0e628c410116441640,0xe6b16a4a0e628c410116481850,0xe6b16a4a0e628c410116501860,0xe6b16a4a0e628c4101165c1a20,0x72b0ce22d0a68403124f481c10,0xe6b16a4a0e628c410116681c40,0xd5b8c552507204031316541e00,0x112c8802543315c76b117c2015,0x62206248187095ab538bb42025,0xe6b16a4a0e6290620816782085,0x53b8cc23548584031251cc208c,0xe6b16a4a0e62906100968020a4,0xe6b16a4a0e628c4101168422a0,0xd7214522d8638c41024f202340,0xe6b16a4a0e62906100968c2824,0xe6b16a485073148310169c2850,0xe6b16a19928394810095d02860,0xe6b16a4a0e628c410116a82a20]),
(0x2660e1d03cf00060c039df8,[0x1090296220465],[0x44a9cd080e54186262cf300229,0x95b1cd221471882031456802a1,0xc3a4ca18820434a45b83e80389,0xe6b16a41cc520c410256200398,0xe6b16a290624a0203996601009,0xe6b164525073144100d66c1c00,0xb49d062914d080627304242221,0xe6b14920d073144102c6b02260,0xb6a9c941cc520c410304883400])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_7 : OK 14 L15.flatten (d14_1_7.map (fun x => x.1)) := bat_ok (by decide) d14_1_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_8 : List (ℕ × List ℕ × List ℕ) := [
(0x58321c0c63074330e060cde,[],[0xe6b16a4a0e6290620816180015,0xe6b16a4a0e6290620816240055,0x96354b71d04198a20816240095,0xe6b16a4a0e6290620816300115,0xe6b16a4a0e628c41011634011c,0x96194b69d0311481039418013c,0x83b1265b9a312881014fc00144,0x83b1265b9a102843214fbc0145,0xe6a18b524c520c4101d584014c,0xe6b0c54244b50c8101d4100154,0xb4104330549015ac3b8d100155,0x7431446a4ab30c410393f8015c,0xe6b16a4a0e3118a10116580174,0xe6b16a4a0e6290620816640195,0xa498ee6a16c20403115634019c,0xe6b16a4a0e6290620816700215,0xe6b16a4a0e6284041896740291,0x3234ce620e102ca24a91ac0295,0x76354b710c848c410143fc029c,0xe6b16a4a0e530c820056700415,0x96354b71d01018a41896740445,0xc691c619d0b284024a91ac0455,0xe6b16a39883121210143fc0474,0x72adc943584008660a8cdc0515,0xe6b16a4a0e628c41011688051c,0x9434cc71d431148102d5400540,0x73348c7150100c4952d5380541,0x9434cc71d431148102d5300543,0xe69d6522183119410256580544,0xe6b16a4a0e1018a41896a40545,0xe6b16a4a0e520c410196ac054c,0xe6b16a4a0e628c410116b00550,0x64b86b6a0ec104042a939c0551,0xe688c43a58a58ca10214100554,0xe6b16a4a0e520c410196b80570,0xe6b16a4a0e530c820056180615,0xe6b16a4a0e3104062916c40a01,0xe6b16a4a0e520c410196c80a03,0xe6b16a4a0e6284041896d40a11,0x86b92a618e31148102d5700a80,0x83912a2b9a100c465b0fb80a81,0x862567339a3114810296ac0a83,0x66b92a610a740c4102d5640a90,0x46356a70869404073155fc0a91,0xc7352a4196520c4101d55c0ab0,0xe6b16a4a0e3104062916f80c41,0xe6b16a4a0e520c410197040c43,0x84acea614827040d1990440c51,0xc5216e49da3104052190380c70,0xe6b16a4a0e3104062917180e01,0xe6b16a4a0e520c410197200e03,0xe6b16a4a0e6284041897280e11,0xc6b96a1a50520407308d500e30,0xa499883b5c520c4102c5081143,0xe6998b41c83125410155441144,0x849d4b339a1014432306141145,0xe6a18b524c520c4101d530114c,0xe6b16a4a0e2098a41809a81183,0x74950c22961009ae198d4c1185,0xe6858b52507314831015ac118c,0x96354b71d0100c462916f81281,0x96354b71d03114810197041283,0xc5a547410a1009cd1990441285,0x9429cb634e100c45219038128c,0x96354b71d0100c462916c41401,0x96354b71d03114810196c81403,0x96354b71d01018a41896d41405,0xc7354941cc520c4102d5701440,0x521d49435c3104065b0fb81441,0x64b0eb435c520c410296ac1443,0xc735493148311d0102d5641444,0xe6b14b20c41025073155fc1445,0x86b94962cc31148101d55c144c,0xe6b16a4a0e31040629174c1501,0x63b52b73103114810296b81503,0x522c4d70cc10212c3a96d41505,0x732dc94358100c45228704150c,0xe6b14b424c520c4101d6ac1540,0xe69d89410a31040b328fb81541,0xe69cab41123128c10316581544,0x96354b71d0100c462917181601,0x96354b71d03114810197201603,0x96354b71d01018a41897281605,0x37354b6212101487308d50160c,0xe699883ad4520c4102498c1803,0x73350c729631148102496c1843,0xe699883ad4520c4102496c1883,0x83912a2b9a100c465b10d41a01,0xe6b16a4a0e520c4101975c1a03,0xe6b16a4a0e520c410197641a80,0x83912a2b9a100c465b0fa41a81,0x521d49435c3104065b10d41c01,0x96354b71d031148101975c1c03,0x96354b71d03114810197641c40,0x521d49435c3104065b0fa41c41,0xa7198743565204031250141e00,0x52316a4a0e3104067354041e01,0x96354b71d04198a20816302015,0x96354b71d03118a10116342034,0xd3316a4a0e520c41039418203c,0x96354b71d04198a20816642055,0xd325c752d01030831156342074,0xb61cc9435ca20c41014fc02090,0xb61cc9435ca10403214fbc2091,0x8634a67092322d4101d4102094,0x6220625a8256a40c3b8d102095,0x96354b71d0628c41011658209c,0xa4356c719231148101d58420b0,0xd6208a3952312cc10393f820b4,0xe6b16a4a0e6290610097742114,0x333085684484b80a3ad1bc2115,0xe6b16a4a0e628c41011778211c,0x96354b71d03118a10117782134,0x942d47635c3114810189242143,0x83b1265b9a312881014f982144,0x83b1265b9a102843214f902145,0xe6b16a4a0e520c41019788214c,0xa5b50671d2c20c41014c5c2150,0x43b4a6708695040b43084c2151,0xe6b16a4a0e6290610097902154,0xe6b16a4a0e520c410197982170,0xc5a0ea4b9a520c410189242183,0xe6acc8524e313081014c5c2184,0xe69cc520c410254b43084c2185,0x96354b71d0311481019798218c,0xb61cc9435ca20c41014f982190,0xb61cc9435ca10403214f902191,0x96354b71d04198a10097902194,0x96354b71d031148101978821b0,0x85952e3b1a2190060a8cdc2215,0x96354b71d03118a10116882234,0xe6a1864a8e520c4102d5402280,0xe699843a0a31040952d5382281,0xe6a1864a8e520c4102d5302283,0x96354b71d03118a10116b02284,0xd7256331d01030442a939c2285,0x96354b71d03114810196b8228c,0x43b4ab7310650c410256582290,0x96354b71d06284041896a42291,0x713486731232a9610214102294,0x96354b71d03114810196ac22b0,0x96354b71d06288241809a82843,0x42a5883ad426840e198d4c2851,0xa0b56c7212521cc31015ac2870,0x73250c539a31148102c5082883,0x83356c710e950c410155442890,0x63a56a435c5104032306142891,0xa4356c719231148101d53028b0,0x96354b71d0100c4629174c2a01,0xe69d693218520c410296b82a03,0xe591a2298684840c3a96d42a11,0x85992e3b1a3104052287042a30,0x86356a719231148101d6ac2a80,0x83b52c7148100c4b328fb82a81,0x83b5657248a30c410316582a90]),
(0x49830248b12c95e110b3a01,[],[0xe6b16a4a0e629062081640004d,0xe6b16a4a0e62904100cc10004e,0xe6b16a4a0e62906208164c00b1,0x60ca83104e5b547484d1400c5,0xe6b16a4a0e629062004c7800ca,0xe6ad864254710065204c6c0131,0x112d8742544198ad038ca4024a,0xe6b16a4a0e629062004ce8030a,0x84b0e41056a680a3338bbc0431,0xc594c81a4ee534410109580521,0xe6b16a4a0e62904100cdc80530,0xe6b16a4850731483100ed00708,0xc594c81a4ee534410109500720,0x508ad310295a18770cc1008c2,0x1131476b964198a8024db00a0a,0xe6b16a4a0e629062080ccc100d,0x419ca662d0e534410249781049,0x2510cd3946958588700ed010b0,0x39462219a86256a0b8ca410c2,0x394622190d5398b0a4db010c4,0x50cad310495a187704ce810e0,0x4094b73423324a76109501130,0x94296c734e6290620051101242,0x14a96c73507314831012fc1260,0x2610c93946e5b5480812fc1302,0x3896c734232a8864a13a81320,0xe6ad4441cc50804960d3fc200d,0xe6ad4441cc50804960d3f0208d,0x4094b73423324a76109582130,0x309437342c2ace82249782282,0xe6b16a4a0e6290620816e82411,0x150cad310495a18770164c2508,0x6215a9500623858b438bbc2510,0x430c4d380a86256a704c6c2520,0x94296c734e629062004d14280a,0xc2082d2812851d6670d3fc2881,0x150cad310495a1877016402882,0xc2082d2812851d6670d3f02889,0x150cad310495a187700ccc2a80]),
(0x2cc1c3206006c0c01e7bfc0,[0xa6600e84adaa],[0xc709a101cc52250b50d4700055,0xe490626a981020c72aca8c0145,0x9290e102d4c419a3138eb40454,0xe6b16a4a0e3118a10116540544,0xc719a31250102d4521d4bc0844,0x471da1015231194c5a12740845,0x9290e102d4c419a3138ee00854,0xc721a520c4102d473254f408c4,0xe49ca46a9031040662d1d40941,0xc3a4a45a143119c1034f480944,0xe6b16520c4a4a0e101967c1014,0x53b9a100c444994c5a123c1015,0xc721a520c4102d273294f41034,0x9290e102968619c3134ee01054,0xe6b02b52507314831016901803,0xe6b16520c4a484083996981811,0xe6b16522923104083996a01841,0xe6858b52507314831016d0240c,0xe6b16522923120e10196e02444,0xe6b16941cc520c410296e424c0,0xe62d410250311487334a7c3003,0xa3b9a1019231148c5a12943041,0xe6b16522923120e10196fc3044,0xe6b1620a928398a41806a830c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_8 : OK 14 L15.flatten (d14_1_8.map (fun x => x.1)) := bat_ok (by decide) d14_1_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_9 : List (ℕ × List ℕ × List ℕ) := [
(0x40f2700079f9cc300618cc0,[],[0xe6a98b41cc520c410255bc010f,0xe6b0c522d431040941d404014d,0xe6b161525073148310041001cc,0xe6b0e612d494040520d4500251,0xd6284b714894040730c2100451,0x8499a51b0eb51041038e780454,0xe6b16a4a0e3118a10116940544,0xe6b16a41cc520c410255180a30,0x8499a5230eb50403138e680c50,0xe6b1073148b50c410254f00e10,0x53a56a20c466840c438ebc1211,0xe6b16a0a507314831016b41230,0xe6b0c720c4b525010156441414,0xe6b1073148b50c410255e01610,0xe6b16a49cc520c410215241d00,0x43398b184054b447520dfc2015,0xe6b16a4a0e6284041896cc2051,0xe6b16a4a0e3104062916d82141,0x53b9ac20c46504085a4df02211,0x72a588219a31040b538c042241,0xe6b16a4948838c410196f02a10,0xe6b16a4a0e520c410196f42a40,0xe6b16a49cc520c410217002d00,0xe6b16a4a0e6288241817082e00]),
(0x206e81e3070018638ec5020,[0x4102d8538c86,0xa06106142c49,0x208c8552d87],[0x83986262c8a2840e6a414000a9,0x83986262d440940e6a413400d1,0x83988362caa1040e6a432002a1,0xc7344931d632150102944808a8,0xe6b16a4a0e1314831016c00914,0xd7304b2994448ce80053380a81,0x849ca66348a189c102c9540aa0,0xe6b16a4a0e6290610096dc0b04,0xd7306b31d45491010093400b80,0xe6b16a4a0e6290231016ec10a8,0xb6390d314e248d4101133010d0,0xc734493996a290610214481114,0xb6390d298e21a5410113041148,0x33990e2888a62d210340b81414,0xe6b16152507314831017101418,0xe6b16a4a0e6290610097241428,0x8188c72a98b735210103141840,0x6215076b98950d610088902244,0xe6b16a4a0e62906100974422a0,0xe6b16a4a0e6290610097542444,0x7110c82a98b7352100c1b42c04,0x8190c72a98b735210083142c20]),
(0x2660e1e03cc01860c039df8,[0x10902d4320445,0x1280ad4320045],[0xe6b16a18928398202916bc0029,0x9531ae08165410c311cee0002b,0xe6b16a290624a02039970c0069,0xc31c6412ca942820734f6400a9,0x9531ae411651882031c60802a1,0xe6b16a189283982029172c0829,0xe530c72912d1882042d6a00a21,0xe6b08b525073144100d7380a60,0xe51d0c2b52620c4102d20c0aa0,0xe52d2c3148341c41034ff80b80,0xe6b16a1890931c2021572c1029,0xe6a8e6290624b02042d6981409,0xe6b164525073144100d73c1418,0xc7212a29062081673354f41803,0xe6b16a290624242031d70c1809,0x9531ae08166290623a06042221,0xe6b16a41cc520c410257682260,0xe6b16a41cc520c4102579c3400,0x95a1cd08062398a45309f43401]),
(0x49830608390e9ff80039c00,[0x85401c260c26],[0xe6b16a4a0c520c4101d7602898]),
(0x2c32c0e18186c0c0618331e,[],[0x339901014445316e6a40b80055,0x83986e6b164514410240b80154,0xe2b58b5250730403110b240b03,0xe6b16312928398a10117101054,0xe6b16a4a0e629062081730140c,0xe6b16520c4a4a0e10197341414,0xd6296521cc940c41038b281830,0xd6396521cc940c41028b282c00,0xb6b1c1020ea48c452197343050,0xb6b1c2090662a0ea48173030c0]),
(0x49830308992687e4109af00,[0x3238ec12161],[0xe6b16a4a0e629062081714004d,0xe6b16a4a0e62906208171c00c5,0x728c89130ce5b50102861c0524,0xe6ad871954641041024e300630,0xe6b16a4850731483100ed80708,0xe6b16a4a0e62904100ce740710,0xe6b16628d4740881024db808b0,0xe6b1662914740c410244d00a30,0xe6b16a4a0c710403290c781049,0x419ca662d0e534410249b0104c,0xe6b16a4a0e62848310146410b0,0x394622190d5382b624ca410c1,0xe6b16a4a0e62904100d4e810e0,0x419ca662d0e534410249a41248,0x14a96c73507314831013001260,0xd7106c3896a315210213541308,0x9515c66b1643890100d09420b0,0x94296c734e62904100cdec2430,0xe6b16a4a0e6290610097702508,0xd638cb524a438c410210bc2510,0xc49ccd51483589c10215fc2884,0xe6b16a4a0e62906100977c2890,0x94296c734e62904100ce902c10]),
(0x21b2872c04266063a60401e,[],[0x839862228a1039ac5a40f800a5,0x7418811a8022b9ac5a40f80285,0xe6b16a4a0e62840418974002a1,0x33990e2256c684022a80b808a1,0x71988c425ae584022a80b80a81,0xe6b16a398a41040940d72410a1,0xe6b16152507314831017341460,0xe6b16a4a0e60948310174814a0,0xb290c76290d704031253101540,0xc6b9265a0aa38403110b981900,0xc6b9265a0aa38403110b9c1940,0xd6116a4a0e628403138b981980,0xd730e45984a2840940d7242281,0xd731475a4c1414831017342310,0xd731265a02a394831017482380,0x55918d329c7404031253102510,0xd6396a4a0e628403110b982c00,0xd6396a4a0e628403110b9c2c10,0xc691265a0aa38403138b982c80,0xe6b16a4a0e6288241817503003,0xe6b16a4a0e6284041897583081]),
(0x43c1c02198180f0f1e7b300,[0xa63ada04890a,0x1072a9a04b0cb,0xa602d2809d42,0xa0599070b542,0xc55a02753520,0xa6580e80b542],[0xe68d2a58404119053b0a740115,0xe6b16a49483120e101976c0134,0xe6b04a5a126394610114900154,0xe6b16520c4a4a0e10197840314,0xe6b0c522d431250101d4b80444,0x53a483119a102d4c438f000445,0xe6b08312d4941cc10156480454,0xe6b1073148312d4102552404c4,0xe6b08b50c4941cc101535c0514,0xd7188a3ad810150312547c0544,0xd710a31296101d264309d81045,0xe6b08312d4941cc10156501054,0xd5b94100c4941cc52316e418c0,0xe5b1a941cc1014831296d02700]),
(0x48631808390ea7b880c01f8,[0x6270409334e8,0x1c0398436202b],[0xe6b16a4a0e23142020d2380069,0xe6b16a4a0e620c410157b028a0]),
(0x48e31008394ec7f800001f8,[0x106034e128864,0xe8019c220c25],[]),
(0x58301c027b07433cf800cc0,[0x83380ab0a8c2,0x64381650a8c2],[0x70b465518824380b624c800095,0xe6b16a4a0e6290610097800154,0x63ad482b1c4104034b48d80291,0x940d86234eb508a10392680294,0xe6b16a4a0e520c4101978c0540,0x8225c661ca31040a5b4c040541,0xe6b16a4a0e3118a10117940544,0xe69147498ac58403120c180550,0xb238c8635253840312945c0a90,0x84994b6948c38403138db40d10,0x53a4cd5a8831040c438edc1281,0xe6b16a398831250101565c1284,0x53a5a652c831040c438da01501,0xe6b14b31c83125010156681504,0xe6b16a4a0e520c410194b81940,0xe6b16a4a027314831017b81a80,0xe6b16a4a0e520c410194bc1c40,0xd5b907524c1014831316e01e00,0xb1388641ca35040d624ce42051,0xe0b58b52507314831017d42070,0x72a483620466840b538c582091,0xe6b16a4a0e628c410117dc2150,0xe6b16a4a0e6284041897e02211,0x53a4ce52c8310408634f002281,0xe3316a4a0e520c410354c02830,0xe6b16a4a0e520c410198202a80])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_9 : OK 14 L15.flatten (d14_1_9.map (fun x => x.1)) := bat_ok (by decide) d14_1_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_10 : List (ℕ × List ℕ × List ℕ) := [
(0x483314091946939c806701e,[0x1c0394c15a04c,0x41701262b4e8,0x41700c92b4e8,0x22018ae49d0d],[0x96082e1810469ccb5156780055,0x38cad3102a7092c5a0c6c0065,0x71cc1291a3531624a0d1c0095,0xe6ad8642405228e3104c800115,0x329d8b7348911941020e540264,0xe6b16a4a0e620c410152d00360,0x84b0e41040332d456b8bac0415,0xe6ad8642405228e31050fc0505,0xc594ce1904a69d010249640514,0xe6b16a48d07314810094cc0740,0x24b0c32910e3a961034bf408a4,0xe6b16a4a0e620c410155dc0a60,0x50cad310277092c5a0ce81085,0xe6b16a4a067314810097c8108c,0xe6b16a4a06511cc10114e810a4,0x30c483848c495ab538c641105,0x94296c734e4118a100d51c1224,0xd72d4c41cc9194810094c01320,0x9515c66b04742c8100d0b020a4,0x38cad3102a7090b624c6c2105,0x86148e5092b69cc100d3c82504,0x66250e510ab6840311d4202540,0x94296c734e620c410152f02860,0x6520ed590ac704031255a82890,0xe6b16a4a0e628c4101180028a0]),
(0x48e31009390ec7d841001f8,[],[0xe6b16a4a0e23142020d60c0069,0xb128a6410693b42073114400c9,0x51996a4a0443b020734d300429,0x94296628c823b020734d300449,0xe6b16a4a0e6188202917a00461,0xe6b16a4a0e6188202917a40521,0xe6b16a491073144100d7a80720,0xe6b16a4a0e620c410157ac0f00,0x8218aa589233b4207311441029,0xe6b16a4a062398202916381089,0xe6b16a4a0c520c4101d7b01098,0xe6b16a4a0873144100d7601320,0xe6b16a4a0e620c410157b41b00,0x94296c734c7188202917a42441,0xe6b16a4a0e620c410157bc2500,0xd638cb524a4188203a12042501,0xe6b16a4a0e620c410157c02700,0x94296c734e43144100d76028c0,0x94296c734c720c410157b42a80,0x92296c734e83144100d7a82c40,0x94296c734c720c410157c02d00,0x94296c734c720c410157ac2e00]),
(0x48c31208390e8fa88181fc0,[0x4370409234e8,0x43704083b489,0x1c7200225a46c,0x8e380236204b,0x41181c469d09],[0xe6ad844244a19c203152b80069,0xe6b16a4a0e4188203152b80249,0xe6ad864244a19c202152702091,0xe6b16a4a0e6188202152702111,0xd394cc2250b50c410398982510,0xe6b16a4a0e520c410198d82540,0xe6ad854246a21c410198d82888,0xd398ab4906c520410398982890]),
(0x6130e0211f004c23269f01e,[0x833b16d41409],[0x408cc8101ae61d455a51900085,0xe6b16a4a0e6094831017c400e0,0x228c013a54e6910662cf1c0115,0xe6b16a4a0e6284041897cc0141,0x71b0452254e6840832c9740a11,0x62a08c3a54e68c4102d1b00b10,0xb531cd40d273148100896c1413,0x83a5cd20ca1019425b0f9c1415,0xb439a53b08a48403119688141c,0xe6b16a4a0e6284041897d01811,0x941c8652d8e68c410145581a10,0xc11c642a54e6a0c102cf602114,0x8110e51a92e6998102ca9c2414,0x6229093ad8e68c410145502510]),
(0x261ee020c4c00760c0c61f8,[0x430b16930107,0x2260cc7481a8,0x43004e6431a9],[0xe6b08b525073144100d5ec0a60,0xe6b16a4a0e620c410153780aa0,0xb335cc41d4920c41014b080b80,0xd73126290625a02051d7481409]),
(0x60e13028040f38c00e39df8,[],[0x6214e942963130207345580849,0xb2a98e6a50208083398ab40a41,0xc52dae3a50520c41018a4c0ac0,0xe6b16a49cc520c410217d81600,0xe5250730c4522c20634fec1809,0xe69d8b5250520c410197e82500]),
(0x6130e0211f004c2361830de,[0x833b16d49408,0x6401cad4b168],[0xe6b16a4a0e628c410117e400ac,0x83adcd519891948100978800c3,0xe6b16a4a0e6290620817ec00c5,0xe6b16a4a0e628c410117f00160,0x64a16c2b48e50c4101cf400560,0xe6b16a4a0e6284041897f408c1,0xc5b9a9520c52040311d7e40960,0xe6b16a4a0e628c410117f80a30,0xa4384b4906628407634e500a81,0xe6b16a4a0e628c410117fc0b10,0x7328ae4b58858c410116fc0b80,0x62adae5112760c4102135c1230,0xb531cd40d27314810089701430,0xe6b16a4a0e62840418980c1821,0x852c87495ac7040311950c1830,0x9628e831564104037354241841,0xe6b04652488184072ac9b01a01,0xa698e572c8860403124f441a10,0xb4082a4900628dc7634cb42085,0xd1b1283888532d410394442114,0xe6b16a4a0e6290610098142184,0x8009cd091261a9653b09d02405,0xe6b16a4a0e6290610098242414,0x62adcd5208760c410256502430,0xe6b16a4a0e628c4101182c2510]),
(0x207e83230700136cb81cc00,[0x222b1a91a004,0xb194c713481,0x83580a23b026,0x18b194c70b482],[0x83986262c8a039a50a414c00a5,0xb1b5cc5250731481008b0c0a0c,0xe6b16a39883125010153800a84,0xe6b16a4a0e61040520d74410a1,0xe6b16a4a0e628c410118181150,0xd730e44a166184025157241421,0xe6b16a4a0e628c4101181c1450,0xe6b16a4a0e628c410118442340,0xc22dcd4a0e628c41028a302c10,0xe6b16a4a0e628c410118a430a0,0xd314893b14870c4102c8483140]),
(0x49130208992693c4109bf00,[],[0xe6b16a4a0e131483101804000f,0xe6b16a4a0e629062081808004d,0xe6b16a4a0c3290e1008bcc0058,0xc6a0ae31c2b501221901f40059,0xe6b16a4a0e629062081810020d,0x22ad864254369c81038bd40258,0xe6b16a4a0e629003104cf00309,0xd728ec4256628c82081808040d,0xd728cc4256329c81008bcc0414,0xd63828398ab524021901f40415,0x84998b1154371c81034bd40614,0xe6b16a4850731483100ee00708,0xc594c81a4ee53441010a840720,0x94296c734e629062081810080d,0x84998b1154369c81038bd40858,0xd728ec4256628083104cf00885,0xd7290c0a567310a3100ee008c4,0xb620e548cce509a1010a8408e0,0xc6a5005b88231c612a82540a11,0x9429662918768c410384e40a30,0x22ad864254371c81034bd40c14,0xe6b16a4a0e62848310147c10b0,0x2730835a92531d0103581410c4,0xe6b16a4a0c3208a101d25c10e0,0xd7212b1914c29c410194901130,0x84b0ea6b96628083104cf01205,0x14b10a6b967310a3100ee01244,0x9194e85b0ce509a1010a841260,0x4094b73423324853b09581301,0x9610a71a8ce5b4410213f41320,0x322d286b94c29c4101949020b0,0xd728ec425662902310147c2130,0xa5b12370885320e10358142508,0xd728cc425632144101d25c2520,0x94296c734e629003104cf02809,0xe6ad4202023324853b09582881,0x351ca44b0ce5b4410213f428a0,0x90a96c7350731483100ee02c08,0x34a0c562cee53441010a842c20])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_10 : OK 14 L15.flatten (d14_1_10.map (fun x => x.1)) := bat_ok (by decide) d14_1_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_11 : List (ℕ × List ℕ × List ℕ) := [
(0x6130e0211f004c23271c31e,[0x160698a123843],[0xe6b16a4a08100ce61157ec00a5,0x85a4c76354e28c4101169800ac,0xe6b16a4a0e62840418982800c1,0xc5b9a9520c7284031117e400c3,0x231c011914e6b1654a180800c5,0xe6b16a4a0e6290620818300105,0xe6b16a4a0e628404189834010d,0x232801190ee6ad854258100145,0xe6b16a424e2184062157f40151,0x20ad090298d71cc3290ccc0505,0x62a16c49d4470c410351d40550,0x232801190ee6b1654a18100885,0xe6b16a4a0e62840410d83408c1,0x231c011914e6ad854258080905,0x85a4c76b14570c410116a00950,0x3115095a98d7040431c6000a11,0xc6a44b71c851840652127c0a81,0xc6a48b3b8c5504031212e40b10,0x83a5cd2994458c41030f881450,0x9628e8190a0099627353cc1805,0xe6b16a4a0e6284041898501811,0x9628e82996470c410354281850,0xe6b0884a8c53840312cac41a10,0xb68c4c71c8a299210212e820a4,0xb4104a49dc51840663524020c1,0x20ad092298d71c05198cf02105,0xb6988c3b925504031212ec2150,0xe6b16a4a0e6290610098642184,0xe6b16a4a0e628c4101186821c0,0xa218e92ad0e68c410309fc22a0,0x622d092a98d70c4101c5e42310,0xe0b58b525073148310186c2380,0x6111281b14e6aca101c6102424,0xe6b16a4a0e6290610098742444,0xa219272a16d704031309ec2450,0xe1156c498e322141034fa02504,0x649c855a90d70403130a482510]),
(0x41f3800c63074330e000cde,[0xc519d4b6b080,0x83680e64aca8],[0x610d4c39561011287349a40445,0x72b9266b0831040b428dc40541,0xc1246e52da4304083952fc0851,0xc224ce52da3104083953000c41,0xe6b0c520c4b5040941d5cc1051,0xb61d466a12520c41039040114c]),
(0x47c38001981f0c031e7b300,[0x1073254b030ad,0xc5500e813561],[0xc72ce86a841018a34912ac0445,0xe6b16a48c48398a10118380514,0xe6b16a49483120e10198700d04,0x43086e69501028eb624c881045,0xd7296762501014831195d4110c,0xd7296860c49214c101d5d81114,0x83b1442acc3125c10357dc1144]),
(0x4f0201e1c78038380e39df8,[],[0x7425c3134c102ca45310e00049,0xd72d0521cc102543131764004b,0xe6b165229281882039983c0059,0xe6b16522928188e1019840005b,0xe4a0ed30c45228205b10e00109,0xb635ca4948101d0311983c010b,0x85b9a73148a188204b17640119,0xb635ca4948708103119840011b,0x85b9a7614c3128202256880149,0x7425c5335810114312cf88014b,0xe4a0ed614ca1882022cf880159,0xe5a90c69cc2080a41a44340507,0xe4a0ed30c45228205b10d00509,0x84b9a73148313161028f6c050b,0x64a1a758c4a290206395700519,0xc4a8e3120c1038a45b54180849,0x7425c3135810194522cf80084b,0xe6b16522928188203998480859,0xe6b168398a41a84102584c08c8,0xe629283906d3144102d62008d8,0xb635c9514810186241d83c0909,0xe4a0e668c45231610290e0090b,0xe6b16a49488188203998540919,0xd72d0531d81010625256340949,0xe6b16a498a41a04101d85809c8,0xd72d0629d82080835244040b41,0xe6b0eb5250520c410198600bc0,0xe6b165225431202031d83c1049,0xb635c52292101d03119854104b,0x7425c3119ab080a46290e01059,0x75258830c4522c207354181109,0xb635ca4948101d03119848110b,0xe4a0ed60c4a2902032cf801119,0x85b9a7614c3128202256341149,0x85b9a7618a41a84102440411c8,0xb635c62a0e20808352584c1301,0x9531c41a0e2081a62ad6201303,0xb635c62a9220808341d8581341,0x7635c942d42080a419986013c0,0xe6b168398a2080835258781401,0xe6b168398a2081441a587c1403,0xe6b16941cc520c410298801407,0xd72d8730c41024a44293441409,0xe6b1673148312921021888140b,0xd725073040b188a45308b81419,0xc6a5c732d42080a41a060c1438,0xd629cb41cc2080a41a50101500,0xe5a0e9518a2080836350281501,0x76a9c9418a2081841ad0281503,0xd629cb398a41a04102500c1508,0x75258830c4522c207354001509,0xd629cb398a820c410250081518,0xe6b16941cc520c410298a01700,0xc6a54629062081075b83dc1701,0x7425c3134c102ca45310d02049,0xd424c311d6103145239570204b,0xd7250521ccb08062628f6c2059,0xe6a5073314520c4102c4342078,0xb639aa4a0e520c41018a942407,0xe6b16731483128204a18b02409,0x84b9a101cc523163129038240b,0xd725073040b188a46290382419,0xd731683a922080a4198a942438,0xe4b58b51cc520c4102060c2807,0xb635c62a0e41a8410258782808,0xc5b9a311cc5220204a93442809,0x84b9a101cc5229631308b8280b,0xb635c62a0ea20c4102587c2818,0xb635c521cc9080625218882819,0xb635c732502080a41a98802838,0xe531a732d0520c410250102840,0xe531a62ace20808342500c2841,0xe531a62ace2081041a50082843,0x742dc62a5441b0410350282848,0xc4a8e3120c1038a45b54002849,0xe534e62a50c20c4102d0282858,0xb635c732502080a41a98a028c0,0xa4b584198a83ac410383dc28c8]),
(0x48a31008391e87a88181fc0,[],[0xd6248e428451ac203986f40069,0x2498ee1a1842a8205b53c80249,0x76b163489c6520202152780341,0xe6b16a4a0e62902018985c0421,0xe6b16a4a0e53088100d3ec0423,0x84998a2144b38c207343f00429,0xc6b8a952164188203986f40449,0x9429662906c388207343f00461,0x24998720d0b514207343f004a1,0x511d6a1a12c310207343f00521,0x44b0c569d0b50c410394a80710,0xe6b16a491073144100d4d00740,0x3438e6125842a8205b53c80849,0x838cca139ab624202152780889,0xd728ec224ab3204100d4d008a8,0x94296c1b4e6290410394a808b0,0xe6b16a4a0e62902010d85c0a11,0x74296519126634410394a80a28,0xe6b16a4a0e62904100d8980a48,0x8394ca20dab624410394a80e40,0xd728cc4244b19c202152781091,0xe6b16a4a0e62904100d8ac10a8,0x54b0e66a08b5384100d4d010b0,0x96148650d07708205b53c81111,0x858c89131a5728203986f41121,0x2728c341dab624202152781209,0x44b0ea6b8ab3204100d4d01228,0x36b16a4a0e6290410394a81230,0x86148e5092730c205b53c81301,0xd394cc2250b5384100d8981310,0x419d861250b514207343f01421,0xa10cae5b5844a0203986f41501,0xa198854b107708205b53c82091,0x26248342da5728203986f420a1,0xe6b16a4a0e6188202152782111,0x3429672892c310207343f02421,0xb6b8a3509844a0203986f42481,0x86b166495c75104100d4d02510,0xd728cc4248b29c4100d8ac2540,0x910d6c3b5c6520202152782841,0xa138854312730c205b53c82881,0x76b165491c65204100d8982890,0xd394cc2250b50c410394a82c10,0x92296c735073144100d4d02c40])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_11 : OK 14 L15.flatten (d14_1_11.map (fun x => x.1)) := bat_ok (by decide) d14_1_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_12 : List (ℕ × List ℕ × List ℕ) := [
(0x3e03e00380e00f0f1e7bfc0,[],[0xa4a0e62b8836882062d8840091,0x730405238626250b5355b40093,0xa4a0e62b8836b04102d88c0097,0xa4a0e62b9a41882062d89000b1,0xb52507339a520c4103189400b3,0x83a92d20cc57082062d8900191,0x942d4d290e670c410318940193,0xa4a0ee315a4188205b188401b1,0x73394520d285882063502c0411,0xa4b9a208107618a41ad89c0413,0x7329c520d286b04102d02c0417,0x94394520da73082062d8a00431,0xa4b562081c4198a83b13b00433,0x83b9262b483608205a96200491,0x5229a31302059cc94395580493,0x62b9a41a968388204b0ff804b1,0x83b96a20cc5688204b184c0591,0x83adc62914960c4103444c0790,0xb51cc943441014837304540c81,0x41a0e62b4410316a4b83c80c83,0x73250c5a841014836b98600d81,0x62b9ac5a92838c410106600f80,0xe51cc942ca41882063502c1081,0xe6a9283b041018a41ad89c1083,0xa71cc9434a41b04102d02c1087,0xe4a0e41b0c5688205a96201091,0xa6948102c6261cc94395581093,0xe5a0e62b544188204b184c10b1,0xb720ea4b0c520c4103444c10f0,0xe5250d398a41882062d8a01181,0xd5a92e20c41018a83b13b01183,0xe698ab41c83508204b0ff81191,0xe6b1662910750c410258b81410,0x95390520ce6588206350241411,0xa5b122080836a0e62b842c1413,0xd731262914838c4102d8b81430,0x85b52208187314835390101431,0xc5b9a83a8c520c410258b81480,0xe4254732ca4188206350241481,0xc4a9641b441020e62b842c1483,0xb6a907330a448c410384c41490,0xc3a1662a883488207351f41491,0xb6a9073312520c410384bc14b0,0xc4b5ca41cc520c4102d8b81580,0xd4a16c39841014835390101581,0xa42da9290e660c410384bc1590,0x732d4208128694837304543011,0x839062080c56b16a4b83c83013,0x941cc20818b514836b98603031,0xe698a941d8b50c410106603070]),
(0x49930208992e93e4109ae20,[0x36a1460b0e2],[0xe6b16a4a0e43144100c75c000f,0xe6b16a4a0e6290620818a80049,0xe6b16a4a0e62904100cc24004b,0xe6b16a4a0e629003104bc0004d,0x94296c734c710403290c8400c9,0xe6b16a4a0e629003104cfc020d,0x209d4b4a18629003734c8c0249,0xe6b16a4a0e629003104d000309,0xe6b16a4a0e6290610098b40430,0xe6b16520cca49c410215f804b0,0xe6b16a4a0e62904100cdd80530,0xe6b16a4a0e62904100ce500630,0xe6b16a4850731483100ef40708,0xe6b16a4a0e62904100ce800710,0xc594c81a4ee534410109f00720,0x94296c734e629003104cfc080d,0x942d471058629003734c8c0849,0x402843418ed730255a51ac0885,0xc598a720d0e534410249e808c8,0xe6342a5a4e3418440151540a05,0x942d4c100e629023734cc40a09,0x94296c734e62904100ce500c30,0xe6b16a4a0c710403290c841049,0xe6b16a4a0e62848310148010b4,0xd6244e428053996320471410c5,0x7299834088e535610251a810c8,0xe6b16a4a0a4188c101d8bc10cc,0x63a1a34888b531c101504410e4,0xd7250a20d6c2984101d48c1130,0x830c4a200ed730255a51ac1205,0x419ca662d0e534410249e81248,0xe6b16a4a0e6290610098c41300,0x150cad310495a00c3b964c1301,0xe6b16a4a0c520c4101d6001308,0xe6b16a4a0e62904100d7701310,0x9610a71a8ce5b4410213b41320,0x41956c734ca49c410215f81430,0xe6a8a33088862ce1024f381510,0xe6b16a4a0e6290610098c81700,0x41a9096b96c2984101d48c20b0,0xa5b12370885321a101d8142130,0x94296c734e62904100cdd82430,0x610caa7348862ce1024f382490,0xd728cc425632144101d2642520,0x94296c734e629003104d002809,0x94296c734e6290610098c42880,0x6234a30a8495a00c3b964c2881,0x94296c734c520c4101d6002888,0x94296c734e62904100d7702890,0x351ca44b0ce5b4410213b428a0,0x90a96c7350731483100ef42c08,0x94296c734e62904100ce802c10,0x34a0c562cee534410109f02c20,0x94296c734e6290610098c82c80]),
(0x601c9824c4c087e700c61f8,[0x23408c76b00b],[0x71b04532c894382053497400a9,0x83a5cd2902032c6253103c1489,0xe6b16a41cc520c41024a101498,0x41a9ae5b12839441018e1020a8,0xe3b10952cc520c41034b1c20e0,0xb325cd41c62080a4530f182481,0xb2a1ae3992c20c41028c4024a0]),
(0x48e31008394e87b881c01f8,[0xc06a1450b082],[0xe6b16a4a0e6290201898bc0049,0xe6b16a4a0e23148100d27c004b,0x7299834092b238205351a80069,0x94296c7348231c20194e500249,0x72998e4112b080625351e40261,0xe6b16a4a0e4188203152e40341,0x7425c458ccd51441030e200708,0xe6b16a491073144100d4d40740,0xe6b16a4a08231c20194e500849,0x8239863952b080625351e40861,0x922da831cae0806253102008a1,0xc6b8a9521660806221c67c0a21,0x942d4c310e5188207352b00a41,0xa62dc7494cd20c41020e0c0a60,0x931dc85156d20c410311500e40,0x63a1a3488ae22c2053104410a9,0x96b94861ccb20c41014a2010b8,0x96148650d023b8205b539c1109,0x63a1ab490ae080625310201221,0xe6b16a4a0e620c410158d01300,0x66250e510a7080625b54201301,0xe6b16a4a0e62904100d8d81308,0x76b92a614c820c4102cae81700,0xa198854b1023b8205b539c2089,0xe6b16a4a0e230c2021527c2109,0xd728cc424835944101d8ac2508,0x94296c734e4188203152e42841,0x94296c734e620c410158d02880,0xa23909330a7080625b54202881,0x94296c734e62904100d8d82888,0xb191c93a0cd51441030e202c08,0x92296c735073144100d4d42c40,0xc2a92e3b4c820c4102cae82c80]),
(0x207e87230700036cb81cc00,[0x832ad4711801,0xc115091a824,0x64594c70a802,0x22600a442c69,0x83580a133047],[0x83986262c8a039a50a415400a5,0x83988362caa139a102435402a4,0xe6b16a4a0e628c410118c00350,0xd7308b31d454244100d2e00a84,0x849ca66348a7040312c2200aa0,0xe6b16a4a0e628c410118cc0b10,0xb6b1c541d49304031117341403,0xe6b16a20d28104073157581421,0x54a1cb3b08650403134dac1940,0xe6b16a4a0e620c410158a422a0,0xd3148961d0a58c410388482340,0xa594c44a0ec684031393202450,0xc6b9643992828403128a302c10,0x7315644358a704031253b83140]),
(0x4473800c18c65360a06701e,[0x1202b56412061],[0xd71947208a81ad8102544402a4,0xe6b14b314831040941d4240581,0xe6b16a48507314831018d40850,0xe6b0834a0e612d4101568010a4,0xe6b16a4a0e628c410118dc12a0,0xe6b16a4a0e6094831018e022a0,0xb115c9190ca40407634e542481,0xa215893a0ce68c4102d7fc2680]),
(0x207e81e307001867cec6000,[0x620ad8538086,0x23588a43b006,0x62004c72ad44],[0xe6b16a41ca4188204993900a81,0xb6b1ca20cc541c410257301418,0xe6b16a20d28398410157501428]),
(0x44f2303061e130c00618cde,[0x64680a65a12a,0xc5180e84b08d,0x832812d42cc7,0x1a01a54b30885],[0x8498620b0eb510056b91040055,0x62356c195010384a3a50ac0245,0xc72c696a0ea104062908fc0251,0xc6a84b725052040730c1700451,0xe6b16a48c48384062918e80911,0xe6b16152507314831018ec0930,0xc72c696a04a2040531c8d81051,0xe6b16a48c48384062918f01111,0x53a58820c466840b538bf81211,0x72b9ac21943104085a4dc41241,0xe6b16a0a507314831018f822c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_12 : OK 14 L15.flatten (d14_1_12.map (fun x => x.1)) := bat_ok (by decide) d14_1_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_13 : List (ℕ × List ℕ × List ℕ) := [
(0x60e1c00639f0c7c70001df8,[0xe86802333845,0x1070b5c328044],[0x7329c9694831310102d6fc010b,0x62a18749163128207351b00149,0xa4b1c839062081662b4e240c03,0xd5b1c311cc1020a452504810c9,0xe6b168398a20808352590c1801,0xe6b168398a2081441a59101803,0x9629052040732c627353d01809,0xb535c941cc520c410306f81c00,0xa4b5662a0e20808373043c1c01,0xc4a9c4198a83ac4103504c20c8,0xb4194938403138a46352942109,0xe6b16a4a0e520c410199182140,0xb625ca315a2080833a0e142141,0xe29d864a1641a8410352282148,0xc429c969cc520c4102caa821c0,0xa4b5c62a0e41b04102d7682308,0xe6b1673292520c4102191c2340,0x83adca61062080c54b4eb82501,0xe3b58b5250520c410199202700]),
(0x54c2303018190cc01e7bfc0,[0x41680645392b,0xa6580e84b14d,0xb3292d408a7,0xd1254b21423],[0xe6b04102d4941cc520d4980055,0xe10c896a981020c72aca840145,0x32384d4a0c72a98102ca840254,0xe6b16a4a0e3118a10118e40444,0x3134ee291210194c5a12680445,0x32384d499053a961030a840454,0xe214e96a9031040662d1cc0541,0xc215275a143119c1034f440544,0xe6b0c522d431040941d4280641,0xb6394968c4101cc52216e4090c,0xd7288538c4c599210212d00914,0xb639a84948311cc1028a700930,0x53a88b419c1031231357fc0944,0xc5b9a9518a1020e31118e41044,0xe10c896a961019053b0a841045,0xd38c457194c591210212681054,0xc339a42840942d4311d4281114,0x53b88d484066290312d1cc1214,0x54b08b399c102143134f441244,0xe6b16a4a0e3118a10118f41444,0xe6ad8941cc101483128a702203,0xa235c72992100c4c5a12d02241,0xa214e85b123119c10357fc2244,0xe52d8d49cc520c410216e422c0,0xe6b16a4a0e3118a10119002844]),
(0x461f8000f8f07878f039c00,[0x620b56920105,0x620056a2a124,0x434040d5952a,0x624052b68144],[0xe6b16a29107189210193600223,0xe6b1073156a20c4102552809a0,0xe6b0a45a9280806231d5d010a1,0xe6b1073156a20c4102570811a0,0xd5b8833154941c410306a81980]),
(0x41f380027b07433cf800cc0,[0xe41b566100a1,0xe468cc512c01,0x64380ab0a8c2,0x833b5650a8c2,0x643b566080a2,0xe01b42232485,0x64380a60a9a2,0x6429d4b680c1,0xc522da753060],[0xe6b16a314831040941d42c020d,0xe6b16a4a0e520c410198fc028c,0xe6b16a4a0e520c410199040540,0xe6b16a4a0e3104062919080541,0xe6b16a4a0e628c410119140550,0x73316a7212520c410354dc0930,0x7331697214520c410358700d40,0xe6b0833984b5250101568c1094,0xe6b1075a8c520c410256f410b0,0xe6b16a4a0e628c410119501150,0x76a98b32505204031392941830,0xc121c431461024ea5b551c2405,0xc225c641ca31040a5b53002441,0x53a8ce625a1011631217fc2444,0x73312b439a520c410298702540,0xe6b1073148312d410259002604]),
(0x603d802402e0f08f007bfc0,[0x81189005356c,0x640880d5b10a,0x241880c4354b],[0xe6b16a4a0c520c4101d9241500]),
(0xf0c33c1f87e3c3c6180000,[0x1070812a23043,0x22380644990a,0x1388644990a,0x71212a1b024,0x107500225912c,0x64080a63b848,0x12a3816c13501,0x41200e832865],[0xd70c4a4840c59cc52214300113,0x7499a31040c42d452392f40415,0xe62d43125073040d2153680451,0xe6b16312928398a101145c0454,0xe6b167314831292102143004c4,0xd720e62840c58c4a49145c0511,0xe6b16a48c48398a10114a40514,0x93b10b5148668c410392f40550,0xe6148b50c494040d31d4c01111,0xc71cc52040940c4d52ca7c1301,0xe62503135473148102ca7c204c,0xc72501034c522d4311d4c02444]),
(0x601cb824c4c007e700c61f8,[0x23008c75b10d],[0xe6b16a18928218203957d000a9,0x83adc9634c520c410290280487,0x83a5cd2902032c62530fd00489,0x5229ae5b0623212101d0d4048b,0xe6a507598a4080626290340499,0x62a16c188e9238205351c004a9,0xe6b16a491073144100d9281900,0xe6b16a4a0a41882039992c2481,0x8329ae5b0a40812311d0f82483,0x93a1cd29020328625b0b642489,0xc5a1cd524c520c4101c8642498,0xe6b16a4a0e620c4101593024a0,0xd3a8885b0a6080624b909024a1,0xa59d097358321441018b3424a8]),
(0x307283031cc0136fbe04000,[0x41214c75b460,0x47098a47006d,0x4121d6533460,0x22214cb03467,0x473040d195c4,0x41194c76348b],[0x74182562403135ca22c10800a5,0xe6b16a4a0e628c4101193c1150]),
(0x601cb82c04c0076730c61f8,[0xc7021835044e,0x4100ce66b10b,0x43080c75a18d,0x62004e66a18b],[0xe6b16a2092830c2039580c0129,0xe6b16a4a0e61882029193401a1,0x62a16c208e91b8205351c80429,0x83a5cd59862080a4530fd40581,0xe6b16a20909194203998500829,0xc6a4cb28dc7228410218d80a28,0xe6b0cb5250720c410159100a60,0x83b1ae4a8c520c4102c2341380,0x9628e8310202b8625b542c1809,0xe6b16a491073144100d9481818,0xb418aa209271b0207352a42029,0xe6b12752c6229820220b502409,0xb625ae28d4621c41020df42428,0x76b0ce5a8a4080624a10f82481,0xe6b16a4a0e620c4101594c24a0,0xc5a1cd524c520c4101c86c2580]),
(0x303a41918a63c0086d68201,[0x146094836880e,0xc5029237044d,0xc1500ae1a5a4,0xc12814d191c9,0xca014836844e,0xa30da412c25,0xa60a9236880e,0x3208265a54c],[0x8398a313164505cd0246580152,0x8398a31312a205ae02c24c0252,0xe6b16a4a0e629062081940080d,0xa2312e5a0ed004c510c5d80905,0xa0b12e5a0ed10cc52009280906,0xe6b16a4a0e6290620819541089,0x46b0a20acc371c095211ec1450,0x77312d0a8625a0853016dc1608,0xe6b16a194c221d000a53381610,0x3399887152a22c410341081640,0x4119801a12d72c2551c0ec1830,0xc3914332162285cd4808282150,0xe6b16a4a0e6290620819582181,0x86ac23618e2025c42a92342604,0xc38880321212a9ae58c0ec2a01,0xe6b16a4a0e6290611019643081]),
(0x338258101a0f148030c50f8,[0x41521cd38c06,0x1073002260d4b,0x63a98b09102,0x415010770ccd,0x224286d3b806,0x2200d484b4ee,0x7418625a42c],[0x62a0e010c8a62c2e6a45c40129,0xe6b16a480e8308232146fc0229,0x3215684a847331c10348440328,0xe6b16a4a0e6290231019380628,0xe1ad896a0e2299410113040650,0x849c4530dae629610105640894,0xe6b16a4a0e62906100994408c4,0x63a44e40d656a981010a641094,0x8398aa189cd62d210108701414,0x73250e110ab6b14100c9541484,0x6628e96a083594410385281490,0xe6b16a4a0e62906100995c1608,0xe6b16a0a507314831019601680,0xb30948190a93b1a10385642228,0xc4b5c25914531d0100d2202308,0x91acce3914d615010093302640]),
(0x443f001383610f409e03fc0,[0x24188e04adac,0x441840c3ad2d,0xe96808330825],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_13 : OK 14 L15.flatten (d14_1_13.map (fun x => x.1)) := bat_ok (by decide) d14_1_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_14 : List (ℕ × List ℕ × List ℕ) := [
(0x307243111a47c0105fe00c0,[0xc20a9246806e,0xa219650b462,0x41518ee225a3,0x41329247006d,0x146080647144d,0x22018ee23523],[0xb1b54e6250731481008b78090c,0xe6b16a4a0e628c410119681230,0xd731472250b184023156dc1601,0xe6b16a4a0e628c4101197821a0,0x45a588714ca38c41034dac2a10]),
(0x307243111a47c0105efc000,[0x41218aa4b460,0x22229262b860,0x460a9236808e,0x223280d195c4,0x64280225994c],[0x941cc41b145135c102c1700264,0xe6b16a218e5404031253401620]),
(0x626098203cc11887c039df8,[0x854b16d32007,0x1a042d851a482,0x856250d3ac06],[0xe6b16a4a0e62902018996c0029,0xe6b16a1892821cc1015814002b,0xe6b16a39128188203158680039,0xc11c6432ca942820734f6000a9,0xe6b16a18928390203158640129,0x41196c38ca942820734f600429,0x9231ae52167188203145ec04a1,0xa68c4e62d28390203158640829,0xe6b16a39109188202998680921,0xa4388b31527080626352e40a21,0xa4b50e62cc520c4101d7680a60,0xe6b16a4a0c520c4101d9700a80,0xd32ce94382029062530a080a81,0xe29d0c5352620c4102d2280aa0,0x9231ae52165188c101c5ec1023,0x8598a71898922820734aac1029,0x8598a75118908062734ac41121,0xc41d442a420334625b83fc1489,0xc5b5ca41cc520c410258581498,0x83a5cd51862290205b0f6c1501,0x75a8883158908062734ac41821,0xd3a8c84b862290205b0f6c1881,0x9628e859862290207353e01901,0xb418aa71127080626352e42121,0xe4b16a6a0c520c4101d7682160,0xa6a50e62cc520c4101d9702500,0x9321cd59c2029062530a082501,0xc2a9ae3a12620c4102d2282520]),
(0x3702b0007c1903306183fc0,[0x12240d61034e4,0x4149168680e3,0x441a5cd40027,0x2219da942c80,0x10909c0b1b044],[]),
(0xe3d7c1f841e0000007bfc0,[0x8208d286814c,0x4408d2a6010d],[0xe5250731483608206aca540391]),
(0x302e41d18261c0082f59220,[0xa03292268c2e,0x201298b29066,0x548cc23a82e,0x410292559864],[0x74b5c25946c4194101026c01a8,0x512d8950d0e218e10345180644,0x239968715a91b0810291e808a8,0xe6b16a4a0e6290610099740944,0x26b164494ee199010291e80988,0x7199ca6152b4344101026c09a0,0xe6b161525073148310193c09c0,0xe6b16a4a0e1314831019800c44,0xb63868698a23a5410113041058,0xe415643a5aa3302310193c10a8,0xe39163321a92b1410099741228,0x34ad82514ee219010340f41444,0xe6b16a4a0e6290610099a814c0,0x54198770c4a22d210345181604,0xe395640a1a9331431019801608,0x3399887152a22c410340f41640,0xb2a46a1198d3b9010113041850,0xe6b02b52507314831018182130,0xe6b16a4a0e6290610099ac21a0,0xc291a3419693b94100888c220c,0xe6b16a4a0e6290610099b42214,0xc5b9aa498a83906100888c2a04,0xe6b16a4a0e6290610099b83050]),
(0x302e41d18261c4086759220,[0x603a56c2850e],[0x92a9a641c6c12c810382b801a8,0x8398a31312a2040d72c0f80251,0xe634481a967498810156cc0454,0x3399887152a22c220346400641,0x3399887152a22c410342b80644,0x33996871449231a10287d008a8,0xe6b16a4a0e62906100997c0988,0xd531053ac43724c101021009a0,0xe6b16a4a0e6094831019680c88,0xe39163321a92b04102997410a8,0xe6b16a4a0e6290610099881450,0xe6b16a4a0e62906100998c1488,0xe6b16a4a0e62906100999014c0,0xe6b16a0a507314831019941608,0xd731472250b30c410157541610,0x3399887152a22c410340fc1640,0xc589aa498a8390610388f41830,0xd138a8328874b06102d2581850,0xe6b02b525073148310181c2130,0xe6b16a4a0e62906100999821a0,0xe6b16a4a0e62906100999c2214,0xc5b9aa498a8390610088f42a00,0x23b8861954c5a5a10201b42a04,0x538d6870949231a10181b42a40,0xe6b16a4a0e6290610099a03050,0xc291a3419693b84102887c30a0,0xe6b16a4a0e6290620819a430c0]),
(0x302e41d18249c0086778300,[0x410198351125,0x410298428d66,0x1403148272c2d,0x6514626a42e,0x601112c3202a,0x8010d6c52026],[0x8398a31316a2040e6a41340069,0x8398a3131645002e6a452c0151,0x74184a2b1632002e6a41340245,0x7418442b1635040e6a452c0451,0xe6b16a4a0e609483101984088c,0xd230232acc2720e04a91ec0941,0x53206e3ad82491410348700950,0x46b0a20acc371d004a91ec0c41,0x62a0e21ad8e4a8810348700c50,0xb63868698a7125410113301068,0x252cc41b0e572121034564108c,0xe6b16a4a0e62904100d9881228,0x43950e1ad864b5410099801608,0xd731472250b30c410157441610,0xb63928698aa38c810093081828,0xa12c65330e472501034564208c,0x72146642d8e4a9a10099802124,0xe6b08b52507308610157442130,0xd731265a0ea2888100d9882224,0xc5b9a7198a8129210113302244,0xc5b9aa498a8390610093082a04]),
(0x43e201f801f0c7c70001df8,[0xa623588500e9,0x86695074b00a,0xc5011074b58a,0xa62358752120],[0xe6b16a484082906239986c0119,0x84b9a520407328625b103808c9,0x642d8748405228627351a40909,0xe6b168398a2080835259c010c1,0xe6b169504052206231d86c1109,0xa3a12c3156208083734ae81141,0xe629673350520c4102591c1440,0xe6212629da20808352cb1c1441,0xe6a98941cc520c4102ca4c14c0,0xa71d6941062080c56354d41501,0xe62169534c520c4101d9181540,0xe6a58b51cc520c410219201700,0xe6b168398a41a8410259f02808,0x9439a31040732ca4530b682809,0xe6b1683906a314410259c42818,0xc535c9390662a04102d5542908]),
(0x1c3dfc3f800000001e7bfc0,[0x640896a6012d],[0xe5244101483620e66aca5c0711]),
(0x626098203dc118870039df8,[],[0x8110e562c6a32420734a9c00a9,0xb219cd530a91882041cf2402a1,0xb325cd530622902041cf180a81,0xb531cd49c8331441020bc41087,0x83a5cd29062328205b10f01089,0xe6a5072906233161029090108b,0x862cc951c62290207356ac1099,0xe6b16a398a4080624a192c1881,0x76b0ce4a0a4189610290f81883,0x9619cd2146252c203a13f81889,0x462dcd4a8c541c4100c3dc1898,0xe6b16a491073144100d9b02500]),
(0x302e41d18269c0086f58220,[0x221998051125,0x146280227106d,0xa3480c13a84e,0xa33254101c4e,0xa050dae11cc1,0x140119641b425,0xc50292168c4e,0x601158931c2a,0x12028c413b0ce,0x22180ca610a9],[0x34ad82694ee219410202ac01a8,0x6629096ac4009dc321452c0451,0x252cc41b0e5721a10245640454,0x3399887152a22c410342ac0644,0xe6b16a4a0e6290610099bc0944,0xe6b16a4a0e62904100d98c1228,0xc734a249ccb50d010114482128,0x62a0e21b16e6a4810288702188,0xc329a339569139010108ac21a0,0x65a4ea1b0a46a1c1008a2c2a04,0x65a4ea1b0a46a1c10088d42a08])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_14 : OK 14 L15.flatten (d14_1_14.map (fun x => x.1)) := bat_ok (by decide) d14_1_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_15 : List (ℕ × List ℕ × List ℕ) := [
(0x443e201383e18f00007bfc0,[0x221a56443580,0x4408da062d28],[0xe62d496a0c520c4101d9240b00]),
(0x660098203dc118073039df8,[0xa4480c76b98b,0xc7600854392a],[0xe6b16a2092838c203158740129,0x921907530ab188207353e801a1,0xe6b16a2090919c202998740829,0x8329ae49ca4188205b10880a81,0xc4a14e3acc520c410353340f00,0x83a5cd51862290205b10f81181,0x83a5cd51862290205b10881501,0x9628e8310622ac207353e81809,0x8329ae49ca4188205b10f81881,0x8731ab524c520c4101d01c1980,0xb111453206e49c206352dc2029,0x9219ae41cab08062530b942221,0xe2358b525073144100d9c42260,0x93a1cd310202ac62530b942409,0xe4a96c690c541c4100d9c42418]),
(0x302e41d18269c0086f78200,[0x661292503824,0x4330409530a4,0xc5500617244d,0x2250d642b006,0x22510a66006b,0xca0148268c2e,0x22199802a48a,0x4130c09230aa,0x222006a594cc],[0x34ad82514ee219a10200f400ac,0x8398a31312a2040d72c1800251,0xe6b16a4a0e62904100d9a810a8,0xe6b16a4a0e62904100d9901228]),
(0x1702b008641803036183fc0,[0x41400645b4ec,0x83080e86a84e,0xe8100646282b,0x41180e86ac8e,0x64400224b4ea,0xe8200224b06a],[0x8398a20b9ac591430241e00055,0x362dca6948730409408c2005c0,0xc1b96d5148730409408c200ac0,0xb70d8a6840731489408c20110c,0xb729a36040732505208c201403,0xe5b06d5040731489408c20220c,0xe5b54c1840732505208c202803]),
(0x61e0e0203e8038078e01df8,[0x862b1603a1a9,0xa6610086ad27],[0x62290959ca3130207345500149,0xb2a1ae4b14208083398c400a41,0xc428ee4b56520c41018aa80b40,0xe6b16a398a2080834a19301841,0xe6b16a4a0e520c410199c82480]),
(0x307203d300c7836cb8040c0,[0x4130064730e8,0x64380412b0ca,0x609d0e1b444,0x7218aa0b462],[0x541987189445840e6a45180151,0x8398a362544135c102c0b802a4,0x74186562c8a139a102451804a4,0x441da93296560c410389540684,0xd731474a162184042996dc0911,0x77312d50c4b410a10196dc0c84,0xe395644352660c410299801150,0xe6b16a4a0e628c410119941250,0x43950e5b0c96840312998014a0,0x4314ec6b909584031288901620,0x441da93296560c410382201680,0xc591aa3992828c410392d41860,0x3399882888a4840d72c0b82051,0x941cc46b0ab504031389542111,0xc5b9aa3992828c410112d42a00,0x4629a7425c530c4102ca302a10,0x762904698ae4840312ca302a80,0xa6b12e594c74040311199430a0,0x941cc46b0ab504031382203110,0xc315a43ad2870c410288903140]),
(0x463f001383e18f00007bfc0,[0x6209128581ac,0x644882c6ad00,0x64608290350b],[]),
(0x64e0b0203e0038c00e39df8,[],[0x921ca642963130207345600449,0xe6b0eb5250520c410199cc0b00,0x83a5cd30c45228205b107c1409,0xe2b14b6a50208083398bc82441,0xe5356c3a50520c41018a8024c0,0xa6ad8e49cc520c410217d83800]),
(0x453f001383610f009e03fc0,[0x432256101d8d,0x64104e062da9],[0xe6a5073106558820628bb01151,0xe6b12b51cc520c41020d2c1170]),
(0x71c71c1f87e3f3871c0000,[],[0x941483399cb53041035860004f,0x20b9ac5a928398a41819d001c7,0xa4a0ee104062b48362d9d40209,0xa4a0ee104062b5841ad9d8020b,0xa4a0eb1040d314836399d80219,0xa4a0eb1040d315841b99d4021b,0xa498ad20d883b84102d9d40248,0x941cce291a3130205a99dc0249,0x52040b4a1831354733953c024b,0xa4a0ee315ac20c4102d9e00258,0x941cce291ac188205a99e40259,0xa498ad610683b84102d9d802c8,0x520c4d51cc102d2863953c02c9,0xa4a0ee698ac20c4102d9e802d8,0x942d4c1040520ce673586003c1,0xa4b083104083b8c56ad9e00609,0xa4b083104083b9a62ad9e8060b,0xa4b9071040d3148362d9ec0619,0xa4b4c520d883ac410399d80648,0x94306208167338a46a99e40649,0xa4b4c520d8e41c4102d9ec0658,0xa4b4c5610683ac410399d406c8,0xd5948341cc208149730a941039,0xb708204a18520ce65358801041,0xe694834a182081673299f41043,0xe694834a18732c410299f81048,0xb70820315241a90763587c1049,0xe68820315241a9683b104c104b,0xd714834a14b398410319f81058,0xb708203152a20d076358781059,0xe5148362502080e65b59f410c1,0xb688206250520d4733988010c3,0xe694836250732c410299fc10c8,0xb48820610683b4c55399c410c9,0xe694836250b39841029a0010d8,0xe69ccb1040520d286299f81201,0xe69ccb1040520d894299fc1203,0xe6a0ec104062ac83525a041209,0xb720e9104041a9a62b1910120b,0xb720e91040a20cc56359c01219,0xb7106a41d82080c54b587c1241,0xb4a0ed31542081841b99c41243,0xe698ab20d483b041025a041248,0xe69ccc29163128204a1a101249,0xe6a0ec3156a20c41025a141258,0xe6906a5a0e2080c54b104c12c1,0xb7106a698a83a44103191012c8,0xd72ce61040520d285319f81601,0xe6ace61040520d89429a001603,0xe6a883104083b0c55a5a141609,0xb7288341d82080c54b58781641,0xb72883315883a4410359c01648,0xd58820525c520d07330a941e40,0xe6b16a1882941cc5201a183038,0xb5250e2906733441031a203208,0xb5250e2906d39841031a243218,0xb534e610409438a41b1a243608,0xe6a5073148c5a862081a183e00]),
(0x28e37000387fc73871c0000,[0x43081c722506,0x2200d2e29d0d],[0xe6b16a315241a04101c4f8004f,0xe6a98b41cc520c41025a1c3007]),
(0x107c9e1c3f000078f039c00,[0x615088542c09,0x61008a44a96d,0x411a9a92a004],[0xe6b16a4a0e618820291a0802a1,0xe6b16a4a0e62904100da0c02a8,0xe6b08b525073144100da282380]),
(0x303e43118261c00379780c0,[0x2222cca63460,0xa184a65b482,0x61a9250b882,0x41591a061943,0x411816c3208a,0x415b14369888,0x640196a48445],[0x7418442b163539a10245280454,0xa6b0ce42c642a44101c4780644,0xb1b54e6250731481008b6c090c,0xc39143321622b9a10248280c44,0xd731472250b30c410156ec1610,0x441d897194b28c410342c81640,0xb308643958a4040e6a48d42a01]),
(0x291f2608028f98204fc01f8,[0x620b58648147,0x620a92d300ec,0x436a92603027,0x4309cca031a9,0x623840a69989],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_15 : OK 14 L15.flatten (d14_1_15.map (fun x => x.1)) := bat_ok (by decide) d14_1_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_16 : List (ℕ × List ℕ × List ℕ) := [
(0x303e40d18261c00c2f59200,[0x41190aa5980c,0x2220cca5940c,0xa185a429962,0x18a189a409965],[0xb0b54e6250731483100b700903,0xe6b16a49d01310a31019780c44,0xe6b16a4a0e6094831019780c88,0xe6b16a49d053088100d9ac1054,0xe6b16a4a0e62904100d9ac10a8,0xe6b16a49d053088100d9981214,0xe6b16a4a0e62904100d9981228,0xc329a33aca2491c10208ac1444,0xc329a339569138810208ac1488,0xe6b02b52507314831018442130,0x7189ca6152b434810180e02a04,0x7189ca624a8591a10180e02a08]),
(0x107d981c3b001878f039c00,[0x430b54928104,0x61688a44ac08,0x2200ca453569,0x430b56548088],[0xe6b16a2912818820399a2c0621,0xe6b164525073144100da501818,0xa3b968618832b4410253781888,0xe6b0cb5250720c41015a283180]),
(0x281e4e06038ff8000001df8,[0x12801ca40b8c3],[0xe6b16a49cc520c41021a302300]),
(0x281e3e08038ff8000001df8,[0x128381c6110a1,0xc4415804acee],[]),
(0x291f2601028f98208f061f8,[0x435358702426,0x43504073258d,0x62684e93300a,0x6112927031a6,0x61688ea4b006],[]),
(0x28cc43c863e1c0001e7b300,[0xc5600e8125a1,0x41500642a566,0xc06142242547,0xc561c08525a1,0xc5600e8525a2,0x4150c042a56c,0x41500a65a584,0xc3344a3aca8,0xa0acac23443,0x1508a61a584],[0xe6b16a4a0e1018a4189a340145,0xe5a9ac498a41a0e1009a340154,0xe6b16a4a0e629061009a380254,0xe5a9ac49061020e6289a380845,0xe6b16a4a0e3118a1011a3c0a44,0xe6b16a4a0e310406291a400c41,0xb2b8e4429a3130c10252c80c44,0xe5a9ac484062a0e3111a401214,0xb390ae430c1029a31252c81244,0xe51d0b3148103123135a2c1604,0xe42d473312311481035a2c1c40,0xe6b16a0a50731483101a481e00,0xe6b16a4a0e3118a1011a542144]),
(0x211e2e08030f78008001df8,[],[0xe6b16a3a50520c41019a300e00,0xe5216d49d8520c41019a301440,0xb6a5ca430e520c41019a302280,0xb51dcd6212520c41019a303100]),
(0x283f1c04021f7080e07bfc0,[0x620914d4810c,0x4450c2d62500,0x62691414b100,0x646a92143040],[0xe6b16a4a0a438c41019a581210]),
(0x219d81f003c0181f3ec6000,[0x23608a438166,0x2200cc75b145,0x4160cc722805],[0xb6b9895146231c202212c80889,0xb7358a3148341c410255ec1818,0xa7358920d6531c410213781828]),
(0x131c7e183e70c0000001df8,[0xa4498e85300e],[0xb539ac41cc520c41025a302500]),
(0x303e41d18261c0086778300,[0x62204066254b,0x4150ca65a404,0x8302cca60448,0x22180ca6148b,0x640818b3204a,0xa119642b461,0x221996a01489,0x14c119642b461,0x225006b2b086,0x4120c0c3256a],[0x53204e3ad8d191410248d800ac,0x6624e268d482b88102d3d801a4,0xd73122594ca20ce80052880941,0x732d421b1cd2a1210114a00984,0xe6b16a4a0e62904100d9b810a8,0xe6b16a4a0e62904100d9a01228,0xa6b12e1aca63a0810099941608,0x71392d615683106102922c1828,0x558c8a499823b5c1020844208c,0xe6b0ab52507308610117442124,0xe6b02b52507314831018a42130,0x7291c240d2b635410180942a04,0x628c4e42d844b54101c2842a08]),
(0x131e3e183e70c0c00001df8,[],[0xb5250310407338a46b013c00c9,0x83ad44498a3138206b01ec0149,0x942d4100c47338a46b013c0309,0xe6b1620a928398a4181a1c0cc0,0xe6b16941cc520c41029a441c00,0xd72d8941cc2080a41a9a442c00,0xc5b9aa48828398a4181a1c3300,0xc5b9a73250520c41029a443400,0xb635c732502080a41a9a443800,0xe6b16941cc520c41029a4c3c00]),
(0x283f1c0c031ff000007bfc0,[0x4309109601aa,0x622358a48408,0x8268d280302a],[0xe6a18b524c520c4101dabc3180]),
(0x291e3e08038fb8000001df8,[0x1203a0c50b883,0xe04302322846],[]),
(0x66008c126760034c1f9b300,[0x41700642b566],[0x8335cc3a963114810251fc10c0]),
(0x303e41d18261c0086f78200,[0x430a98428166,0x62090a65814c,0x430a925580c4,0x430996428149,0x6230409530a4,0x2250d642b006,0x41191205998a],[0xe6b16a4a0e62904100d9a41228,0xc5b9aa498a83904100cfdc2a08]),
(0x660080d2c706245471180f8,[0xc01b9ab090a2,0x3339ab09ca2],[]),
(0x66008c126760034c878331e,[0x22600a66b92b],[0xe698a451c6c589200a0c2c0115,0xe6b16a4a0e520c41019a600340,0x8218e57258312961034bf80344,0xe698a451d2c58c41020bd00350,0xe6b16a398a311121021a5c0384,0x312dae330855250101d7e00494,0xe698a451c6b60901024c2c0815,0xe698a451c6b60901024c280894,0x3119ae430872ad410256cc0c14,0xe699075148b60c4102523c0c90,0x6525683b581014831397c8108c,0x8335cc51ca1011621a509c1105,0x5399646a54313101038da81144,0xe6b16a4a0e3118a1011a6c1184,0xe6b16a4a0e3118a1011a701884,0x56a5685398311cc10117d41980,0xd730e85a8a3110c10253981c04,0xc5a1ca698e5204031258541c80,0xa094c41b8e24b16d020d182015,0xb118e52390353581024d202214,0xe0b58b5250731483101a802230,0x522dae430c7484031295e82250,0x728d02225866ad41038c482414,0xe6b16a4a0e629061009a842814,0x6234e82a58312d410392442c04])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_16 : OK 14 L15.flatten (d14_1_16.map (fun x => x.1)) := bat_ok (by decide) d14_1_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_17 : List (ℕ × List ℕ × List ℕ) := [
(0x618080d8c4c68487c0c50f8,[0x81b9ab090a2],[0x84aca308144688cc3b8d900055,0xe698a4104ea1a40c5a0c3400a9,0xe698a4104ea1a40c5a0c8c0229,0xe698a4081474886c5a0bd80251,0xe6b16a4a0e629023101a5c0328,0x7194c45892e531a1020c240350,0xe6b16a4a0e629062081a740429,0xe698a4101471a02b624c300829,0xe6b16a4a0e629062081a780889,0x299a44a16a1882c3b8cb40c21,0x7298684b5ca131610117e40e10,0xe6b16a4a0e629061009a7c1054,0x8335cc20cea2ac410250b010a8,0x252568310ad61c610394e81128,0x8335cc58947290610250bc1144,0x431563389a853121038db81150,0xe6b16a4a0e629061009a881160,0xe6b16a4a0e629061009a8c1540,0xe6b16a4a0e629061009a901828,0xe6b16a4a0e629061009a981844,0x3621472912e599a10097dc1860,0x4621472892e599a100d78018a0,0xe6b16a4a0e629061009aa01c20,0x6225681a84161c056b971c2089,0xc1b56e4a8c541c810095e82203,0xa094c46006e3ada24a0d0c2209,0xe6b16a4a0e629062081aa42211,0x51b4c75088962d010392402d00]),
(0x660083121f183013c0e0c1e,[],[0xe698a43a8400b1634a0c380095,0xe6b16a4a0e609483101a640340,0xe6b16a4a0e628c41011a680e00,0xe6a4e56216620c41029a681230,0x6621474b96d204031157941890,0xa014c4138ed08d2c5a0c382015,0xe6a9075992c20c410157942430]),
(0x1fcfc1f87e00f0f1e00000,[0x64088c7580ac,0x8208d8d38165],[0xe41d8a4b441018a41ada280483]),
(0x660087129f182053476401e,[0x1c50296219c24,0x2272d47034a6,0x1c50296720443],[0x41a0203394d49ca262c9cc0125,0xe6b16a4a0e131483101a9402d0,0xe6b16a4a0e628404189a9c0301,0x66214772564284031357940303,0x9418a461c4102963734bb40305,0x8329693b5cc1040520d0980321,0x462147724a21840b3357800341,0x95356e29987204031215d803c0,0xe68d22228c53b1610212b80494,0xc594e4339096840312965404d0,0x96396d39944404031158dc08d0,0xe6b16a4a0e628c41011aa80c10,0xe6a922314833b1610212380c14,0x4199824394d49ca102c9f00c24,0x4614c9429cd58c4101cf440c50,0x41a1623394d494e10309e00c84,0x72b9243298b4040313582c0c90,0x961c6271945404045b53541141,0x831c83535cc104055a50981301,0xe6b16a4a0e628c41011ac81320,0x4525cd614c858c4101d7fc14c0,0xe6b1615250731483101ac01c20,0xd730e85a8c520c410253681c40,0xe6b16a4a0e628c41011b201c80,0x43ad4c104a01a1a64b90cc2025,0xc418a43b94d48c4102cb2c202c,0x9298627310b38404534f382121,0xe6b16a4a0e628404189b2c2301,0x55356e39989204031216282340,0x968d82218e54394102d7d02414,0x728d022394d4998102d1c02424,0x44a98b718a86840311d7f02940,0xe6b16a4a0e628c41011b382c10,0x72b1043394d4840312cf582c20,0xa6390d314e4584031258f42c40]),
(0x6060981834a280e030315a9,[0x404ad4e69864,0x4072d4941066],[0xe698a41058b3a869020c9c022a,0xa0a5cb10ce56180d4105200234,0x21a5cb505863940d410520024c,0xe6b02b5250731483101aac0251,0xe6b16a4a041398a400da74030a,0x311807438a162c8a4b41800311,0x24b50e604a43996a1814480318,0x5320623a92e5b584081740042a,0xd430ee0acc51a5422012ac08e0,0x9419a41956a61c41038e3c0c28,0xd4b0ea2a08b189c00999400ca0,0xe6b16a4a0e629062081ab81085,0x7310432a1416b9895808741105,0x439420434c3625425b89c01111,0x5a8296348341cc51381541118,0x15b0ee6a069315422012ac1818,0x36192a415ae104e05904e01881,0x5430ea6a46222dc00999401c08,0xe5b0a15186941da22012981c80,0x541043399ae505895808742085,0x86942021d8930d425b89c020c1,0xc6a82902d0720cc513815420e0,0x94316a734e6104a400da742222,0x8718071898b2848a4b41802241,0xc0b50e124e62916a1814482260,0xc6a82972d0720cc51002602901,0xc6a82972d0720cc51002542d00]),
(0x6c000cc47e668c4ce01b300,[0x64720eb13401],[0xe6b16a4a02731483101ab00183,0x42a0cb7358311d410251a00207,0x83296d39061015c91310b80245,0x941c4c3148a58dc1034c280254,0xe6a9273148c58c410215f00c50,0xe69d0a3148b60c410252300d10,0xe6b16a4a0e520c41019ab41180,0x8335c752ca100c4c2252041181,0x831c8d52d21015c21b10681205,0xe6b16941cc31040a215aa81241,0x45a54e31ca312181034ef81244,0xd728cb61d0520c410258e01580,0xd7312b520c52040311d8fc1980,0xe6b16a4a0e520c41019ac01a40,0xe6b16a4a0e629062081ac41c40,0xd7310b51cc520c410253601c80,0xe6b16a4a0e520c41019acc1d00,0xe6b16a4a0e629061009ad42054,0xe6b16a4a0e520c41019ad82070,0xe6b16a4a0e628c41011adc2450,0xe6b16a4a0e520c41019ae02c40,0xd7310a49cc52040312d76c2c80]),
(0x6600861236222046c2c19a9,[],[0xe698a451c6162c49020c44012a,0x5231cd5012b304433a0c440168,0x312dae330812a9283817e00286,0xe698a43a86162c49020cb8028a,0xe698a43a8615b122020cc80294,0x1014664b44e22cec521a740305,0xa3902c488a3434cb7017e00311,0xc00c2a4b56e114e6220cc80341,0x7194c4725881054b034bf00342,0xe698a451d2362c41020be40348,0xe6b16a398a310524021a740384,0xd714623296c4a0e4081a84048a,0x338560110c54b94c6a0be40494,0x10310950c47599c5234bf00815,0x84ac20510a661dc21b4bf00894,0x84a9a05844761865238c800c28,0xd72d20610a63a8620a0d040c88,0xd7146231d0a585246017e01045,0x5231cd3812b30443520cb81061,0xb509cd3808160d25321a741105,0x5231cd5002b30c493a0be41122,0x6208e3701612a14c4b4bf01142,0x150980490c51b8eb6a0cc81182,0x3310204a98b2b8e26a1a741184,0x620941181692b587720d041460,0x522dcd3804c30523520cc81805,0x1621474b96d20cc51017e01980,0xc51101388a35b4c9701a841c20,0x152560110c51b8ec6a0cb81c80,0x901dae6044a59865220d042031,0xd03109590a651c620b8c802038,0x3125ae304882b0eb501a842061,0xa094c41b8ed1258b020d04220a,0xb00c2a1358e494e6220cb82211,0x80ad8a3b92d20cc5101a842218,0x6208e11a5882b56a038c80240a,0xb00c271358e49546220c442414,0xe6b16a4a0e629062081ad02428,0x7094c41814d1216c4b8c802460,0xb024671358e09546220be42805,0x13a560110c51b94c6a0c442c04]),
(0x10fd31f9c000c7c771c0000,[0x2258ca638088,0xa65904350029],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_17 : OK 14 L15.flatten (d14_1_17.map (fun x => x.1)) := bat_ok (by decide) d14_1_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_18 : List (ℕ × List ℕ × List ℕ) := [
(0x66048612373020464dc05a9,[],[0xe698a451c4162c69020c84012a,0x941c41618a45a9c3034c380134,0x1010e32b9ac5a1423250740215,0xd714203296c4904838d0cc0245,0xe698a43a84162c69020cfc028a,0x51212722d811b946681ad402c1,0xa094c41b980124eb434d1802c2,0xe69cc54292162c83008ee402c8,0x1010e35b9ac2a1423250640305,0xa014c4708e11a58b434c380306,0xe698a451c4162c69020bc0030a,0xe6b16a4a0e629062081ae40415,0xc5b94d3a0692984101097808c8,0xa29d88104603348b7256780c11,0x9431c0398a45a8620b4d180c30,0x20b9ac2ad492206701818c102a,0x83b16a499cd2002228c770104a,0xe6b16a4a0e629062081ae8108a,0x8335cc3a960188a40a51b810c1,0xd70c20230e85a8462a567810c2,0xe6b16a4a0e629062081aec10c8,0x83296969ca0189c40b11641105,0x8335cc51c83104ab0250741122,0x8335cc51c83105650250641124,0x409d061ad8a13925681ae41182,0x8335cc3a969188a40811901225,0x20b9ac2ad49220e33011901321,0x43ad4c104a0434c970d0cc1920,0x20ad402b9ac220e33251b81c01,0xe6b1615250731483101ad41c20,0xe6b16a4a0e629062081af0202a,0xb008e1194c44b94c6a0bc02034,0xe6b16a4a0e629062081af42038,0x409d061ad8a13925681af4220a,0x8029691b5cc388a409818c2211,0xb008e1194c44b94c6a0c842214,0x409d061ad8a13925681af02218,0x2015cd4b16a22067305ae82411,0xb00941194c44b8ec6a0cfc2430,0x2b8cd0ad8a1212438c7702811,0xd70c855b1095184101d26c2848,0x409d061ad8a13925681aec2c01,0xb02541218e51b90c688ee42c20,0x600d09129cd0b0e55909782c40]),
(0x311e6611070018474fc01f8,[0x6111ccd62d40,0x620ad4d600c7,0x620b5873016a,0x221ad4d618e0,0x2268d673300a],[]),
(0x664083121f182043476431e,[0x22580e5729a6,0x223816d518ae,0x223ad45719a0],[0x901c41618a442963734bac0125,0x4029691b5cc088e54181680215,0x921cc5431c21a961034f0c02c4,0xe325075316169483101ad802d0,0x9418a461c4102963734bac0305,0x811c83535cc304055a505c0311,0xc5b94d398a440c41024b2c0390,0x7015cd4b16a32083105aec0415,0xe12928398a46b16100cdfc04c4,0xe6a927314831316102160c0c14,0x91b1c241cc522961034f0c0c24,0xe698a43a9281316100cdfc0c44,0x40b5cc1a969008e54181681025,0x73316a495cd02083105aec1045,0xe11483329276b16102160c10c4,0x8335cc3a9642840312518c10d0,0x82296969ca2184067311381111,0x8335cc51c83104055a505c1121,0xc418a43b94d58c41024b2c1920,0x82a9643b5cc3040312518c1c10,0xe6b1615250731483101ad81c20,0xe6b16a4a0e601483105af42025,0xe6b16a4a0e609483101b24202c,0xe020e64b16a69483105af42205,0xe0a0e64b16a69483101b24220c,0x9418a43b1cd1296100d8c82244,0x9131cd398a44296100d8c82424,0xa490e32b9ac12cc10210b82444]),
(0x660086122f222046c0c19a9,[],[0xe6b16a4a0e629061101af80131,0xe6b16a4a0e629062081afc0285,0x3119ae430813956a4816cc0286,0xe698a43a86162c49020cb0028a,0xe6b16a4a0e629062081b000341,0x7119237350c0948052c2540704,0xe6980451c615b048494c440708,0x9504e05b50c314831382540740,0xe698a451c615b048024c54088a,0xd7104662ca051d211a0bf00894,0x7080c41b94d1216c494c440a42,0xd624c341dc22002552c2540a50,0xe59c294018a20cc51342540b40,0xe6b16a4a0e629062081b040c0a,0xe5b0c341da2024255102040c14,0xd73100590a651c620a51180c28,0x832d8a3b92d184a4101af81045,0xe6b16a4a0e629062081b081061,0xe6b16a4a0e629062081b0c1085,0x4321892b560189470b90fc1086,0x832d8a3b92d188a4081b081121,0xe6b16a4a0e629062081b101181,0xe6b16a4a0e629062081b141460,0xe6b16a4a0e629062081b181882,0x832d8a3b92d188a4081b141920,0x15b10e299471a4826808d81980,0x4321802b56e189470a51181c02,0xe5b0c13a1a51a4825011681c20,0x832d8a3b92d188a4081b0c2031,0xd03109590a651c620b90fc2038,0x832d8a3b92d188a4081b102061,0xa094c41b8ed1258b020cb0220a,0x832d8a3b92d188a4081afc2211,0xc0b4ce20d025a8e54816cc2218,0x7094c41b94d1216c024c54240a,0xb008862b58e485471a0bf02414,0x832d8a3b92d188a4081b182428,0x63a18e504ab208696808d82460]),
(0x301e81c3c4c0187ffe00000,[0xa7310437002d,0x4309547200cb,0x23208e6028ab,0x61388a452cc0],[]),
(0x661086121f28204347c10f8,[],[0x2015cd4b16a41023399ae80035,0x941c41618a45a803734c340131,0x400d063b5cc508255a516c0215,0xe6b16a4a0e131483101b1c02c4,0xe69cc54292362c41010ee802c8,0x400d06535cc388255a51580305,0xe698a43a92862c4100ce7c04c8,0xc5b94d3a069298410109b008c8,0xe6a9273148362c410216000c28,0xe698a43a92862c4100cdd40c48,0x9419a7614835a8410392380c88,0xe6b16a4a0e629061009b2810c4,0x20946072d49220c76b11601105,0x83296969c83104057310741121,0xd70cc2230e85a8a102568014c0,0x728d022394d331610251c01920,0xe6b1615250731483101adc1c20,0xd730e85a8c520c410253581c40,0xe6b16a4a0e629061009b301c80,0xb00941194c472507634cfc2031,0x9131cd398a452c610218c82038,0xe6b16a4a0e629062081b342211,0xe0b58b5250731483101b3c2218,0x61218b229cd1952101cf382248,0xe6b16a4a0e629023101b402428,0xa490e32b9ac598410210982448,0x26396d198e5225010285782814,0x611589229cd1a16101cf282844]),
(0x10ff01d9c180c7c771c0000,[0xa45986250029,0x1652186250029,0xa432daa18121,0x615888501ccc],[]),
(0x464083129f382043476401e,[0x2201ccb2b5ca],[0x409d061ad8a009c92b5aec0035,0x941c41618a402963734c2c0125,0x302081339ac1156752513c0215,0xe6b16a4a0e131483101b4802d0,0x5120c35b9ac204075251240311,0x45392d3310b38403114f40041c,0x72b1093394d58403110f200700,0x72b1093394d58404188f280701,0x92b9473310b68403110f400780,0x45b98d2a547304031217a410d0,0x25a548710a3384066355f81111,0x25a544718e518408634ee81121,0xe6b16a4a0e620c41015b381130,0x17358b5250731483101b641190,0xd728c55b0e820c410258dc14c0,0xe6b16a4a0e628c41011b7018c0,0x72b1043394d58403124f581920,0xe6b1615250731483101ae01c20,0xd730e85a8c520c4102535c1c40,0xe6b16a4a0e628c41011b7c1c80,0xb02541218e510dc8634ee42025,0xb02547110a3405c66355f42205,0xe0b58b5250731483101b80220c,0xe6b16a4a0e609483101b842c20,0xe6b0e45a8c540c410256482c40]),
(0x603098189cb880e0381cc1e,[0xa9500411b5c4,0x414b9a05a0aa,0x417250b53405],[0xd71046005471ad85424bd80225,0xd4b0ea2a08b30c4e0059400425,0xe699041956c128e1024da40524,0x7299884b4831394102d80c0704,0x53a1866a5ca584031117e40a03,0x3299a44a18712d41038e340c24,0x23a4c8628a41ada1039a8c1504,0xe6b16a4a0e629061009ba01c04,0xd7310331d6a494810094dc1c80,0x622568129a51840c3b8e7420c1,0x94316a734c520c4101db9420d0,0xe6b16a4a0e628c41011ba820e0,0x94316a734e61040520daa02221,0xe6b16a4a0e628c41011bac2250,0xc1b56e4a907304052095e02260,0xc4b56e2a8c7204031216442320,0xc524e82996d20403139bb024a0,0xc51d244196d28403139b4c2520,0x969988395ca2040312d7f82620,0x5391866a5ca584031217e42910])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_18 : OK 14 L15.flatten (d14_1_18.map (fun x => x.1)) := bat_ok (by decide) d14_1_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_19 : List (ℕ × List ℕ × List ℕ) := [
(0x660087121f182013c0e4c1e,[0x1002a9840a462,0xe514e222c23],[0x84aca3511a6130e1038dd00164,0xe6b16a4a0e628c41011b440340,0x7194c44b94d1040c5a0c140341,0xe698a451d2313161020c140344,0xe6b16a4a0e628c41011b4c0360,0xe6b16a398a3104044a1a7c0381,0xe6b16a4a0e628c41011b5003c0,0xe69ca261963504044a1a7c0891,0xe6a4e56216650c41011b440c10,0x71a5422b8cd2040c5a0c140c11,0xe6a92231ca323161020c140c14,0x84a9a2590a61b0e1038dd00c24,0xe6a4e56216650c41011b4c0c30,0xe6a4e56216650c41011b500c90,0x45256833587284031395dc1083,0x4315636a1491040c3b8dd01141,0xe6b16a4a0e609483101b541160,0xe6b16a4a0e628404189b581181,0xe6b16a4a0e628c41011b5c11c0,0xe6a4e56216620c41029a681230,0x832d8a3b92d28403111b4c1340,0x9619453b96d204031216681380,0xe6a4e56216650404189b581881,0x961d643394d284031216681890,0x4335422a1691840c3b8dd01c01,0x831d255b98d50403111b4c1c10,0xe6a4e16216651483101b541c20,0xe6a4e56216650c41011b5c1c80,0xd3ad28610ca28c410395dc202c,0x832d8a3b92d29061009b582064,0x832d8a3b92d28403111b5c2160,0x61ad8a2b8ed11121021a7c2244,0xe6a8c55a4ec20c410216682260,0x832d8a3b92d28403111b502340,0x6194e25b98d51121021a7c2414,0x831d255b98d51061009b582424,0xe6ace4524cc28c410216682430,0x831d255b98d50403111b502c10,0x831d255b98d50403111b5c2c20]),
(0x660081d2c7062054c81e0f8,[0xe50c8512ce1],[0xe698a451c611240c5a0c800129,0x84aca0511a61882c3b8cb00161,0xe698a43a8614880c5a0ce00291,0x8335cc51ca222d2100d09c0294,0xe6b16a4a0e131483101a6c0298,0x9418a461dc31040a5b4c000341,0x7194c44b94d62c41020c1c0348,0xe6b16a398a322441021a880388,0x150980490c53ad03734cc80489,0x3310204a98b11d05735a740491,0xc5a1cd30867229210151140494,0xe6b16a4a0e629062081b600815,0x941c41618646940b538c540891,0x2620e97154332da1010dec0894,0xe6b16a4a0e629061009b680c14,0xe6b16a4a0e629061009b6c0c24,0x84adc0510a618827634d040c81,0x2594c3721493b1a1010dd40c84,0x26396d221473146102551c1098,0x25b98d494e432861020e841128,0x4315636a14961c41038dbc1148,0xe6b16a4a0e620c41015b581160,0xe6b16a4a0e629023101b741188,0x55186249c8d62d010392c01460,0xe6b16a4a0e629061009b781890,0x4335422a1693b0610390ac1c10,0xe6b1615250731483101b881c20,0x25a543710c53b1a1020e801c80,0x409d061ad2a61402735ae42029,0x25b98d494e432861020e7c2128,0xe6b16a4a0e629061009b8c2160,0xa094c41b8ed62c024a0cf42209,0xe6b16a4a0e629061009b902308,0x6208e11a5885a8056b8c382409]),
(0x60309c181c7880f01860cde,[0x1c74002232965,0x4170168534e9,0xe3a96232425],[0x941c412900a59983734c540095,0x1110666b80b628e5424cac0215,0x8335cc58921028e520d0bc0245,0xe6b16a4a04101cc520da880305,0x85356e6152100c473114e0030c,0x5a829635c41a0e62881540415,0x25b98d310610150a3a4dd40445,0xe6b16a4a0e3118a1011b940c44,0xe6b16a4a0e520c41019b9c0cc0,0x25b98d3106101527520ddc1085,0xe6b16a4a08311cc1015bb01504,0x94316a7348311cc1015ba81c04,0x9531636b907314810095181c80,0x25b98d3106101527520dd42085,0x45356e62121014c311d4e42304,0x3299047344a3ad81024df82414,0xe6b16a390a3124c1021b4c2504]),
(0x660007121f181043c0e4c1e,[],[0xe6a4e56216650c41011a680150,0xe698a43a861031624a0ccc0285,0x6129cd21d8548d0102cf2802c4,0xe6b1615250731483101b980c10,0xd724e652d0c1948100976c1260,0xa614e43250e6840312d8f41320,0x4629cd41cc548c4102cf481380,0x6029cd11103485872ac9782205,0xe6a8c55a4ec20c410216482260]),
(0x32c25c101a870c80186331e,[0xc7121250302a,0xe60940953048,0x4131c09438aa,0x148289603b4c1,0x472a920438c1,0xc51212053027],[0x62a0e010c2a2312d72c8040095,0x62a0e21a8810316e6a487000c5,0x8398a31002d7312a22c8040215,0x8398aa1888e6b1610248700254]),
(0x618087181cb8809cc01cc1e,[],[0xe6b16a4a0e628404189ba40251,0xe6b16a4a0c71040520da8c0341,0x63b50e60d6a484052095200360,0x9419a41958712d41038e300c24,0x23a4c86296d7148100da8c0c84,0x26396d311051840a3a4dec1051,0x238d85311a84840b538e301141,0xe6b16a4a0e628c41011bb01160,0xd728c53916c48c4102135012a0,0x63a50a7356c194810098701520,0x86396d4a8c52040311d8381850,0x36396d4a907304052098701860,0xd731664a90720c4101550c1890,0x5324e86296d70403111bb01c20,0x9531636b907314810095201c80,0x43a50a6196e6840311550c2320,0x3299047356c128e1024dec2424,0x5324e86296d71061009ba42484,0x42a4ca7356c40c4101d8382520,0xd4918629dca584031217e42910]),
(0x660087121f382043c0e4c1e,[0x832a5c04194c,0x1055006913081,0xa0428640b922,0x145400640b922,0x642812c5190e,0x105029830a482,0xa4146413921],[0x84aca3511a6130e1038dc00164,0xe6b16a4a0e629061009bb402c4,0xe6b16a4a0e628c41011bb80340,0x7194c4725881040a5b4bfc0341,0xe698a451d2313161020c0c0344,0x42a4ca59dcc40c410358380360,0xe6b16a4a0e628c41011bc003c0,0x62094118169415ac3b8d040485,0x62b0623a48d4040e52d8500891,0xe6b16a4a0e601483105b140c05,0x51a542238cd3840c5a12700c11,0xa19d882b56e110c10253f40c14,0xe699075148312d8102525c0c84,0xe6a0e44956c50c41019b700c90,0x55186249c8d7040c5a12c01181,0xb530c44a1c538c410357f811c0,0xa614e43250e6840312d8e41320,0x42adcd49ccc40c410298381340,0xa71ca4434cb60c410256541380,0x971ca4428cc58c410359001920,0x5724e65350b60c410116e01980,0xd3ad28610ca28c410392d0202c,0x61ad8a2b8ed11121021a982244,0xe6a8c55a4ec20c410216502260,0xe68500110c34a9653b09cc2405,0xa58dc221cc5431210358242414,0xd72062524853840662d1c82811,0xd730c252503204072aca742c01,0xd72184524c538c4102cf702c10,0x642d843952d70403129b202c20]),
(0x323247101a276080a07fc00,[0x412292543860,0x22511c542403,0x642898052121,0x641150953020,0x644298009562,0x830950a4b040],[0x62a0e008d891288d72c19000a5,0x62a0e008d891288d72c4600125,0x8398aa1896c239a10248300254,0x6628e96a0ab710610085280644,0xe6b16a4a0e628c41011bc80650,0xc5b9a84a8a41040730d95c10a1,0xe6b16a0a50731483101bd81680,0x5628c969c8b70c410219382250])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_19 : OK 14 L15.flatten (d14_1_19.map (fun x => x.1)) := bat_ok (by decide) d14_1_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_20 : List (ℕ × List ℕ × List ℕ) := [
(0x660081d2a7062058c81e0f8,[0x3339223a82b,0x1c050c850ace2,0x22025c361948,0x605392139845],[0xe6b16a4a0e629061009bbc0164,0xe698a43a8611240c5a0cec0289,0x8490665a8a06882c3b8cd80291,0xe6b16a4a0e131483101a700298,0x238cac4988a6ad01039bbc0314,0xe6b16a4a0e629061009bc40344,0xe6b16a398a349041021a900390,0xe69907514831040b62526c0485,0x62adcd3886c225010286f40494,0x941c41618642b40b538c680889,0xe6b16a4a0e618805205b180c09,0x84a9a0590a61882c3b8cec0c21,0x2620e97154359881034dec1114,0x72b8623288b625a10218241124,0x4315636a1493b041038da41150,0xe6a4e56216620c41029b581160,0xe6b16a4a0e62144100db781190,0xe6b1615250731483101bd01c20,0xa094c41b8ed62c024a0cf82209,0x6208e11a5885a8056b8c342409,0x832d8a3b92d29003105ad02809,0x51b4c7225885a8410392702c08,0xe6b16a4a0e629061009bd42c20]),
(0x303e3c08058130c01e7bfc0,[0x83135814a960,0x435902d0292c],[0xe6b16a4a0e520c41019bcc1440]),
(0x370230d0601e33336183300,[0x438c224b90a,0x107480646054b,0x64500e86892e,0x644012a0b4e2,0xe8181490ac82],[0x941cc47040d615621a89540115,0x8398a3139ac591410247d00154,0x73250e2156d604021a89540251,0x8398a3135cc4a88102c7d00254,0xe6b16a4a0e628c410119600650,0xe6b16a4040730c444953400911,0xc5b9a950c462a0e10119601114,0xe6b16a4948838c41019bd81510,0xc5b9a950c4839481019bd81610,0xe6b16a4a0e629062081bdc1700,0xc5b9a850c47304044953402211,0xb729a52040732503130c202b00]),
(0x219fe000c0ce671f3ec6000,[0x620b587280c4,0x62684e62b004,0x411b58601c85,0x61008e62b584],[0x7418206386252d252354fc008b,0xd5a8c520d074b841031620080f,0xb5302043462398a44b907c0889,0xa62c6271ca469901024d34088b,0xb53020434a6390624b907008a9,0xb53062434a4080e64b903808e1,0xd638e65a928104a4181a2409e0,0xd6392a18820290e642d5a00a01,0x95a14e188a4081873355900a03,0xe6b16a41cc520c41025be80a07,0xe6b16a290624a020399bec0a09,0x95994e080623a18523558c0a0b,0xa42d2d18820290e66395a00a19,0xc524ee081a82906232d7040a21,0x75a1c9080cd291431317980a23,0x6290ee1898942c20534b2c0a29,0xd638e84a820188a432d5940a81,0xe6b16a4a0a4188e1019bf00a83,0x6290ea724624342062cd8c0a89,0xc524ee299a81882022d6f80aa1,0xd5b90920d87314410289a80ba0,0xd63862290203992852d5980e01,0xe6b128398a418961029bf40e03,0xe6b0e6290625a8204a1bfc0e09,0xd638624a820290e642d5880e81,0x741820634625a8a44b94fc1089,0x962083728c76944102d93010a8,0xa6a48372d07314410319c010e0,0xe6918b525073144100dc183018,0xe6b1073156a20c41025c1c3020,0xe51cc520d8942c41034b543028,0xb63883315075244103588c3060,0x83a483538c56ac41030a1c3088,0xc71cc552d2820c410354d830a0]),
(0x503ce01c7ce00070e07bfc0,[0x64089095814d,0x8312d496a020,0x644040b1352a,0x640a5a250168,0x8342d4103449],[]),
(0x223ecc2200788f4fe000cc0,[0x41220ed62c60,0x187200a60a862,0x64600222b506,0x8301d0d28446,0x221b58742c80],[0xa5a4cd39061020457310980245,0x81892c398aa58404734c580251,0xe6b16a4a02731483101be40980]),
(0x6c000cc47e668cc0607b300,[0x22480a61b944,0x1708832a506,0x20488c523943,0x227006432505],[0xe6b16a4a0e520c41019be00283,0x831d2b731a100c45229b4c02c1,0x84acaa234cc38c41038d9802d0,0xc511071146b69921039a840514,0x941c4c30c8b515a1038c280914,0xe5b0c7434a3490410291680c14,0xe69d0a3148b60c410252600d10,0x6525676b101014831394cc110c,0xe6a4ec42cc310405229b4c1281,0x43156d42923130e1038d981284,0xe6a4ec42cc520c41029b5412c0,0x96194772da100c442a165c1301,0xe6b16a4a0e3118a1011b881304,0xe6b16a4a0e3118a1011bd01904,0x56214972da311cc10117b81b00,0xe6b16a4a0e520c41019c081d00,0xd42d2c31d45204031394cc2070,0xe6a8cb49d83104042a165c20c1,0x93ad88729a628c41011b8820d0,0x6208e34b1056ad41038c282414,0x93ad88729a628c41011bd02450,0xe6a90b2a58730c410117b824c0,0x21a08561d464ada1039a842814,0x6220e5729a312d810252602c04,0x93ad88729a311481019c082c40]),
(0x431dc0383980383871c1df8,[0x620a9a8580e9,0x61509075b520,0x4140d496ace0,0x620a16a3812d,0x43429a102ce9],[0xe6b1673148312921021bf8040b,0xc5b9a521cc312921021bf8100b,0xd72d4941cc520c410302d81407,0xe6a907304031312522dbf8140b]),
(0x303ef00186600f0f7ff8000,[0x43090c5601ab,0x43090cd600ab,0x641358b30025,0x4468ca15b0c0],[0xb6292870c41014873346d40903,0x6395841adc950820434a781051,0xe69d8b5250520c41019c203030,0xe6b1652250a30c4101dc0c3050]),
(0x660087129e382043e060c1e,[0x64025c54194c,0xa05392309882],[0x55356432187704031256440170,0xc5a1ca698e3494810098540283,0xe698a43a861031624a0cdc0285,0xe6b16a4a0e628404189c000311,0xe6b16a4a0e628c41011c040350,0xe6b16a398a3104044a1aa00381,0x152560110c540dc7634cb80485,0xb61cc4435ca48c41014f400813,0xb525c7620c568c410117f00a40,0xd4a986720a45840311d7e40b40,0xa19d882b56e110c10253c00c24,0xe699075148312d810252640c84,0xe6a0e44956c30c41029b701070,0x2594c37214920407634dd41111,0x92b1043354e5840311cf701130,0x4315636a1491040c3b8d941141,0xe6a4e56216620c41029b5c1160,0x25a543710c540407634e801181,0x56b164498e850c41039b201920,0x3621474b96d304052098201980,0xe6b1615250731483101c081c20,0xd71d6960506514831018402070,0x6208e11a588015ab538c2c2405,0x832d8a3b92d1148100dbd42424,0xe6a8c45a0ec28c4102565c2460,0xb614c4435ca48c4101cf402a40,0xe6b16a4a0e628c41011c102c20]),
(0x313e5c100461800f9e03fc0,[0x2419da262d40,0x64588270298d],[0xe6b16a4a0e520c41019c0c0d40]),
(0x207e781004f1801f3e39c00,[0x432b58102c8a,0x432040c6acaa,0x18a2900330447],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_20 : OK 14 L15.flatten (d14_1_20.map (fun x => x.1)) := bat_ok (by decide) d14_1_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_21 : List (ℕ × List ℕ × List ℕ) := [
(0x41308c121cf880f01800cde,[],[0x32b4ce128e44840c5a124000d1,0xa4b5682b1c3104073114f400f0,0xe6858b5250731483101c140243,0x3134892990101d8e52d8340245,0x533489189076040e52d8340251,0x51b4c7509c10112c5a12400305,0x95356e6150100c473114f4030c,0xc6a82972c08390662882540415,0x228d276b88c59941020bd40454,0x5391866a50e5040312d7e404d0,0x228d076b88b628c1024bd40614,0x7291884b4c10394312d7e40704,0x9419a41944b530e1038e380c14,0x2534ce194e10112c5a12401045,0x563568525c100c473114f4104c,0x84888c7354102ca331c61c1105,0xd4918629d010394312d7e41444,0xd731634a90521cc10095241c80,0x63b10b73523114810297841d00,0xe6888c4254b2840331c61c2091,0xa134c728dc44840c5a12402211,0xc2b56e4a903104073114f42230,0x969188394ce5040312d7e42610,0xe6b10b31d2520c410297842c80,0xe6b16852467314810095242d00]),
(0x20fcfc3801e00f0f1e78000,[0x83088c56818b,0x831316d28406],[0xb624e41a1c6288205349380871,0xe6b0ab5250730c41011c2008f0]),
(0x407f800f03c1e01f3effc00,[0x651116c68141,0x4428d8a68560],[0xe6a0e62906c5244102c9101027]),
(0x2a1e3e20063060e00039df8,[0x435040d42d2c,0x2250d004ad8d,0x1090298228464],[]),
(0x243e7c10078030001e7bfc0,[0x622040d4ad4c,0x12b6008328446,0x18a0246140887],[]),
(0x227eb8200630078700ffc00,[0x232a1a262c80,0x432040d42cac],[0x83a5aa730833144102ca1c0a98]),
(0x447f001703c11f003effc00,[0xa2091834816d,0x8110d850256d,0x8510d8b68029],[]),
(0x187df83f0000001f3effc00,[0x64088ad5018b,0x65091ac5804a,0x851894b6040d],[]),
(0x1fde60fc0ce67070e00000,[0xe53106240029,0x433840d230c5],[]),
(0x6180e000fbf078070e39c00,[0xa4039a348448,0x61708a45340b],[0xe6b16a3152820c4101dc242420]),
(0x608ce012c706205471190f8,[],[0xe6b16a4a0e629023101c280128,0x1039ac5a0463a92520d0a00215,0xe6b16a4a0e629061009c2c08c4,0xe6b16a4a0e629061009c300c84,0x8335cc18881594075251601015,0xe6b16a4a0e629062081c341045,0x31398d498853a90102c6b81207,0x1039ac5a0463a92520d0741215,0x4035cc509012ad2719916c1245,0x3131cd51c853250102c5fc1254,0x419d025b8ad4b141019b281c04,0xd724624316a21cc1015b2c2884,0x6429623b5cc290610250c02c04]),
(0x60b0e0121f18205047640de,[0x640314869526],[0xc5a9cd3a0c928c41010f2000e0,0xc5a9cd3a0c929061008f2800e4,0xe6b16a4a0e609483101c380123,0xe6b16a4a0e629062081c3c0125,0xa094c41256800dc7634cc00245,0x9418a45a84101d83734cf40305,0xe6a18b4a8c728c41010f4004e0,0xe6b16a4a0e628c41011c400c90,0x20b9ac22066015675251781025,0x62054041563489c7634d901045,0xe6b16a4a0e629061009c4c1054,0xe6a0e629041025835a9ae41205,0xe6b16a4a0e628c41011c541250,0xe6b16a0a50731483101c581450,0xe6b16a4a0e628c41011c5c1c10,0xe6b1615250731483101c641c20,0xc5a9cd3a0c428c41024f202230,0xe0b58b5250731483101c682380,0x641d2472d8a68403115bc02890,0xc2a56472147684031197942980,0x641d2472d8a68403115b502c10]),
(0x433108f86180e393008701e,[],[0x86b9841882501d465a51340095,0xe6b16a4a0e609483101c440160,0xe6b16a4a0e628c41011c4802a0,0x852d27100c408da573018c0415,0xe6b16a4a0e628c41011c501890,0xa3b1066948b704031256841a10,0xb6b98a4182938c452005002610,0xe6b16a4a0e628c41011c602a10,0x5729a6624885840311cf4c3210,0xd62c89438a730c41029b383810]),
(0x60e0e012373020454dc05a9,[],[0xc5a9cd41c2920c06114f2800e4,0xe6b16a4a0e620c41015c3c0126,0xa38ca24356e224cc0815cc012a,0x20aca0390666290d724ba80134,0x102d2838c4a618ad71171c020e,0xe6b16a4a0e629062081c700215,0x102ca35104661d0d724d90021c,0x9418a45a8413b06e680ccc0225,0xc5b94d2982041c441a49780231,0xa094c4125681b8ec034d14024a,0xe60d06684a251c805a517c0291,0xe60d06685623a8802a515402c8,0x9418a45a8413b06e034d1c030a,0x9418a45a84161dc3034ca80314,0x103109390465a8ad70d44c0522,0x5121471b8cd491616015cc0891,0xb525cd61848190e0095c3c08c1,0x501c41599045306e6a4ba808c8,0x8338833a92b089802b5b340c81,0x20b100390665a8ad724bb40d20,0x1018644344e29d4b6249d00d80,0x6209412a0e970d60634d141015,0x8335cc188813a8ab02517c102a,0x8335cc1888151d650251541034,0xb525cd61868214e1101c70104a,0x941c205a8a33304e69171c1051,0x51a820599043b04e6a4d901058,0xa6958b700463a023224978108a,0x522d283046a61c4d700ccc10c2,0xa284603356e11c8c4a1678120a,0x3019450b88d389696216781211,0x5024471b8cd5110c584b881218,0x522d283046a61c40734d1c1811,0x522d28305ca3b0401b4ca81848,0x9418a05a8413b06e69164c1c01,0xe6b1615250731483101c841c20,0x419d0672d8a10525035b342122,0x502d283046a61c4d71164c2302,0xb0a9cd61c8929902181c842380,0x503109304675a84d7113742502,0x203109390665a8ad704c2c2580,0x849c20618a452c4e68d44c2881,0x3220203394d3944c5a49d02920,0x801c41618a452c6e6a4bb42980,0x8498a061c4152c6e6913742c01,0x849c40618a452c6e684c2c2c20,0x203109390665a8ad7050602d00]),
(0x60e0e012373021464dc01a9,[],[0x941c4152dc061865234c8400d1,0x1039ac5a046291471a50a00125,0xe6b16a4a0e629062081c6c020a,0xe6b16a4a0e629062081c740214,0x502d8a0b88d11d2830db3408c1,0xe6a92762c20314441a15f40c81,0x8335cc1888151d650251981035,0x8335cc1056051ca41a50a01051,0x732d49410402b86d60416810c1,0x8335cc188813a8ab4811901225,0x20b9ac220662acea4811901231,0xd7296c491073144100cf9c1425,0x43ad4c4352e104c500cf9c1831,0xd730815a907299221817281c21,0x409d06138a01ad2c535af420c1,0xb008e17254819586234c842105,0x40296911d061b4ae6041682121,0xe020e6290414b06b535af42181,0xe6b16a214204a04730db342501,0xb025470b98d110c51a15f42c01])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_21 : OK 14 L15.flatten (d14_1_21.map (fun x => x.1)) := bat_ok (by decide) d14_1_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_22 : List (ℕ × List ℕ × List ℕ) := [
(0x618066103fc018070effc00,[0x1c40144342c29,0x8e2802340969],[0xe6a0e61892c290205a9ac80029,0x961945080ee41163135648002b,0x65b5cc18948080a449c50c0039,0x41b94d395064882062c9e000a9,0x52394d419270806262c9d802a1,0x961945080ee410625b535c0429,0xe6b164525073144100dc780c18,0x54b1c620d4b41c410357ac0c28,0x961d461890e080a45b53601421,0x72b94d080cc4906242cf4c2029,0x83394d188ec080a44acf542221,0x969d06728202906262c9942281,0xc4b94d3150720c4102cb382380,0xe6b16a3152820c4101dd202420,0xb61d260810e188a453576c2421,0x84adcd20d4c29c410197b42428,0xe6b16a41cc520c41025d2c2460]),
(0x4c3120f980988343e003fc0,[0x41620e402c6e],[0x852d236b987100c520418c0055,0x56a9c8310e100c4b624710024d,0x940c4c398aa58404734c480251,0xe6b16a4a02731483101c7c0580,0xe6b16a4a0e310406291c800601,0xd629277196101483121704124c,0xe6a82b6212311cc520157c184c,0xe5a9073148d604031256141850,0x43a0c35b142704092b5af02051,0xe41cc962d4520403135b242070,0xe6b16a4a0e628403111b3c2850,0xe6b16a4a0e520403119b803840]),
(0x387ff8000000001f3effc00,[0x622142b6b140,0x18b5008548c46],[]),
(0x6300c1c1ff8e383871c0000,[0x62704a650089],[]),
(0x608ce012c50e205471190f8,[0x22031483246d],[0xe6a18b5242701883114f4000f0,0x103109390462b46b53944c0129,0xe6b16a4a0e629062081c880215,0x61ad8a224e810405735a780219,0xe6b16a2904138c09419ae40231,0xc5a9cd41cc520c410251c80238,0xa094c4125683b003734cbc0249,0x9418a45a8411b807634cf80309,0x419d065b8ad4b041029b300328,0xe6b16a4a0e629023101c8c0528,0xe6b16a4a0e629061009c9008c4,0x7131ae4996829061029b8c0cc0,0xa29d883356e20c4102568c0d20,0x9698a87298b20c4101d8240d80,0xe6b16a4a0e629062081c941015,0x20b9ac220663a8055a51d01029,0x20ad492206669c057311781031,0xe6b16a4a0e629062081c981045,0x152568714c43b1a200cca81049,0x5224e81b0ca5b9a1008fc81054,0xc484c04396d50ce221526c1089,0x311ca66208b4b9a10286f410c8,0x86ad8a138a6190e1025c4c1844,0xe6b1615250731483101c9c1c20,0x6239824156351d21034de01c40,0xe69cc562d2820c410285782034,0x512dcd1a48c31d010293b42308,0xe0b58b5250731483101ca02380,0x3119454b48762d010392b824c0,0xb125ae618e829061029bd42580,0x54b94d1310b190c101cf282824,0x641c6272d8a491a1015bb42884,0xc1a4a272147599a10117802980,0xa594c8625cd20c4101d80c2c40,0xd724824316a394c100db902d00]),
(0x281f3808c60078073e39c00,[0x805946173446],[0x67348b2b1490806241dadc0439,0xe6b08b525073144100dca41300,0xe6b16a4a0a418820399ca82419]),
(0x41e101ef0400781f3e39c00,[0x626040452cae,0x4160ca452c0e],[0xd71968080ec290625257040439,0xe6b164525073144100dcac0478,0xa731ab49820220623945600489,0x4729a9395060806262c94804a1,0xe6b08b525073144100dcb01a00,0x7729a9188cc080a442cf142421,0x7729a933062080a442d1a42481,0xe6b16a3152820c4101dcd02820]),
(0x60b0e0109f18204367e001e,[0x222ad4e31c0d],[0xe6b16a4a0e61040520dc2c0131,0x502d8a0b88d188e9419b340215,0xb219893b54e2840312163c0530,0xe6a18b514c720c41024f201490,0xc4b56e39944284031216842130,0xc4b56e39944284031216a82310,0xe6b16a4a0e628c41011cc42510]),
(0x61c0c3047e788343e060cc0,[],[0xd7308b520e53040910d728001d,0xa399886adc920403115718001f,0xd730cb520e310409215718003d,0xd72969320e3130810150c40047,0xd62dc941cc5204031291d8004f,0x20ad4440cc5724076b11b80055,0xe6b16628c4a4840441dad4005d,0xa391886adc91040530d6d4009d,0xe519682a4e468c41031480019c,0xd7308b520e53040910d6d4021d,0xe6b16a4a0e310406291cb40241,0xe6b16a4a0e520403119c640243,0x419d0b715a1008c9629b280245,0x521d0b719a310409629b1c024d,0xe6b16a4a0e628404189c840251,0xe6b16a4a0e310406291c9c0641,0xe6b16a4a0e520c41019cbc0980,0x94148b534ec304031395c80990,0xe6b16a4a0e520c41019cc00d00,0xe6b16a4a0e520c41019cc80d80,0xa321876adc31040522569c0e40,0x851ccb6b1c100c452249700f00,0x832963110276a4057311b81015,0x512d83719a44040a49dad4101d,0x63ad486a5c1030831150c41034,0x8339676a583104052291d8103c,0x312d45490e6704086b11801051,0x93ad88729a628403111cb41090,0x93ad88729a418406289c841091,0xe6a0e522c69608c1029b281094,0xe6a0e62ac8960403129b1c109c,0x93ad88729a310405219c6410b0,0xa331a772d2100c45221cd41180,0x92b1a6729010116311dc501184,0xa331a772d2100c45221ccc118c,0xb520ec2b88930403135b1c1190,0xe6a58b31d0520403128f5c1580,0x93ad88729a628403111c9c1890,0xe329076a58100c4522dca81980,0xe6b16a4a0e628824181d001c40,0xd7310b51cc52040312569c1c80,0x832d876a5c310405229b841d00,0xb4b1c86a82311cc5201cf4218c,0x53acce4b58100c44429480220d,0xe4b58b51cc520c41021cd42240,0x521d0e5b14310409335b1c2241,0xe4358a498a31116101dc502244,0xe4b58b51cc520c41021ccc224c,0xe1b58b5250731481009cf4230c,0xc51d0b6a4c310405239a942580,0x93ad88729a100c45219cbc2600,0xa390ad4ad031040c3395c82601,0xd6214971cc520c4102dca82640,0x7520cb731a3104052258402700,0xe6990c3ad45204031258402980,0x64312772da310405228f5c2a40,0xd320e962d4520403139a942b00,0x93ad88729a100c45219cc02c00,0xd7316941cc520403129b842c40,0xd718ec42d4520c410249702c80,0xe6b16a4a0e520c41019d282d00,0x93ad88729a100c45219cc82e00]),
(0x433108f86120e393008701e,[],[0x852d241882501da673113400c5,0x963566720aa38403111c4802a0,0x452d223802830da57301680445,0x96b988518eb08c452004f00560,0xc3a0cb6a88928403139b380960,0xc6adc73250a204031156841160,0xe6b08a4a0e628c4102dc5018c0,0xe524ec5b4c520c410217a01940,0xe6b16a4a02731483101cb82210]),
(0x628046103d7100c00f381f8,[],[0xa1396d61128198203945780229,0xe6b164525073144100dc240d00,0x84adcd2a98620c4101d7b412a0,0xa6a167725843144100dc242440]),
(0x301e5e1401f01f870039c00,[0xa4601261b8e1],[0xe6b16a4990720c41015ca40d00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_22 : OK 14 L15.flatten (d14_1_22.map (fun x => x.1)) := bat_ok (by decide) d14_1_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_23 : List (ℕ × List ℕ × List ℕ) := [
(0x466019ff003e1f070ec6000,[],[0x952ca443420188e67311400099,0x852c203b5242986273118c00a9,0xe6a8625b020398a442557c00e1,0x85a462534a40818733988800e3,0xe62ca4524206986241dad800e9,0xc72883314ed5a041024b5401a8,0xe6b062398204a0a452d57801e1,0xd72cc541c8362441028b5801e8,0xe6b16a290624a020399ccc0209,0xc3a16e1882032925235b48020b,0xe6b1491896441c20315c500229,0xe6b16a290624a020399cd40269,0x92914b3302041c627355c80289,0xd62d0933820290623a94b002e1,0xc3a16d18820518a44b9b480a09,0xe6b16a4a041398a4181cdc1818,0xe6b16a41cc520c41025ce01a00,0xe5258b3148369c410217601a08,0xe6b14941cc520c4102dcec1e00,0xe6b16a398a4188204a1cf42261,0xe6b16a4a0e6104a4181cf82660,0xe6b16a41cc520c41025cfc2a00,0xc4256d29020188e6539ab02a01,0xe6ad493150720c410319ec2e00,0xd62d075248331441039c783600,0xe6b14941cc520c4102dd083800,0xe6b16a41cc520c41025d103a00]),
(0x60b0e0129e382043676001e,[0x2229ccd72c0a],[0xe6b16a4a0e61040520dc300131,0xe6a92762c20418a220d5f40215,0xe6a92762c82418a100d5f80254,0xd62d42718e84948100d0c01054,0xe6a92762ca440c410197a02130,0x9431c652ca468c4101d7a42310,0xa594c8625cd20c4101d7f02850]),
(0x284f230a06204c23c68701e,[],[0x81002e215a7325835a9ae80055,0xd5148c31d0b704031256a80390,0xa2002810ccb49da573116c0445,0x81040a22d23315c76b116c0815,0x8310ee2a9ac58c41024f200960,0xe6b16a4a06731481009ca80a90,0xb6b8e8530a920c410195a40aa0,0x9734c740404189855a9c340c05,0xb6b8a65312720c410216040ca0,0x97208c5356628c4101dc601150,0xe6b02b5250731483101ce41310,0xe29c883316a68403124f201490,0xe6b16a4a0e628c41011ce822a0,0xa4b4857190c5840311d82c2380,0xa4ad8e69cc818405209ca82460,0x851dcb6a48c284031195a424a0,0xc310ad52dc740c410256a83060,0xb5058e69cc940c45201ce43140,0x5711aa4b16640c4101d82c3220,0xd6148659d0970403129c103300]),
(0x60b0e0109e38204367e001e,[0x62b5230b082],[0xe6b16a4a0e628404189cd80131,0x5021cd08ce9309845a9c940215,0xa094c41256800dc7634cb00245,0xe698a462d2219d41020dd802c4,0x7131ae499685040520db8c0521,0xe698a45b1021a8e10250d808c4,0xe6b16a4a0e609483101cf00cc0,0xa29d883356e204031256680d20,0x9698a87298b2040311d7f80d80,0x432189188e0095ab5390601045,0xe6a92862ca219cc1010e7c1244,0xe6a18b514c720c41024f201490,0xc511225b50e19ca1019b901844,0xe6b1635250731481009cc81c20,0xd730c75a8a448c410214e41c40,0xe6b16a4a0e628c41011d042130,0xb221cd614e930c41029c5c2310,0xc1b50e5a8e6484052096f02380,0xa114c46a5681840c3b8dcc2501,0xd621474b8c520c4102dce82520,0x922cc83b58e50403115b5c2580,0xa594c8625cd20c4101d7f02850]),
(0x6301c02180183c2b79580c6,[],[0xe6b16a4a0e629062081d0c0154,0xd41dc32a5843096102888c0198,0x773502590c960ca102888c0264,0xe6b16a4a0e629061009d140470,0x9535862ac48390610380b804b0,0xa3890972da61b08101574004e0,0xd710ca3ad8540c410250b40550,0xd710c752d8828c410252480660,0xd72d883a924198a1009d14090c,0xe6988b628e3115010250b40944,0xe6988b61d43120a10252480988,0xa4b1ab118a41a0e10380b80a0c,0x75204b6a5cc218610157400b08,0x4335c31150b628e10250b41054,0x4335c3120ab61d410252481098,0x2428ec2186b6a5c101574010b0,0xc5b9a4198a83a921009d1410d0,0xd625441a0eb118a10380b810e0,0xe6b16a4a0e629061009d1c1430,0xe6a0c52258758c41029b041450,0xc5b9a4198a83a921009d1c14c0,0xd7306942d4521cc1009414180c,0xe6b16a4a0e629061009d241844,0x3639a521cc942d4100941418c0,0x6239a540c4a3ad810250b42114,0x811d461b08972da1015740220c,0x6239a828c4752d810252482224,0xb635c62906a4a0e1009d142304,0xc6a928390662ac410380b82308,0xe68d8b52507314810094142430,0xd72d883a924198a1009d242510,0xc1b5c73148b525010094142700,0xd72d883a924198a1009d1c280c,0xd719096148311d61029b042904,0xb635c62906a4a0e1009d1c2b00]),
(0x6301c02180183c234b500cc,[],[0xd41dc32a5843096150088c0154,0xd41dc32b12432c4a08088c0198,0x61a98b101090b8853b45200461,0xb1b98610127428812b41340470,0x61a98b12009091c72b452004a2,0xb1b98612407411450b413404b0,0xe41cc568963205496013080641,0xe41cc56ac432282c4813080682,0xe6b16a4a0e629062081d18090c,0xe6988b628e3115010250dc0944,0xe6988b61d43120a00a50dc0988,0x36ad2c408ee091462813040a03,0xe6988b628e3015090892340a41,0xe6988b61d43020a14892340a82,0x95b46e0914c408e62813041023,0x4335c30150b628e90892341025,0x4335c3020ab61d41489234102a,0x4335c31150b628e10250dc1054,0x4335c3120ab61d400a50dc1098,0xb635c62906a4a0e2081d1810d0,0x362c8a68829018a83b81d81803,0x230c243a5c55a98d4013dc180c,0x1198455a9843a5cd4013dc18c0,0x63a1c320545689696013082025,0x63a1c3228256ac4c481308202a,0xc50cc90b88b101053b45202205,0xc50cc9091cb120072b4520220a,0xc70d6742886101212b41342304,0xc70d6741146124050b41342308,0x5404ce6a88c59c491813302430,0x8684e9618aa588041b85802510,0x60a0ac59c4e6a8891813302700]),
(0x41e121f700301f9f0039c00,[0x2240c855b00e],[0xa3b10d32420290625b96840289,0xe5a90d624e60806229161404a1,0x9638ea5b4c520c410217a82680,0xd62d4941cc520c41039d203280]),
(0x6301c021801a3c2a78584c4,[0x160864439aa,0x1800b54821c43],[0xe6b16a4a0e629061101d140154,0xe6988b628e201509184bf00191,0xb1b98610127428816941340198,0xd72d883a924198a2005d180264,0xa0144e6192440ced0ac2600268,0x5410ce6844c59c091a862004a2,0x96a983111683b80131594004e0,0xd710c752d88288201a4ffc0660,0xe6b16a4a0e629023101d3c0682,0x502461608c7591aa439b600905,0xe6988b628e2095001a4c000944,0xe6988c5a8e20a0a01a4be40a48,0xe6b16a0a50731483101d44102a,0xe6b16a4a0e629062081d481091,0x5410ce6a84c59c091846781098,0xd400a60b1271a88b13864010a2,0xe6b16a4a0e629062081d4c10d0,0xd625441a0eb098a203814010e0,0x38d227048a5998d414e481844,0x1639a521cc942d4310145018c0,0xb48d4d2382743045300a38200b,0x62250568c0c3ad4e089108200d,0xe6898b52407314830a1474202a,0xe6b16a4a0e629062081d502105,0x6239a540c4a3ad810250ec2114,0xe6b16a4a0e629062081d542203,0x62250d28c4762d400b90dc2224,0xd01029415471ac46639b102301,0x5410ce6844c59c091a89442422,0xb23986285283a80268c5bc2602,0xb0b98628d283a8446808fc2700])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_23 : OK 14 L15.flatten (d14_1_23.map (fun x => x.1)) := bat_ok (by decide) d14_1_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_24 : List (ℕ × List ℕ × List ℕ) := [
(0x6301c021801a3c2a3b50485,[0xa3004c44b9a7,0x2060d496b8e4,0x909dc562c6a,0x74850c2b543,0x610158d49c8e,0xa3004c43b5c9],[0x61a98b12009091c76945200198,0x5410ce6844c59c0950c6200470,0xd710ca3ad8540c4102506c0550,0xa58a1acce408a469cbf00924,0x52298b0204908dc76985800988,0xd710c752d8928c4102123409a0,0x9535862ac280106271c20c0a03,0xd4b14b12003714273106400a09,0x5104e91a08b019ac7285a00a0a,0x2b50a11c2c4986b7109c010b0,0x2b50a21c6c4982b70864010d0,0xd625441a0eb098a203814c10e0,0xe6b16a4a0e629062081d581403,0x9591c13354703048195954180a,0x1639a521cc942d4310144018c0,0x84a9873140d58c41711ab8200b,0x7204ac4980d1286b4391f82203,0xb48143695c70b0483103202209,0x61810a224ac09c4d72c81c220a,0xe6b16a4a0e629062081d782301,0x5404ce68c8c59c495008982430,0xe6b16a4a0e629062081d802510,0xb0b9853246812887680a282700,0x959dc21b5460b00541121c280a]),
(0x41e181f30031801f3e39c00,[0x430a9855808e,0x61508a45b00e],[0xc49cca0810d188a45b97880621,0xe6918b525073144100dd400660,0xa3b10933820290625b58dc0889,0xe6b0cb5250720c41015cec1818,0xe524e562c83698410217ac1888,0xa3b10933862080a45b58e02881,0xd62d493150720c41039d2c3200]),
(0x49806610fff000070e39c00,[0xaa200c809d22],[]),
(0x41f120f980988f4fe000cc0,[0x6401d022b026,0x833802c6a046,0x64384022a186,0x8361d010144d],[0xd3a50b2314e1040530d044005d,0x86b9862ac8750403125184009c,0xe6b16a4a0e3118a1011d300184,0xa7358b4a0c52040311c4f0018c,0x92906a5b846620e10356000194,0xe6b16a4a0e310406291d380241,0xe6b16a4a0e520403119c680243,0xb539ac391253040810dc840251,0x65b14449d0570403135a5c0413,0xe41cc520829601a35a9af40415,0xc729a73148312d01024b400434,0xc5b9a941cc5204031291c40443,0x43a0c2715a358409629af00451,0x93148a5b867620410358c80494,0x963568728c101c83115d300584,0x9398aa5b88860403134ef40590,0x43a0cb715a310409629b400641,0xc539a8299231116101cf580984,0xe6b16a4a0e310406291ca00a41,0xe6b16a4a0e520c41019d701180,0xc6adc732881025031156a81184,0x9398ab5348c40403138ed41190,0xe6b0ab5250730c41011cf4184c,0x9638ca59483120e10357a41904,0xc6a1cb51cc100c452256f01980,0xa3b1066adc31040522561c1a40,0xe6b16a4a0c52040311dd5c2240,0x43a0ce5b143104092b5b402241,0xe6b16a4a02731483101d982580,0xe6b16a4a0c52040311dd342640,0xc424eb6a8c310405239ac02980,0xa2988d4ad031040c3b95f02a01,0xa3b8cd5a50310405231ce42a40,0xc6adc9428c100c4521d8203180,0x6729a76256310405220f543240,0xe6b0ca4a0e52040312db643840,0xe5a1aa49cc3114810316fc3880]),
(0x431d0e3e000e3f3f71c0000,[0x23008863b0a8,0x411808569988,0x61608a469cc0,0x2220ca638188],[0xa6b1c41ace62a441020a20004f,0xe6b16a4948312020399d340109,0xb6b98a40c45224c101c500010b,0xc3a0cb70c4929020535b840119,0x9398aa5a18313820234ed40149,0xe41cc52258312c206a9b240449,0xc6adc629062081074a891c04c1,0xe6b16a4948312020399d5c0509,0xc424eb68c4522820339ae00909,0xe6b0eb5250520c41019cf81807,0x9638ea598a2080834357a81901,0xc424eb690662a841039ac42908]),
(0x6301c02180163b2c7760106,[0x222b52723006,0x41291206b1c6,0x416958722406,0x41290ed3300e,0x50b8e922c46],[0xe41cc56ac43229810253080198,0xd710c752d8828c220252340261,0xe6b16a4a0e629061009d3c0470,0x9535862ac48390610381dc04b0,0xd710ca3ad8540c410250780550,0xe698ab61d441a04102522c0988,0xa4b1ab098a41a0403b820c0a09,0xe6b168398a41a441029aac0b08,0xa690c71b1682a5c1009a08102c,0x53a5441b4cc5a0410392581098,0x3220ac4984d7296101c87410b0,0xc5b9a521cc942861009d4410d0,0xe6b16a4a0e629061009d8c1430,0xe6a0c52258758c41029af81450,0x23a5662146d621c1029a34180c,0x3639a62a0ea4ac8100943818c0,0xc539a858c4521c20325ab82209,0x6239a828c4752c2062524c2221,0xc135c73148b524680054742301,0xe68d8b52507314810094342430,0xe6b16a4a0e629061009dc02510]),
(0x6c010c26001ecc8f619b300,[0x41601a352086,0x64135c861c20],[]),
(0x43e101f700301f9f0039c00,[0x43004855b10e,0xe64356a22405],[0xe6b1695106241c20315c600289,0xe6b166291490806241db3c04a1,0xa3b8cb6b062080a44a1ce40681,0xd62d4941cc520c41039d203280]),
(0x290f260906409843c0a1cf8,[0x411b1aa59c08,0x10b031c510c81],[0x3080a24a16623147735c3c0185,0xa6b848390a662c61024dbc0314,0x742465309cc52da10110d80384,0xa19528389cc32da1010de80a14,0xa4a065309cb3b1a1010ddc0b04,0xe3350b3a54c20c410156d40c94,0xe60027124c81948a5b51103005,0x642464289cc52da101d51c3104,0x628d09509cb3b1a1010e543404]),
(0x6c010326006653a3396001e,[0x5618221b9a4],[0xe6a0cc4ace520c41029a681430]),
(0x49e101f30031801f3e39c00,[0x85029823846d,0x62004857314b],[0x55250332cec11020734d9400a9,0xe6b16a2912818820399d640621,0xc7116d525073144100d9e80660,0xc3a0c45b420514624b9b7c0889,0xe6ad0c524c520c4101d9ec1818,0x9638c552c8341c410357c01888,0xc424e65b462080a4539acc2881,0xe6b164525073144100ddb82980,0xd62d493150720c41039d2c3200]),
(0x296320c906408354c81e0f8,[],[0x3080a24a1663b9a4629c3c0065,0xe6b16a4a0e629023101d600188,0xa6b868390a61040b62544c0225,0xc734055a861125073116e80a05,0xe5b526120ac190e10294100c07,0xe6b16a4a0e629062081d680c15,0xe6b16a4a0e629062081d6c0c45,0x93a1ae1b16a31481008fa40c54,0xe6b16a4a0e629061009d742414,0x918904331c53ad41035cd82444,0xe609274154359881034de83014,0x7624433348e5a8a102168c3024,0x7624433348e5a8a10216803404]),
(0x6c0107260046c3b319e001e,[0x6614640b942],[0x53912c42dcd30c41029cc402b0]),
(0xccccf0799f8c0c0000001e,[0x5098e851049,0x72a0830b8c2,0x60291493b0c8,0x412812a42cc7,0x92a8640b0c2],[0xe6b16941cc520c41029da01830,0xd72d8941cc520403129da02430])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_24 : OK 14 L15.flatten (d14_1_24.map (fun x => x.1)) := bat_ok (by decide) d14_1_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_25 : List (ℕ × List ℕ × List ℕ) := [
(0x290f230906408c50e060cde,[0x160620a313881],[0xc52dae41cc928c410117f000e0,0x7419895b9aa18405209d640183,0xb4a02251864030e56b8cdc0185,0xe6b16a4a0e629061009d7c0234,0x1380ac224c3409ca5b4e480305,0xa6b848390a61ad81024c080324,0x862d26691c550c4101cf4008e0,0x32182a12169015ac3b8cc00a05,0xe6b16a4a0e629061009d840a14,0xe6b16a4a0e628c41011d880a50,0x93a1ae2b16a30c41010fa80c50,0xc52dae410c928c4101d7f01290,0xe6b16a4a0e628c41011da41450,0xe4b56c418aa2040311d7e420e0,0x74a064330aa1040b6b9aa02181,0xe6b16a4a0e628404189da82441,0xb391482b589704031196942450,0xe6b16a4a0e628404189dac2481,0xe6b16a4a0e628c41011db03030,0xd3104c2a4e81840b538e603041,0xe608a7224c34040a5b4e883101,0xb60cc75350e484052096f43120,0xe608862a4e81840a5b4e903401,0xe6b16a4a0e628c41011db43410]),
(0x9e181ff0030001f3e39c00,[],[0xd62c8a4a06271420399b380289,0xe6b166291490806241db800621,0xe6b0cb524a40806241db640681,0xd62d4e3150720c41025d2c0b80,0xe6b164525073144100dd903800]),
(0x6c010726004653a3396401e,[],[0x4335c542d821840a3a4de80151,0xe6b168394c102924189d480185,0xd710cc5a0a3128e1024de802a4,0x659d0d4a983704052094b40550,0xe6b16a4a0e628c41011d9405c0,0xe6b16a4a0e628c41011d9c0680,0x8490ca5b4a3130e1038d400684,0x4494ee5a18a68403119cc406a0,0xa610ed5a4c870403115b4c06c0,0xa4b5c532d87204031218380740,0x84a9862b56438c41039b940780,0x5535c932d844040311d8000813,0xe6a82639460231624a16400815,0x2a9611b0c811dc44b5c700825,0x3535c92ad824040731177c0911,0x75112d42d86704031155a40950,0xc5b9a74254530403111d9c1140,0x4321256ad421840c3b8d401141,0x53912c42dcd50c41019cc41150,0xa6212b694c720403139b9411c0,0x74196c525ae194810094b412a0,0xd7292c598a438c4102183812c0,0x43a9864adae40c41015b4c1340,0x63954b4a1ae60c41011d941380,0xe6a0cc4ace520c41029a681430,0x429d89599cd50c4102183814c0,0xe6a0cc4ace450c41015b4c1540,0x8339a75a58a20403115b4c1680,0x7610ae32d2a684031218381700,0x260cae42cc46840a3a4de81901,0x6639a942d47204031155a41910,0xd7298942ce520c41019cc41940,0x9639a732d45204031216101a20,0x3639a84a966384052094b41b00,0x83082b1b0a051dc44b5c702015,0xa0b9a329cc40092c5a16402025,0xd7154c5992820c4101d800202c,0xd70d4c5952811cc101177c20a4,0x449d4c5a1ae30c410155a422a0,0xe6a58a598e428c410216102450,0x3289865a1cd228e1024de82484,0xe6998a5a12438c410155a424a0,0xe68d8b52507314810094b424c0,0xa635c75a12428403119cc42680,0x54916d3b0c870403129a682a40]),
(0x3e121f700301f9f0039c00,[0xa4400233b046],[0x93148a58cec40820734dcc0129,0x5721ab3982049062629c540289,0xd2b08b329c7188204a0fc804a1,0x9398aa5910c08062734da00521,0x6725ab41c62080a4629c580681,0xc3a0cb69020514624b9b700909,0xd62d462b90720c41025d2c0b80,0xe6b0cb5250720c41015d101818,0xe524ec59483698410217c01908,0xc428c971c20188a45b58fc2901,0xd62d4941cc520c41039d203280,0xe6b16a491073144100ddc83900]),
(0x6c013021801e3c0f79e0cc0,[0x4160064539a8,0xc0b50a1a444,0x2260c043b9aa,0x20608e823943,0x2604643b9a8],[0xd710cc5a8e5404021a4d940251,0xd710cc59d4548403120d940851,0xd729852250b11c61019b040854,0xe6988a3ad8311501024bd00944,0xd710cc59d4548c41020d980950,0xe6b16a48c4740404315d941211,0x43212d28c4b530e1038e581214,0xe6b16a4948838c41019dcc1310,0x6429c75840523523131d641904,0xd729894148b38c41019cf01910,0x5639ab50c47325010116b41b00,0xd7094c59cc928403410e742051,0x622503115ac3ad410390b42054,0xc2b5cb50c4941cc10118f824c0]),
(0x290f260906409443c0a1cf8,[0x1681b1c509002,0x10b60c850b802],[0x46b84b1a90c398a1025ba00078,0xe6b16a4a0e629062081dbc0185,0x15010b49584139a619cbdc0189,0x64a8072b50c0adc41881800311,0x96b8024296c29027199b180381,0x76b849510a662c61020dd00388,0x76b8853092a62c61020e740468,0xc3b5095888a30ca10392400834,0x32182a121696940c3b8cb80a11,0x61a4a4389cc52da1020e880a18,0x553066220e95b441039a880a48,0x7530c8289245b461039b900a88,0x53100c724e81882a5b51180b01,0xb628482b92d39061019b780b08,0x51a5063898b23541039b6c0c48,0xe6b16a4a0e628483101dd01007,0xe6b16a4a0e629062081dd41105,0x76b845511065b0610250542068,0xd0918a38103588c54b9afc2441,0xe6b16a4a0e629061009df82448,0xe6b16a4a0e629062081dfc3005,0xe6b16a4a0e629061009e103104]),
(0x291b260906409145c0c19a9,[0x10b031c519022,0x18b020e320825,0x168031c510483,0x18b020e328444],[0xa734054b0cb41c83105d800071,0x4414c75a92c189c00b59400078,0x1380ac224c31394b6a0e480186,0xb4a0225186461cad038ce0018a,0xb4a022518643b1a5038cc80194,0x64a8072b50c584831381800270,0x86b8433ac8c524c5081d24030a,0x9435cb605473144020c5800314,0xe6b16a4a0e629062081dc40831,0x348107594ca2304e68529c0838,0x6124e12014e28d0c5b5d540861,0x32182a121692b587038ce00a0a,0x32182a12169694ec038cc80a14,0x61a4a46002752c4e6a0e480a18,0x34180c1392d3aca40a9b180a28,0x553066220e96ac41039a740a50,0x96b94b600e6290620a1b140a60,0x65b0492b54e20507181dc01045,0x732169531cd188a4081dc41085,0x65150b380691388c68529c1086,0x96b80261868290eb0a9b181182,0xa734454b0cb41c81181dc02031,0x742465611a65a841038ffc2068,0x74a064330aa105ab039a742184,0xe6b16a4a0e629062081de82441,0xd0918a18127588a8339b002442,0x938183511a12a162339b002448,0x65b0092b54e20d07105d803005,0x9628cb39488700620b59403006,0xd3106c2a4e81056a038ffc3042,0xa700e40a4c2430a35b5d543081,0x8634053a8c920d611381803104,0x73014c5b92d188a40a1b143180]),
(0xf80e6133c3e00070ec6000,[0x625048533807,0x6250406234e5,0x2200c853a9c6,0x61508a4381c6],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_25 : OK 14 L15.flatten (d14_1_25.map (fun x => x.1)) := bat_ok (by decide) d14_1_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_26 : List (ℕ × List ℕ × List ℕ) := [
(0x6c01182039301b980eddc20,[0xb48cc713941,0x2200c854b5cb,0x4100c854b9ab],[0x5024623202c235c75a9b600129,0xe129646346749901015da80254,0x612d042a86c49da10392a402c4,0xd710cb60d4710405424f780521,0xc139a45a866494e102180c0528,0xd729852052838c0b119afc0829,0xd729852050919c0b119b000851,0xb220e66b8a95302310190808a8,0x511c6b2198a435c102549c08d0,0xd710cc58cea104054a0d900921,0xe6988a38d6c2a041024bfc0928,0x30282c310eb125056b8ca80941,0x9414ec0196a0b5c410d26c0c11,0x52286c11d664b5c10204e40c50,0x32a88b119874b5c1020e380e10,0xe6b16a4a0e629061009ddc1094,0xe6b16a4a0e629061009de01214,0xe6b16a4a0e629061009de41284,0xb120e473469519810156a41304,0xc125046b866594e102861c1680,0x2b5011984c22d4e3a5c941901,0xc6990e494833a84102dd7c1908,0x1639ab524c541c831016d81b00,0x7014624a02d6188b5390042029,0x71106b425a532981039a7c2054,0x94188c10d6a2b5c101cc0c2094,0x9228e61b0ab439a10099142098,0xe6b16a4a0e629061009e0020a8,0xc11067735654a0c1029b6820c4,0x7125654188e5358100ddf820d0,0xd620c520dc91040752ddbc2421,0x61ad457348961c41021a8c2428,0x248cc72910e531a102d5502444,0xc0b5cb524c541c831018f02460]),
(0x6300c061801a3c2a7950485,[0x127081482ad83,0x51b8e922c26,0x203b0a351128,0x329121331cd,0x12009dc542c6a],[0xe6b16a4a0e629062081dd80099,0xe6b16a4a0e629062005d5800a1,0x952dc62b4241a0e203026000b1,0xb725483906d098a203026000e1,0xe680cc59d4508d282091000550,0x5411616a84c3240770c1d00660,0x95b4262a84c1a0e470197c080d,0xe6b16a4a0e629062081df00889,0x59dc2404ac1a8c46a4be40924,0xe6b16a4a0e629062081df40a09,0xb4b8ed5086c0182522121c0a0a,0xd625441a0ee098a202c2600b20,0x4335c31150b628e10251081054,0x432123134ab51d810392341098,0xe6b16a4a0e629062005e041430,0xe6a0c52258758c41029b081450,0xe6b16a4a0e629062081e141482,0xc5b9a4198a83a922005e1814c0,0xd7302942d4521cc3009474180c,0x83358311d452392102ddc41844,0x11a90511984724ed5813bc18c0,0x5010ed0a84c4986b7213382209,0xe0b58b5250731483101e4c2301,0x6385646a84c2a4687008842430,0x2481c62146a0a18b69dd542510,0x9690ec12c0e284c81a99582602,0xc0b5c73148b525030094882700]),
(0x290f230906401c53e060c1e,[0xb6150313881,0x1805a0e11a844],[0x742465309cc229610350d80074,0xe6b16a4a0e609483101dec0380,0x96b8874296c30c41015b700870,0xb734e850d2c314810098fc1070,0xc388ce424a3684045a9c902411,0xe588662a14920407634ddc3011,0x7624aa3356e204031218dc3410]),
(0x6300c061801a3c2a79504c4,[0x1203a8615b988,0x162869138e8,0xe04a06c5342b,0x18009c484b543],[0x13a1237088a5998d014c440065,0xb725483906d098a203025400e1,0xe6b16a4a0e629061101d1c0154,0xe59c444a00d304aa1b02540261,0xb48c4a691cc09ca80181e00298,0xd710ca3ad8540c410251040550,0xe6b16a4a0e629023101d8c0682,0xd7302a02c851a0463a5104080b,0xd72428628462146b381d1c080d,0x70812220dca5998d414c440924,0xe59c444a00c304aa1b425409a0,0xb725483906c098a20342540b20,0xd724620a966414e023095c1054,0xb490c168dcc29c085087981098,0xe6b16a4a0e629062081e041422,0xe6a0c52258758c41029b141450,0xe6b16a4a0e629062081e181482,0x7058942d473148313549814c0,0xe6b025025071ac46229b14180a,0xd72c02229262a0e30b095c180c,0x552402718e460d6d0a129c1844,0x16186569c0b4a90e2094981882,0x1639a521cc942d4310147018c0,0xd71029414071ac46629b14200b,0xe6840a488862a0e35b095c200d,0xa2b9a6488241b1603a129c2105,0xe6906a58826414e04b095c2114,0xc09067015ab4a90e3094982203,0x95a8c3705ac29c082087982218,0xc09067714495a14d3014702301,0xd72448628262146b381e042422,0xd700c96148758c41429b142510,0xd72448628262146b381e182602,0xe0098b52507314830b54982700]),
(0xb3070c9e4670000618001e,[],[0xd72d8a2a50730c41011da01a00,0xe6b1655250730403111da02500]),
(0x6c01072301065393c06701e,[],[0xe6b168384c502924189d4c0125,0xd625483802b710662881400145,0x4335c54098b1840a3a4dfc0151,0x9535815b907018a41881400225,0xd710cc58ca8128e1024dfc02a4,0x8490cb509a51b0e1038e6c0544,0xe6b16a490e828c41019d940550,0xe6b16a4850731483101dcc0560,0xd729873156820c41025ba80720,0x5424e4189cb329a1031da80854,0x94188c38c4102d456b8c000905,0x26212e28d4b68407310e900911,0xd710cc58d2511d41020df80944,0xc69d09710ca58c41015ce80950,0xa635cb410e628403125ba81160,0x43212d28d6a1040c3b8e6c1221,0x63954b4b9a820c41031d9412a0,0xc5b9a83994908c45201dcc1320,0x621cac4b5ca58c410217e41490,0x260d2e2214b68406394e881901,0x44a1676a98628403139b5c1940,0xe6b16a4a0c520c4101de281a80,0x3639a83996a484052094f01b00,0x62250208187195ab538c002025,0x84898a5b5c519cc1010e9020a4,0x4335c92898b18407520df82221,0x93950e598831040a6b1da82281,0x532d28731aa20c4101dce822a0,0x34898a5b5c4418e1014e882424,0xc5b9a6291494040311de282450,0xe68d8b52507314810094f02460,0x85912c314ed50c41039b5c2620]),
(0x6301c06188183c2a795008d,[0x293ac6553808,0x2959dc540c0a,0x202b8e93286b,0x2959dc040d45,0x1213816a2b903,0xb0b90a30925],[0x45b069014ca684477201d00099,0x362c8a68449014c77201d00189,0x522da609c021a5ca430cc80458,0xc724ea1340159506191dc404a1,0x9591c1335470304828d95404a2,0x362c8a68449020c77141d00648,0x23a5662146d6202e501a340682,0x829881139a70316950c944090c,0xe6988b628e3115010250e40944,0x8299420b5c70312b20c4e00b08,0x4335c31150b628e10250e81054,0x129c8a1b4460312b7211f810a1,0x2639a521cc942d4300548810c1,0xe62c8a020e1498a21b45bc10d0,0xd6240321d0b1182553810810e0,0xe6b025025071ac46511b141430,0xe6a0c52258758c41029b0c1450,0x43a5a1338ab0304850d9581482,0x9135c51988a0a18b01de1814c0,0x1639a521cc942d431014a018c0,0x63a1c2011450b16968c180220c,0xc6a928390662ac220382142308,0xe6b16a4a0e629062081e9c2422,0xe6b16a4a0e629062081ea02602,0xe6892a0a1851988b01de04280c,0x6435c758c4522581029b102904,0x33302b4a90569c0e1114982b00]),
(0x6c011c2261064f839803fc0,[0x83380225b5c9,0x71b92b09882],[0xe6b16a4a0e628404189e080151,0xd729873148312d01025bac0704,0x64296310407730892b5afc0815,0xe6b16a4a0e520c41019e0c0843,0xe6b16a4a0473040520dde40851,0x94188c38c4b504056b8bfc0911,0xd710cc58c4751521020de00914,0x46950e599831040a3a5db40941,0xd729894148312ce1019d040944,0xa6212b69cc100c45239b9c110c,0xe6b16a4a0e3118a1011e281304,0xb61cc86b94100c452257841680,0xc32d4773521014831209a01700,0xc6990e494831040752ddb01901,0x45b50c29943138e1025c5c1904,0x3639ab52501014873097001b00,0xe6b16a4a0e628404189e342051,0xe6b16a0a50731483101e242083,0xe6b16a4a0473040520de302091,0xe6b16a4a0e520c41019e4020b0,0x8395893288312da1039c042604])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_26 : OK 14 L15.flatten (d14_1_26.map (fun x => x.1)) := bat_ok (by decide) d14_1_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_27 : List (ℕ × List ℕ × List ℕ) := [
(0x680d302182183c3379e001e,[0x41580ea2b106],[0x622503095ac3ad420391080055,0xa5b58271cc94148100c2300254,0x94188c1ad41015a23b8c0c0845,0x64296311dcc224a1035af80854,0x9228e661561021c31359140944,0x53212d20c4b530e1038e5c1214,0xe6a92b61cc100c452214f41700,0xc6990e28c4101d444add881805,0x83a98930c4102dc5234fa81807,0xe6a8cb614894040311d75c1813,0x5639ab50c47325010104101a03,0xe6b16a49cc520c41021e241b00,0x622503115ac3ad410390782054,0xe4292b61cc100c4523550821c0,0xe69d8b5250520c410195002430,0xd620c52392750c4102ddd02450,0xc2b5cb50c4941cc10118ec24c0]),
(0x6c11182019301b980eddc20,[0x958cca0b0e2],[0xe6b16a4a0e629062081e1c0055,0xe6b1683854920c06289d500129,0x9535815b8c520c0838823c0229,0xd710cb60d47104054250040521,0xd729852052838c0b119b0c0829,0xe6b16a4a0e629061009e200854,0xe6b16a4a0e62904100de0008a8,0x712565419c46a861031df808d0,0xa039a22902962d0619cc100921,0x94188c38d6a2b441038c140928,0x622503104ae52c076351081029,0xc539a720d6510409419b601121,0x43212d28c4161c0b538e481209,0x768ca61298b225010392401680,0xe6b16a4a0e629061009e2c1814,0x38d015984e535842a5d6c1905,0xc6990e494833a84102dd841908,0xe6b16a4a0e629061009e301a80,0x1639a6291285a8e31014041b04,0x622503104ad5a80c3b90e82029,0x622503105a552c0c3b906c2051,0xe6b16a4a0e629023101e3820a8,0xe6b16a4a0e629061009e3c20d0,0xd11065419c93a961031e1020e0,0xe68d8b52507314810095042403,0xd620c520dc91040752ddd42421,0xd620c520d2e1040752ddfc2441,0xc0b5cb524c541c831018e82460]),
(0x6d010c2061060f839983fc0,[0x4168064438ec,0x83380225b9a9,0xe02356912861,0x1a011d0c1a824],[0x622503104056b0eb5391000055,0xd01025531c941c6b119b100115,0x9535815b8062a0e418824c0215,0xe3250a62da52040311de400740,0xd729852040942c47199b100815,0xc110677354b28409419b680851,0x94188c38c4b504056b8bf40911,0x911c6c3110b515a1038bf40914,0x6008234a0856ad4c3b91001015,0xc539a720c4b2a501019b681114,0x85b1a72b8c100c445253f81941,0x8315c763561011431253f81944,0xe6b16a4a0c520c4101de401a80,0x3539ac5a121014873095bc1b40,0x6008234a0856ad4c3b90e42015,0xe4292b2b1a7304031115082083,0xd110654198e4840752de102091,0xe6958b5250730c41011508240c,0xd620c520c4e49d4102de102414]),
(0xb3070c1fe60030c6180000,[0x821810129d66],[]),
(0x40f0e0129e382043676001e,[0xc02b5240b062,0x1a0298e222c23],[0x51208372ce93040a6b1d740131,0x7021cd08ca9309845a9c980215,0x7121cd1956931181029c4c0254,0x9418a452dc219d81034dd802c4,0x54b90d59c6230404629c4c0311,0x9698a87298b2040311d7f00590,0xb49103395c2329a1031d741054,0x52292832dc219d81034e7c10c4,0xe6a18b514c720c41024f7014c0,0xe6b1635250731481009d281c20,0x832d853b52e20403129b7c1c80,0xb12548714c418407634e7c2121,0xb114c47254818407634dd82301,0xa594c8625cd20c4101d7f02850,0x53b10b3394d20403124f702920,0xd731654a0e620c41029b7c2c20,0xe6b16a4a0e609483101e782c80]),
(0x63010c085c17c030163ade0,[],[0xe6b16a4a0e629023101e440058,0xe6b16a4a0e629062081e480061,0xd72d89518a839062081e480091,0x41a0e1019454b9a262cf3c00a5,0x321cc261528539a102cf640584,0x4198ec121454b9a102cf640a24,0x4198a1021474b9a262cf340c05,0x240cc53b124539a102caac1184,0x2618e321528539a102cf641884,0x24308728d464b9a102cac01a04,0x728cc81114c4b9a102caac2224,0xc11cc41a1454b9a102cf642424,0x72918240d464b9a102cac02504]),
(0x630103091a27cc00469f01e,[0xa07254223423,0x1202b9a121843],[0xe6b16a4a0e628404189e640481,0x43316e69d4940c4101457c1190]),
(0x6301c00198663c3c79e001e,[],[0x4198a93a901031ab138f940145,0xd724e8628462146102dd1c0154,0xe6b1652292838c41019e500450,0x622503115c7629610352440454,0xd72d0521ccc48c41029c1404d0,0xe690ac59d4648c410218040550,0xd72d8a4948838c41019e500910,0x43212570c47629610352440914,0xe690ab628e640c410258040950,0xd72d0521ccc50c41025c140b10,0xe6b16a4a0e629062081e600c0c,0x732925221a31396103186c0c44,0x63a548694831396103186c0d04,0x53a54101983139046acb301045,0xd7248312966414e10309481054,0xd72d431250521cc1030a3c180c,0x65a1c311d45235810252f81844,0xe6998522d494040311d7881850,0xb735873250520c4102969018c0,0x72a92660403139046acb302105,0xe6912a58c46414e10309482114,0xe6a96940c4521cc1030a3c240c,0xb3390750c45235810252f82504,0xd730cb514894040311d7882510,0xe5b1a941cc520c410296902700]),
(0x630103091c47c00c469c31e,[0xa339a119444,0x6539a122443,0x1c0518a21a424],[0xd731484ac8101c651198080065,0xa5a187325ae28c4101170c006c,0xe6b16a4a0e629062081e540085,0xe6b16a4a0e628404189e58008d,0xe6b16a4a0e629062081e5c00c5,0xa49d862a16e68c82005e5c0445,0x62b0ea4a16e69062081e5c0485,0x629d0b53123104047358340541,0x62b104724eb50c410358680590,0x62b0ea4a16e68c82005e5c0845,0xa49d862a16e69062081e5c0885,0xd7114102d8849c651198080a05,0xa5b58e2a50730c4101170c0a0c,0xe6b16a4a0e628c82005e5c0c05,0x62a503130eb504047358340c11,0xe6b16a4a0e62840410de580c41,0xd731484aca620c4101c5d01160,0xd731484956430c4101c6241190,0x471d8b5250628c4103586811c0,0xb520e62b123104047358341841,0x4721862a4eb50c410358681890,0xd7154622d8848c4101c5d01a10,0x10288d72d8849c651198082405,0xe2b1aa5a50730c4101170c240c,0x6228ad72d8848c4101c5d02510]),
(0x66011800f83ff8070e39c00,[0x85700223b466,0xa46802343849],[0xd7292b41cc520c41030d381a00,0xe6a54b3150720c41030d382600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_27 : OK 14 L15.flatten (d14_1_27.map (fun x => x.1)) := bat_ok (by decide) d14_1_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_28 : List (ℕ × List ℕ × List ℕ) := [
(0x63010c085c0fc030163ade0,[],[0xd731484ac87184051198100059,0xe6b16a4a0e629062081e680061,0x512cc9430e4535c100cbd40063,0xa49d862a16320022735e5c0071,0xa4ad8e69d0530c82081e680091,0x94196511d8a239a100cbd40093,0x84a98d711633802511981000a5,0x62b0ea4ad0418402735e5c00b1,0x531d8950c8858022735e5c00d1,0xe6b0600a0eb218a24a9e5c00e1,0xa5992521dac4386100972c0458,0xa08531c6c5b9a2525e5c0461,0x62a081031671b9a2525e5c0491,0xe6b16a4a0e629062081e6c04a1,0x53112270d07629610358640548,0xe69c8008d4c5a5051198100581,0xb531a372126390a100972c05c0,0xe6b16a4a0e629062005e6c0851,0x62a081031671b9a24a9e5c0861,0xa08531c6c5b9a24a9e5c0891,0xb524c42a18d38dc100972c08a4,0xd710e102d8a1a1251198100a11,0x62a48e130e81ad410358640a24,0xa5b58e19cc94148100972c0a30,0xe69cc41a18b2a922081e680c01,0x511c8d731665250100cbd40c03,0xe6b0600a0eb218a2525e5c0c11,0x531d8950c88580226b9e5c0c21,0x62b0ea4ad04184026b9e5c0c41,0xa49d862a163200226b9e5c0c81,0xd731484aca41984101c5e01148,0x84a98d71563208c101c5e01184,0xb5306272507218a103586411c0,0x90ee6a86b621251198101841,0x2724853206c3ad410358641884,0x37358b525073148100972c18c0,0xd7148612d8a1a12101c5e01a04,0x94314e6906b2984101c5e02218,0xe6a98940c85588c101c5e02224,0xe1306a59c89418a10358642230,0xe1112629d83429610358642418,0x101c8d73163525051198102421,0xe1b1aa598e8490a100972c2430,0x6110ad731635250101c5e02508]),
(0x290f230086409c53c064c1e,[0x18542c0221c23],[0x629069509cb41d81034e840864,0x74184c5b92d5040520db300981,0x74188c5b92d50403115b200a60,0xb735071a4cc104042a93c00b01,0x849ccc5b94d08c45201acc0b20,0x74188c5b92d50403115b7c0b80,0x75a4c8209c32a9a1031dac0c44,0xc52dae49cc520c4102182c0c60,0xe6858b5250731483101e803010]),
(0x60c1030a1c87300cf800cde,[0xe04b5c12a846],[0x4198a10316851d22734f340055]),
(0x290f260926489843c0a0cf8,[],[0xe6b16a4a0e629061009e700068,0xb6b8e8531243144100d7900087,0xe5a9ac100e14990520dd6c0095,0xe6b16a4a0e61040520dd6c0185,0xe6b16a4a0e629062081e740195,0xc1916a100a149907735c880215,0x51a5063898b235c1029b6c0268,0x6125ae59d0a28d810114100287,0xc1916a100a149907735c940295,0xc424ed208c35a8a10392b40328,0xe42ccd209433b1210156740384,0xe6b16a4a0e629062081e7c0385,0xc424ed208c35a8a10392d80388,0xe4296d208e3494c10306e40394,0x76b88530d2a62c410217700468,0xb6b8e8531243144100d7740487,0xe6b16a4a0e629062081e840495,0xc3b509594ca20c410392d80834,0xc3b509594ca20c410392b40838,0x5418692398d3ac41029b6c0868,0x66b8492b1035a8e10114100887,0xe3350b3a54c20c410156740894,0xe5a9ac28ce449902081e7c0895,0xc5a8644a0a610407735c880981,0xc5a8644a0a610407735c940985,0xe5b50a498e520c410306e40994,0xe6b16a4a0e629061009e900a10,0x32182a121696940c3b8ca00a11,0x732169531cd2144100dd740a14,0x732169531cd20c41015dac0a18,0x96b94b614e620c41021bb40a24,0x54186c2392d59c41029bbc0a30,0x553066220e95b441039a980a48,0x51994c588ed22501039a980a60,0x952dae208e3618a1021bb40a88,0x5320692298b71c41035c900a90,0x3338e22296c41521035c4c0a94,0xe5a9ac28ce449901009e900b00,0x30a886681651250c3b8ca00b01,0x51a4c87098722d41035c900b04,0x51b10658927235c1029bbc0b08,0xb1a18a28927235c1019bc40b10,0x75a4c8209c353581015dac0b20,0x75a4c8209c55358100dd740b80,0x3388ce4256523141035c4c0b84,0xb3a1cd31125530610099500c48,0x7215ae6092b328610217701068,0xb3a1ae309255118100d7741087,0xe5a9ac28ce449902081e841185,0xb734e850d2c314810099501260,0xb299cd208e3531210213581448,0xb734a6524ec20c410213581460,0x742465611a65a8410390a82068,0xe5a9ac2984848c87005e742085,0xe6b16a4a0e629061009ea42087,0xe6b16a484a0120c7191d6c2095,0xe5a9ac118a848027191d6c2185,0x662c882b82d524e3100a242194,0xd1b0c4100e12a12b538f782441,0xe634ca194443a1610255502448,0xe6b16a4a0e629062081ea82481,0x2419a5629cb38029191e742485,0x4628e54392d58861018fac2494,0xe5a9ac28ce449902081ea83005,0xd3106c2a4e81040b538f783041,0xe3298d3ac48190a10255503060,0x269506385c062d49191e743085,0x43958a58d22435c1018fac3184,0xe6b16a4a0e629061009eac3400,0x950c862b8ed1040c5a17143401,0x46184b1b54e4a0e10154243404,0x46a8a732d0c70c4102519c3408,0x429daa709033316102519c3420,0x93154c5b8ed20c41021ba43440,0x412d8649d481b9a10154243480,0x629da972d8a20c410217f43484])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_28 : OK 14 L15.flatten (d14_1_28.map (fun x => x.1)) := bat_ok (by decide) d14_1_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_29 : List (ℕ × List ℕ × List ℕ) := [
(0x291b26090e429846c2c19a9,[],[0xc091493ad0e019a31156640015,0x9230ea4396d088c0195664002a,0xc091493ad0e019a31156300055,0x74a968719a2600640956640068,0xc1354e59d28290c008dd68006a,0x709128719ab02983114fc40071,0x93a88c08c02434cb7156300078,0xa625075b5c620c410156640085,0xd289cc525670190120dd680095,0x74a968719a16140410d6240115,0x9230ea4396d088c0195630012a,0x851dcb688c34840c2156640184,0xe6b16a4a0e61048500dd680185,0xc52424008663b9a85956300186,0x821dc96accc08940194fc4018a,0x75a12a608857040d30d6240194,0x75a4c8134ac5006e091e840195,0xd0996e428e90118510d6240215,0x8119275b94c291a008de84022a,0xd0996e428e90118510d6180255,0x74a968719a2600640956300268,0xa4ad8e6944638d01011d68026a,0x709128719ab02983114f9c0271,0xa0918b725a6014e31217ec0278,0xb3a1ae300255104960d6240285,0xc1916a100e1499c5435c980295,0x3110a76b98a499600a1e7c030a,0x5090e64a90e02da31306e00315,0xe424cd5a98238064094fc40328,0x284476b98a49963221d6c032a,0x96b168314e2700640a86340331,0x1390601314b434c9714f9c0338,0x161060134ce4a16a3956640380,0x93a88c100a1434cb70d6240381,0xe5a9ac200254984740de840382,0xb728e9410c16140d10dd680384,0xb3a5ca08c0c415a6111e840385,0x75a401199055344e611d680386,0x161060134ce4a16a3956300388,0x9094833296e03587121d6c038a,0x1698a01308971d4b40d6240390,0xe4296d10061494873306e00391,0x3610a9438c151c0b135c980394,0x1698a01308971d4b40d6180398,0x6288e84a96e0358120de840415,0x851dcb684c0488ac20d624042a,0x93a1ae3316a20c41014fc40445,0xe5a9ac28ce432441021e7c0451,0x1494e0131ae1ad44321d6c0455,0x44b0011984d52dc74156640460,0x44b0011984d52dc74156300461,0xa41d89214405982e68d6240462,0xa6392b399046802228dd680468,0x941d4b7002333582291e84046a,0xa4ad8e68480388a830de840470,0x50046922cca3b1c26a1d6c0471,0x952c2702066708ac691d680478,0xa625075b5c620c410156300485,0xb3a5ca609a50a0c0191d680495,0xe3350b3a54c104830156640811,0xb3a5ca609a54040620dd680815,0x75a12a604807086d315630082a,0x11818449d48139666956300831,0xe33509384805886c514fc40838,0xe6b16a4a0e62144100de840851,0x700569531cd19448311d680855,0x941d4b735843002228de840868,0xa6392b3802369902291d68086a,0xb099ca615a701069121e7c0870,0x920c25008ed3398b521d6c0871,0x11ca1490666a96c721d6c0878,0xb6b8e8531243144100d6240885,0x9230ea4396d104c500d6240891,0xb728e9408c50b1a0191e840895,0x1281a6721671254460d6240911,0x7081625118371526435c980915,0x1181445b98d119253a17ec092a,0x1281a6721671254460d6180931,0x1180e44392d12cca614f9c0938,0xd5b826008a44258750d6240984,0xc5a8644a0a6105c7035c980985,0xd5b826008a44258750d6180986,0x74a0240086a72d8d314f9c098a,0xe5b50a498e5104830306e00991,0x83a5ca68963304052306e00994,0xd2392c41967088a01a86340998,0x662dcd49d0450022194fc40a0a,0x6189cd59d0a031212156640a10,0x732169531cd2144100dd680a11,0x42892c520eb035c130d6240a14,0x5634c2424eb1b940091e840a15,0x3308202258a6a0ee5956300a18,0x519d8d72d46200224a1e7c0a28,0x2634070a4a37188a5a1d6c0a2a,0xd091cc525670190510de840a30,0x40ce14a96e33585111d680a31,0x459923280275344e621d6c0a38,0xb4a0e628c406102d7286340a45,0x16b8e942d4c31483100d4c0a46,0x662dcd49d0450022194f9c0a4a,0x6189cd59d0a031212156300a50,0x5419a2629cb19d20091d680a51,0x42892c520eb035c130d6180a54,0x9399cd62964280221a17ec0a58,0x67358b50c4049028394fc40a60,0x3081426196d225c7414f9c0a61,0x67358b50c4049028394f9c0a62,0x201d8d72d4608c854a1d6c0a68,0xb219ca609a7184092a1d6c0a70,0x729909535cb20c410306e00a85,0xb39928639a4280221a86340a86,0x350820220e9635cb314f9c0a8a,0x520820339ab61d0950d6240a90,0x5320692298b71c41035c980a91,0xb189cd52507014c12306e00a94,0x520820339ab61d0950d6180a98,0x6734620102c5a9283956640b00,0x5080826292732d0d70d6240b01,0x6734620102c5a9283956300b02,0x44b0a20182d52dc740d6240b04,0x3081626a9c821d253306e00b05,0x44b0a20182d52dc740d6180b06,0x1281a4629cb11d2640de840b08,0xb728861952161c0d121d6c0b0a,0x6090e84a96e0358510dd680b10,0x60dc15256769905111e840b11,0x62a02e008eb4b143235c980b14,0x8298030a4eb1394d611d680b18,0x3080c26adc8228ec4956300b20,0x5080826292732d0d70d6180b21,0x7115266b1cb191400a17ec0b22,0x448d66531cd29c41021d6c0b28,0x800ca6131ae0ad47491d680b30,0x75a4c8200255344e60dd680b80,0x1380ce424a31308b535c980b81,0x5689061840762d2e511d680b82,0xe5a8011b58549847411e840b84,0x38503308ad4b98b511d680b88,0xc2b4030a9cb11d26411e840b90,0xe3350b3a54c104830156300c11,0xd289cc5256730028191d680c15,0x851dcb684c0488ac20d6180c2a,0xe4b56c50480308672a17ec0c31,0xe33509384805886c514f9c0c38,0x93a1ae3316a20c41014f9c0c45,0x85a9270b5c660864280d4c0c46,0x5188c75a50c039a12286340c4a,0xa1896c339a901d01214fc40c50,0xe5a9ac100e1324a41a1d6c0c51,0xa1896c339a901d01214f9c0c54,0xc32c4a184046a0ee494f9c0c58,0xb3a1ae30c40510296156300c60,0xc52dae49cc520c410217ec0c61,0xa41d89214405982e68d6180c62,0xc5384d2a0c358409391d680c68,0xc1354e590c3395200a1d6c0c70,0xb6b8e8531243144100d6180c85,0xc2914b424e1135c3300d4c0c86,0xb4288c28c463b9a9080d4c0c8a,0x9230ea4396d104c500d6180c91,0x75984518404435c96286340c94,0x70a5485918570c4d300d4c0c98,0xb6b8e85312430022195664100a,0x20158d72d490a0e430dd68102a,0xa625075b5c62002228d624104a,0x872d4749182680a608d6241068,0x952d073144d70d81011e84106a,0xa41d89200235984e6956301085,0x4005074b5c61b162514fc41086,0x40052c520eb1b5c2315630108a,0xa6392b39902680a408de84110a,0x909d4b73582018a3411d68112a,0xa32d8e69ca3088804a1e7c1182,0xb3a5ca611a14140610de841184,0xb728e908c08614cd111d681185,0x1381251988b1394d621d6c1186,0x51a4013b44c229c65a1d6c118a,0xb6b8e85312430022195630120a,0xc1354e59d2128c06411d68122a,0xc52ca41186d405c7480d4c1245,0x6734432b08b0a149380d4c1246,0xa625075b5c62002228d618124a,0xb2310a3852e299a2180d4c1261,0x3080a23acc82312e6a86341262,0x872d4749182680a608d6181268,0xb3a1ae300255104960d6181285,0x96b8e8200233284b614f9c1286,0xc6b94b20023494463a17ec128a,0xc128cb6a5c8190e0094fc41302,0x7115664312d191c00a86341305,0xa5b062010273250d714f9c1306,0xc5384d3840558d26221d6c130a,0xd1982e4a0ea13165200d4c1321,0xc128cb6a5c8190e0094f9c1322,0xe424cd5a98238064094f9c1328,0xe42ccd100613b08a4956301380,0x93a88c100a1434cb70d6181381,0xe6b16a30c89104a7021d6c1382,0xd730a230d0051c2b491d681384,0xe5b12d314e2500640a17ec1388,0x6005cd59d0a2b12220d624140a,0x448d4c59c402b828335c98142a,0x441c011a84c4996e694f9c1445,0xc7350959cc520c410286341446,0xa6b928394c4580221b06e0144a,0x6734012904c5a92838d6241460,0x6734012904c5a92838d6181461,0xa4a1ae58c40390262b06e01462,0x252c07099c8624a41b5c981468,0x40056a635c919cc22a17ec1485,0x4005074b5c61b162514f9c1486,0x6005cd59d0a2b12220d618148a,0x872d474918168c061156302015,0xe3350b3a54c0888028d624202a,0x10c815316e2a5a73217ec2055,0xe42ccd094023b08a48d6242068,0xa12c8c195283b8c00b5c98206a,0x87248708c026b146594f9c2071,0xe42ccd094023b08a48d6182078,0x732169531cd1048500de842085,0xe6b16a484e012065311d682095,0x74a968719a16140410d6182115,0xe3350b3a54c0888028d618212a,0x3698a222d8a71d01480d4c2131,0x41156c51d091b826680d4c2138,0x851dcb688c34840c2156302184,0xe5a9ac118a848067091d682185,0xb229cc69927088a01a17ec2186,0x821dc96accc08940194f9c218a,0x200ce5321690b5847286342191,0x75a12a608857040d30d6182194,0xa62ce84b82d20cc5100d4c2198,0x720da5629cb104c9021e7c2405,0xb531a67212710483014fc42411,0xd730e2014295106b321d6c2415,0x6215274394d089601b06e0242a,0x26280309c885b926694f9c2431,0x629d0b4b58e104830286342438,0xd5b84618404425875156642440,0x114816b98a3256838de842441,0x304452258a6a0ee58d6242442,0x20443339ab61d095156302444,0x32a4c45b94c089a03a1d6c2445,0x304452258a6a0ee58d6182446,0xc52444284063b9a858d6242448,0x204435b9aa2a5063b06e0244a,0xd5b84618404425875156302450,0xa638cb22465680223a1d6c2451,0x5188c74b9ac029612217ec2454,0xc52444284063b9a858d6182458,0x952d0730480708ac68dd682460,0x149c60414c25b1aa711d682461,0x920d05305c0608ea5b5c982462,0xa4ac2e0306d388a8311e842468,0x2634c540061724ea591d682470,0xd4b9666094340407214fc42484,0x7081a2629cb290c91a1d6c2485,0x2044352d863b9a8494f9c2486,0x8624cb388a36840e228634248a,0xb531a67212710483014f9c2491,0xd4b9666094340407214f9c2494,0xe335213a90b19182280d4c2498,0xd1196e428e9191800956643002,0xd5992e410e160c0a114fc43005,0x10c816292732d0d7156303006,0x941d4b73582300a408dd68300a,0xc111493ad0e299a008d6243022,0x2695063ad2a605c3011e84302a,0x114c16adc8228ec48d6243042,0x10c813a50e519ac594f9c3045,0x114c16adc8228ec48d6183046,0x704475b144324682b5c98304a,0xe0918d4ad06014e31286343061,0xd12d4e41d26190a00b06e03062,0x931d4872da2280640b06e03068,0xc2354e59d28088c028de843082,0xd395cc519611a404121e7c3084,0x76882028d2462cce521d6c3085,0x3310a909c025b1aa721d6c3086,0x1181275b94c409a6291d68308a,0xd1196e428e9191800956303102,0xd5992e410e160c0a114f9c3105,0xd3258e5914138c051217ec3106,0x23158d72d49404e3011d68310a,0x97050753164688a6180d4c3121,0xc111493ad0e299a008d6183122,0x642ca7100614b88c6a86343128,0xb6994c1006171c89414fc43180,0xb6994c1006171c89414f9c3181,0xa32d8e69c40214234a1d6c3182,0xd389cc51964024612a1d6c3184,0x200d8a5b4ce0a124394f9c3188,0x200da6721670a5446156643400,0x2698030b08971d4b4156303401,0x8219275b94c089a028dd683402,0x40058d72d492a0e230de843404,0x652c64484a0708ec6a1d6c3405,0x3320203ad2a2b1c2691d683406,0x20158449d480b96668d6243408,0x11814e59d28608cd291e84340a,0x2610050b4ce4a16a38d6243420,0x2610050b4ce4a16a38d6183421,0xe418013ac4a291891b5c983422,0x200dab72149098e42b06e03428,0x849c86094025b1aa70dd683440,0x61146801c296a96c711d683441,0x36b02072d492a0e2311e843442,0x3080c82b44c3a9c9591d683444,0xe0050628d243a9825b5c983448,0xd1146c0382a32568391e843460,0x200da6721670a5446156303480,0x629da972d8a104830217ec3481,0x61a0456b98a02561391d683482,0x61914b73582480e50a1d6c3484,0x20158449d480b96668d6183488])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_29 : OK 14 L15.flatten (d14_1_29.map (fun x => x.1)) := bat_ok (by decide) d14_1_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_30 : List (ℕ × List ℕ × List ℕ) := [
(0x6181260c3c0fe0180039df8,[],[0x2430872ac6a32420734ac000a9,0x84a98d711651882031c65401a1,0xe6b16a491073144100de881a00,0xe6a989410625942031c6542089,0xe6b16a4a0c520c4101de8c2580,0xa31dac4a062080a45b83f82581]),
(0x32324cd202668fc0607b300,[0x224b1c6180a4,0x226250430065,0x490b1c6180a4,0x414b06432005,0x1820a50430065,0x122604c51b804,0x4c004642a506,0xc54b98101c4a,0x49004a6231c3,0x83621215b440],[0xb734ca49d8520c410218e000c3,0x541924731a758c41029b7408d0,0xc5a889414c311dc1035c8c0b04,0x5530c441d2b68c41039a5c0c90,0x5321245316770c41035c8c0d10,0x97356c31d0520c41029e780f00,0xe6b16a4a0e520c41019f142083,0xb314e9731a100c44429bb020c1,0x74a0866154312da1039a5c2304,0x7625466adc3114810218e03003,0xc6b9272acc310404429bb03081,0xc6b8893150311d61029b743104]),
(0x231cfe19c78e00000001df8,[0x1093a8a618081,0x95206131c45],[]),
(0x284f230906608c43c0e0c1e,[],[0x918904331c5684075a9cd80191,0xa735075a4cc28c410113500700,0xb6b98829c8648c410296580893,0x114816b98a1992b41de840895,0x431d854396d48403129658089c,0xe2b1062092369d61029cd80a14,0x96b94b614e620c41021bc00a30,0x73154c5b92d20403121bc01190,0xb734a6524ec20c410213501430,0xe6b16a4a0e609483101e942440]),
(0x6180e020e700601c1ee3cc0,[0x417006b53489,0x3588a4729a1],[]),
(0x6180e020b70060161aaba01,[0x41590a3729a0,0x8558443029ae],[0x941c2052ccc7344520c45c1809]),
(0x6180e020b70060151caba09,[0x6058825229ae,0x2710a353569,0xa00b9ab4086a,0x1602b5c209066,0x1c01296548464],[0x5320ea4b96d2058218175800b1,0x7520a66adc910d84081758014a,0xb725ac41c83004c22a807c0a05,0x1019cd3a98b4a043290e3c0a09,0xb725ac3a064114c00a807c0a0c,0x1019cd5156c20c4941d4ec0a81,0x4199282b14b7344101d4ec0b08,0x21a0814adcd3a9853017581460,0xd6256e20d07004c22a807c1805,0xe6982062cea4a043290e3c1809,0xd6256e190e8114c00a807c180c,0xe698205b14520c4941d4ec1821,0x94188352cac7344101d4ec1848,0x9418655a9870804e690e3c1a01,0x3299283b14b73441010e3c1a08,0x40a0437352b3a9853017582380]),
(0x6180e0207f00600f387f0c0,[0x64139ab51420,0x6412d4e69420,0x60584a4129ae,0x411b9ab50088,0x221ad4e68086,0x83139aa59420,0x4102d4430dcd],[0xe6b16a4a0e609483101e9800a3,0xe6a90762cc5190410253180524,0x10398b41cc5189444b495c0a05,0x311d494356c710c10150f40a14,0xc5b82031507189444b495c1805,0xa49c625b10d710c10150f41814,0x83a9cd3158b1904102531820c4,0x952cc4434ec70c41014dc42450,0x622d2a3b10d70c41014dc42510]),
(0x284f270906408c43c0e4c1e,[0x10b2806413981,0xac580221a904,0x105580640a582,0x1002ad240b862,0x16c2802219d04,0xc594e222823],[0xd42d2e128e6604032155500191,0xe6b16a4a0e628c41011eb00310,0x54244670d845840a3b5e000311,0xc20c4e324a85a8e1035e000314,0xc6b8893956650c41021bb00330,0xc3b509594ca20c410392b0082c,0x5418692398d11d61029b780864,0x73292272da860c810155500a14,0x44184c2b92d19d61029b780a24,0x952c8661dc568c410217f80a30,0xa215ae6092b4186101cc240a44,0xe3298d3ac4848c810155500c44,0xc52dae49cc520c410217f80c60,0x65150b4b587204031392b01083,0x96b84561888184075a9b781181,0xe29c8c32d2a684031217f81190,0xb314874b98d50403121bb01310,0xb734a6524ec20c410213501430,0x9589ac715444040619cc242181,0x96b0a77214658c41011eb02440,0xe4256c28cc41040a3b5e002441,0x620d65625c8128e1035e002444,0x76b94b6152620c41021bb02460,0x242d876a9c6484032155502481,0xc6b864498a8104075a9b783081,0x93154c5b8ed20403121bb03440,0x629da972d8a204031217f83480]),
(0x6180e0209d08601730be038,[0x22194cd52c0e,0x411b8c02ad0a,0xa00b9ab51043,0x30a8c873045,0x22039a552c68,0x4170d654340a],[0xe3ad2d30d88215410082840530,0xe6b16a4a0e629061009eb808a4,0xe42c4d28d87219410248740a14,0xe6b02b5250731483101ec00a84,0x8394c950dae62c810092c41418,0xb3a983411a62a5c10088481460,0x958ce22b94d620c10104781814,0xe6b16a4a0e629061009ee01824,0x83a9cd3158b20c410253dc20c4,0x6495076b94362c810092c82218,0xb488e46a9c5620610199642418]),
(0x6180e020b61060151cb3601,[0x202b9a34116a],[0x41a909594cc0804e69d37004c1,0xe6a9075b0c51248118131808c1,0x101865628eb4a04e690ffc0a09,0x1019286154b20c4e69d3700a81,0x2206b51d81288ce6a5df0100d,0x941ca35a8cc0804e690ffc1441,0x9418415a8ec2806e6910dc1811,0x501c22628cb4a06e6910dc2049]),
(0x6180e020b61060151caba09,[0x16500443335c8,0x602b9a20916a,0x1c01296522069,0xa102d4e6a066],[0x102909599832904e69cbf00232,0xe69ca45b0ca104690212340322,0xe42d2d094ec028643081d004c4,0xe6a9075b0c520c4102549404e0,0xd3a56e1190c0900a28c0ec0524,0x51292138d0402ccc7341540542,0xe6b16a424c710ca1201eb808a1,0x11240519c885b8cd62823c0a05,0xb0c7588832a1cd4a99400a09,0x11240538d046b0cb7281800a0c,0xe6b16a4a0e629062081ebc0a81,0x4198e82b14b734410254ec0b80,0x2286b42581288cd71ddf4100d,0x459443705aa41d864812cc100e,0x4594434858601d486b85cc104a,0xd728a041d69188860b1d801442,0xa3256119cac1388d40087c1460,0x588292394d2a18730c2141805,0x13b062300a922d4d4388241809,0x22a401410e36b0cb728190180c,0x9098686b967111855017242380,0x269001539251998742da742502,0xc7292b3a064004c51340f82580]),
(0x6060e021370038464bc01a9,[0x166035c320445,0x371cc253561,0x271ccb4346a,0x16d018e320445],[0xe6b16a4a0e629062081eb4008a,0x10288332d282b04e69d4940131,0x94188352c202b04e69d4941811,0x94184152ca03b06e69106c1841,0x50284132d283b06e69106c2121]),
(0x60c0b0207d8033f31863300,[0x22281ab38cc8],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_30 : OK 14 L15.flatten (d14_1_30.map (fun x => x.1)) := bat_ok (by decide) d14_1_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_31 : List (ℕ × List ℕ × List ℕ) := [
(0x6060e021370038454dc05a9,[0x60708273354b,0xe0704434356a,0xb698e223865],[0x432c0a385a9615c31201d000cc,0xb498646a8472b9880819a0012a,0x42984b09c03435c962924c0134,0x3131a93940a585c43201d0048c,0xe6b16a4a0e629062081ec40491,0xe6a80762d28314441854c80498,0xe6b16a4a0e629062081ec804c8,0xe6b16a4a0e629061101ecc0891,0x4199286140752c4e6854c808c8,0x10288332d286144d3b9494090a,0x230403428ec2a56d711afc0a42,0xe6b16a4a0e629062081ed00b02,0x9620030b44b31dc42a924c0b04,0xe6b16a4a0e629062081ed41411,0xe6b16a4a0e629062081ed8180a,0xe6b16a4a0e629062081edc1811,0x1114e64916a6206e681ecc1818,0x2094e64916a6206e681ed41841,0xc5b928290c310547035e1c1842,0x2094e64916a6206e681ec41848,0x2094e64916a6206e681ed82091,0xe00883685063a8a95b1dfc2122,0x2094e64916a6206e681ed02130,0xd3b1283148352c410394942190,0x959d066a883104ae031dfc2302,0x8094476b8643298b4819a02380,0x7008c3285287114c5b5e1c2411,0xd714ec424030a962311afc2430]),
(0x60309c261c608cfc0000cde,[0x83ac22235c3,0xe02a14e204c3],[0x92ad066288101dc3135c5c24c4,0x832d256114770403135c5c24d0]),
(0x6180e020bf00601730be038,[0x620ad4e680a6,0x62094cd7016a,0x430950e6814b,0x62584062a1ae,0x627040859945,0x23138c052165],[0xa198e4638a942c41034fdc0530,0x7219432a58e42c41034fdc20d0,0xd51d0362cc44b841015a0c2418]),
(0x60c0e0226700700f981bfc0,[0x64139ab51c20,0x3139a451d61,0x22201ca5a06d,0x411b9a450168,0x22700644356a,0x640b9ab51c02,0x83004eb139aa,0x6412d4e01c2d],[0x10288332d05609c93b54940095,0xe6b16a4a0e3118a1011ee40b04,0x6720ed5316520c41025e401803,0xb524e62904c40dc1035ecc1814,0xd3b1283146b504041395102091,0xa5984362087495c1035eb82094,0x7219497158102d031355042144,0x959d066a883115c1031dd02304,0xe0b58b5250731483101f042380,0xe6a8a462d061840249cbfc2411,0xb219474958870c410359082450,0xe6b16a4a0e628c41011f0c2490]),
(0x6180e020e606601c1ee3cc0,[0x22500644b5cc,0x3710225b545,0xa1398922023,0xe2296512061],[0xe524c55b10d38c41010a30012c,0xd718624a0aa22ce1031a840234,0xe69ca462cca48c41020e5802b0,0xe69ca45b0ca10d210212480324,0xd4a0a412cec33861028a2c0524,0x41b9a9395066040b1289ac0541,0xa1b5c8218a762c410254480544,0xe6a9285b0c720c4101537c08b0,0x5489c66a88b61d0100d6cc0a14,0x7524625b50e230a10197400a24,0xb498e4534ae4304100d99c0a84,0xe6b0ea424a620c4102deec0a90,0x521d0d3298b484031394c40b80,0xe69ca262cca48403410e6c1441,0xb610e2315a34a901039d241444,0xc5b8e220cc54a141035d141814,0x222d033b8cd4b0a10297241824,0xe6b16a4a0e628c41011ef01830,0xd3b1283154b20c4103934821c0,0xa218e92b50b60c41039b882290,0xe0b58b5250731483101ef42380,0x84a8a33b0cb70402690df82441,0x831d8a189ab21521039b042444,0xc51d065b4a448c41039b742490,0xe6b16a4a0e628c41011efc24c0,0x51a90932cec70402690dfc2501,0x512d4c70ce4424c1035a842504,0xa21ca65b10d70c41024e942580]),
(0x6060e021360238464bc01a9,[0xb308a4721a3,0x65b5c320445,0xe0139a350568,0x23b9ab4186a,0x160688a41a0c7,0x1a0598e328444,0x1c03882359948],[0x3131a93940a5848e4181d0012c,0xe6b16a4a0e629062081ee80131,0xe6a8a462d2831c4100cbe4020e,0x84a82061dae590a2198bf0022a,0xe6a8a462d2831c62004d84028a,0x21dcb615414984d40c520030c,0x219dcb601464942d4107980328,0xb498e4534432b98808199c048a,0x962163685ca31c042892540494,0xe6a9075b020314441a54c80498,0xe6b0ca4240b2906209dec804d0,0x1018e82b06952c4e69137008d0,0xa0b1cb394044984d40c5200a0c,0x731068504456b9895809001025,0xe6b16a4a0e629062081ef81031,0x40b569501cc38ca8309dc41045,0xd7302051d09590a2198bf0120a,0x49cab1b8c80a984689b001450,0x51da9614625848e4181d0180c,0x73256a621cd29062081ee81811,0xe6b16a4a0e629062081f081841,0xa331cb380434942d4107981a08,0xe629696808138ca8309dc42025,0x711009195016994b639d182051,0x73256a621cd29062081f082121,0x3494e83302052c4e6913702190,0x640cab3b8090a984689b002430,0x5a0ca625cd2906209dec82490]),
(0x6060e0211e0838434fa00f8,[0x65b5c220c25,0x22039ab518e3,0x22039a63ac6a,0x41039ab19cca,0x22039a638d6a,0x160335c121c45],[0xe6b16a4a0e629003105ec80129,0xe6b16a4a02731483101eec0134,0xe6a8a462d2831c03104c440229,0xe6a9035b045399210103f00328,0xe6b0ca4240b214e3105ec80491,0xe6b0ea4248b29823101eec04c8,0xe6a9045b00539923104c440611,0xe6a8a362d2831c410103f00690,0x40b40c12cca19d054b9b180a05,0x40b54c5890038cc54b9b180a41,0xc6b84b2146a324e1021df81034,0xc6b94b290e249861021df81448,0xc5b8011904729928535d501805,0xe6b16a4a0e629061009f101814,0x13a56a621cd31483101f0c1818,0xc5b8e120d2031448535d501841,0xe6b0ca4246b214e1009f101848,0xe6984562d233a901010da41a04,0xe698655b10251d21010da41a40,0xc51ca66ac4819121039b582124,0xe118655b10451d21034df821a0,0x9194c8235823ad41039b7822c0,0x9194486914659d81039b782304,0x509d4b321c4625a3101efc2380,0xc51d065b52229061039b8c24a0,0xc51d065b52520c41039b5824c0,0xc51c466ac6821521039b8c2520,0xe1188562d233a901034df82580]),
(0x6180e020bf006417309e038,[0x411950e5a80d,0x62584062a1ae,0x222b9ab4006a,0x625840e6a0a6,0x620ad00299cd,0xb1b5c539046,0x41700a353568,0x41181c53296d],[0xe6b16a424a4188c101decc00e4,0xb725ac3a064115410180940134,0x4131a9321637154101c2840530,0x4199282b14b134ee0054ec08a1,0x8394c950dae62c810088e41418,0xd6256e20d07308012a82241811,0xe6b16a4a0e629061009f2420c4,0xc7284b41ca430d210343542184,0x919888734eb628a10098a42380,0x7119a928d6a43981011a342418,0xd714ec4a04a59861011af82444,0xe6b16a4a0e629061009f3c2448,0xc7284b41ca430d210344782504,0xe6b16a4a0e629061009f402508]),
(0x6301c00179862f335980300,[0x22235c639460,0xc01856e69482,0x64700264b44b,0x647002259cc9,0x22235c619407,0x41181a772086],[0x7520cb6a5cc28c41011748014c,0xa1b10b394443040e6a48d40261,0xe6b16a4a0e628c41011f181430,0xd629c522507188c102c2301824,0xd629c42a12730c4102c2c81830,0x21b087499056b94102deb81844,0x17358b5250731483101f1c18c0,0xd4316628d2a208e10392ac1c04,0x8694ec4986a58404138a282211])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_31 : OK 14 L15.flatten (d14_1_31.map (fun x => x.1)) := bat_ok (by decide) d14_1_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_32 : List (ℕ × List ℕ × List ℕ) := [
(0x618061209f006413309e138,[0x60419c14ac47,0x22038c352d05,0x2202d036b8c5],[0x95a8c72886d621c101031400d0,0x63a92b1b4a2621c10103140130,0xe6b1615250731483101f000464,0xb725ac41c83308012a82600815,0xd728a262029310e058ddf40a81,0xe6b02b5250731483101f180b80,0x8394c950dae62c810091741418,0x8394c2511ae62c610252e01460,0x5129ae0a588310e058ddf41821,0x15b1cd41d4931483101f181860,0xe6b128398a4184025a9ab81a01,0xb0b1cd41d4931483101f002184,0x6495076b94362c810091742218,0x6115076b94462c610252e02380,0xe6b16a4a0e629061009f202418]),
(0x60c0e0207f00334c1f9b300,[0x415b5c428066,0x162684832b806,0x2202c642b5c6,0x4b0b5c430065,0x1ab0806429c46,0x415b5c301486],[0x43950e5998d48c410298f01450,0x3234472b906531610259a01814,0x34298b6a5c731481009f041830,0xc5b928290c3128e1035e381844,0xe6b16a4a0e628c41011f341850,0xc6a44b71141018e8194e802085,0xe6b16a4a0e520c41019f502103,0xe231283996310405535ba82181,0xb29d28619c3104046a9ba82301,0xe6a8c562d2720c41020bf82450,0xb525cd618e310405221b5c2481,0xe2194b3a0ac48c41035efc2490,0xb525cd618e520c41021b5424c0]),
(0x6180e0207e20600f387f0c0,[0x4122d4e6a060,0x415910e6a803,0x221ad4e6a086,0x64708a05b541,0x221b9a450168,0x83139a051561],[0x2231c72a4c35a9a10212ac0544,0x40b54c588e331520439b140a05,0xd524e660d0b71481009a2c101c,0xd728a241d69190c1031dc01444,0xe6b1615250731483101f281460,0x263801290e61a5685354741805,0xe6b16a4a0e628404189f301821,0xe6a56a290cc10ce1021af82444,0x47154d3312838c4102df0c24c0,0x5120ea70d2462cc10357e02504,0xa21ca65b10d70c41024e702580]),
(0x600ce021a700275471180f8,[0x6b335c511c01,0x16d30c8509c02,0x163698e50b802],[0xe6b16a424a4304e3101ee40087,0x962003685ca2096639524c0095,0xe6b16a4244019cc5205ed000c5,0xe6b16a4a02731483101ee40123,0xe6b16a4a0e618805205ed00129,0x9620030b44b2394639524c0131,0x13a56a621cd31483101ee41803,0x73256a621cd18805205ed01809,0x2584034352c2394639524c1811,0x73256a430401b9a5205ed01841,0xc5b928290c351c41035e3c1848,0x20216a625cd19cc5205ed02085,0x619528238e253161035e3c20c4,0x20216a4b0e61b9a5205ed02121,0x6195287118b51c41035e3c2128]),
(0x6301c00179862f1c58e40c0,[0x41335271a004,0x22699071a404,0x60239a1288cb,0x64039a159845,0x26008644b5c7,0x22035c441867,0x22019072352e],[0x1018ac51d69409c3234ffc0245,0x8714ec599aa48c41010dac024c,0xb0eb11065439a65259400285,0xa3a5886904b714c100d7e00464,0xe69cac5994920c41020e5c0560,0xe69cab619431112102122c0644,0x952d861348828ce10391680c24,0xe699683b0a311141025aac0c44,0xe6b16a1a50731481009f38101c,0x5221c71ad82699410259901094,0x352ccc11d042b9a1024a381824,0x27156c3a46a311a102087c1844,0xe69c89430cb28c41029f481860,0x3321674b14e69481009f2818c0,0xc6a56470861518e8014cb82205,0x9198aa59d8e68402220e6c2301,0xd431273296520c4103937c2380,0x92190569d6c50c41039a6c2520]),
(0x6300c0e16620c02c58e40de,[0x414810772d8a,0x41381895a906],[0xe6b16a4a0e629061009f2c0144,0x2206b53025119c74b5df00145,0x76a0a62254e60c4102cb9c014c,0x2286b43025119a93b9df40185,0x459443735483b0c10252cc0194,0xd71862594e4621210297e00264,0xe6a0c561d63111410252580344,0x831d2b1b544095c2031dc40485,0x311ca65a18e691410252580544,0x95906273547330a10208740584,0x5131630a900219a93b9df40845,0x2206b53025119a93b9df00885,0xd524e66216171483101a2c0990,0x40b56951c68315c2031dc40a05,0x71b8492988c5a141035dc00a14,0x41354c59c6831521039af80a24,0x733443511c95b0a10208740a44,0xe6b02b5250731483101f380b10,0xc6b94b2a4c720c41021dd01460,0xc59922238a71a141035dc01484,0x7325614314e69483101f3814c0,0xc5b8e2218a91a141035d3c1824,0x83b462515c45b0c10252cc1844,0x67352a61d0458403115a401860,0xe6b16a4a0e628c41011f5c1890,0x1720c75a58d51483101a2c18c0,0x9198472b88c5a141035d3c2094,0x459d494358670403115a402190,0x72256a338ac68c41021dd02310,0x831d8a1b56411521039af82484,0x4614433996d721210297e02504]),
(0x6180e060b61060161caba09,[0x558443329c8,0xa0b98929103,0x100484e672d8a,0x12b8c81a56a,0x1c00a963408a9],[0x131dcc424ab0344450dd4c0125,0x4594434858601d487345cc014a,0x4594434818609d4873482401c2,0x521dcd305601a849430cc80232,0x3604c45356201d287141d00322,0x20954b2218973467019f0804c2,0xe69c2062cca4a0652090e804e0,0x25940148d8621d487349c00542,0xe42d2d094ec0284430c1400825,0xe6b16a4a0e629062081f4c0a05,0x71380928cc462d480b5d800a0c,0x52202e38d6c134ca4819900b08,0xc6b94b2912638c41021dd41430,0x59c49191aa095864389901805,0xe6b16a4a0e629062081f6c180c,0x4314433818b6a5c15206201814,0x819c20311c51312b6a94741821,0xd61c2019128115665381901824,0xe6b16a4a0e62904100df581830,0x5121a93816a730261905bc204a,0xb23065320e973441029f582148,0x141c0952ccc734652090fc21c0,0x71a56a311c563441021dfc2308,0xe6a56a290cc10467021b082442,0x249420311c362d0a69dd5024c0,0x5309ae00cec5a889405a742502]),
(0x6180e1203e106013169bf00,[0x1ca1802241489,0x37110909d42,0x6e5002242c89,0x1c050ca24ac28],[0x20b980490c55b5433a1dc4004d,0xe6b16a4a0e629062081f440121,0xa618e4708a94346102ce180123,0x9418415a8ec280837350dc0125,0x209d20628cb220a37352340131,0xe6b16a4a0e609483101f48014c,0x9431a75a8c51386101151001c4,0x5229cd30d8049d0112cbe40225,0x1525801b8445b506394cc80231,0x941ca45a8cc100237350dc0321,0x1509681b92463406394cc80425,0x409d00589a3519854b9b0c0445,0xe6b16a4a0e628483101ef004b0,0xe690624258531d4102df1004c4,0xe694625b146424e10113c404e0,0x209885628eb4a0037352340521,0xe6a9075b0a61a4410113c408b0,0xe6b16a4a0e629062005f4408c1,0xe6b16a4a0e619441011f300948,0x20996a491c5634033a1dc40a09,0x40b54c588e3418054b9b0c0a11,0xe6b0ca4248519c4102df100a90,0xe69c244a18659543101f480b08,0x9418435a9856b8e10115100b80,0x67352a60ce822ca1009a40100b,0xe6b16a4a0e629062081f581049,0xe69ca34a18659142081f581809,0x5229cd30d8b49d02080be42029,0x5229cd30d8b49d01008bec2128,0x9194c8234eb62841039b682290,0x919d82234ab32901039b682484,0x5229cd30d8b4890101cc1c2490])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_32 : OK 14 L15.flatten (d14_1_32.map (fun x => x.1)) := bat_ok (by decide) d14_1_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_33 : List (ℕ × List ℕ × List ℕ) := [
(0x61806120bf006413309e038,[0x417006b418aa,0x60419c24ac27,0x2202d032b8cd,0x16010da629c2e,0x22038c352d05,0x1c010d485a425],[0x43950d3398952c6100930800d4,0x869487624ce52c610093080134,0x419d2e3098b2a901034170044c,0xb531c331528391a10096c00464,0xb725ac41c83308012a82600815,0x3299283b14b1348e004e3c08a1,0xd4308b2992051dc110c8240a81,0x8394c950dae62c810088781418,0x25a98d2910730d210383541460,0x45b1a8480a651dc110c8241821,0x3619056b8413ac804a84e01a01,0x971c8362cc22a901034170210c,0xe1b16a4a0c5391a10096c02184,0x6495076b94362c810088782218,0xc6a84b41ca430d210383542380,0xb4a0626b0e523941019a382418,0xb729ac41c83308050a42602c01,0x741126734ab628610082b42c08]),
(0x6180e120be10601316bae20,[0xa302d42305c8,0x1ca18022490a8,0x16518022435c6,0x222b9a01916a,0x22714805b543,0x6e2a96102448,0x41700ab2346a,0xa3581c132848,0xa372d4101848,0x1c30296149448,0x22281ca6906b],[0xe6b16a4a0e629062081f540125,0x13b062300a922dca6a08240145,0x72887430411ada5325d540445,0x20954b2212c39803735ee804c1,0x4594434818609dca6a08240825,0x3588e40b148039a5325d540a05,0x40b54c588e3418054b9b080a11,0x73256a620a410403735ee80a81,0xe6b16a4a0a438c41019f100a90,0xe6b16a4850731483101f5c100b,0xc6b94b2912638c41021e101430,0x4314433818b6a5417209441811,0xd4b062580a7219417209442049,0x71a56a311c563441021e102308,0x831d8a189ab204054b9b082441,0x71954b2218973441019f1024c0]),
(0x6030e4219f002c4347e001e,[],[0x94184152ca021d8373506c0095,0xe6b16a4a0e609483101f601840,0xe6b16a4a0e628c41011f642130,0xb1114748d862a1a10396a42434,0xb525cd618e520c41021b502490]),
(0x6060e1213f00384347a00f8,[0x22039ab198ea,0x415806e6a8c7,0x22701663b46a,0x4102d4e69c66,0xb118ed71023,0xe08cea3204b,0x41581c36a8c7],[0x7314416216049143735ec40095,0x20b0a43a54b32003735ebc00c9,0x2094e64916a62003735ec40129,0xe6b16a4a02731483101f680134,0x26a8ab31c64431c1025e300434,0xe6b16a4a0e629061009f700494,0xe6b0ca4246b2144101df1004c8,0x41b5063a92b10405731dd40a41,0xe6b16a4a0e131483101f340ac0,0x73256a4304029023735ed00b01,0x3218ab51dcd62041025e001448,0xb524e62904143003735ed01811,0x833483105203a965731dd41841,0xb531cd314e44a023101f341848,0xe6b1283996520c41029ba01a40,0x6531cd214624256101df1020c8,0x55a84d4306e31c81025e302124,0xb531cd290e34a0c1009f702128,0x559864621c251da1025e0022c0,0xe6a8ab31c6462041025de42428,0xe6a8a462d2830c4101cc142448,0x55a9cd6206231c81025de42484,0x5229cd30d2262d0101cc1424c0]),
(0x2f01f1984e08c4f8600cc0,[0x1820ace47006d,0x4c5846471c0d,0x413b14e23403,0x223818372c8a,0x416380d3a963],[0xe6b16a4a0e628404189f740251,0x2691c72990c584035251e81811,0xe6b16a4a0e520c41019f881c80,0x2691c72990c4840a1ad1e82411,0x33b84c6a968490a10185a82414,0xd730ea5a12628c41011f902510,0xd728c8390ac58c410259802850,0xe6b16a4a0e520c41019f943500]),
(0x6301c00179982f1f469c000,[0x83698a103847,0x832b5c201828,0x223116e69403,0x22218ae6ac60,0x221b9a502c86],[0x94184a59d8e684032910781811]),
(0x6190e0209f086013309e138,[0x664018713521,0x1033012c0a8e2,0x103301890a8e2,0xc3400ec13521],[0x43950d3398952c610088f400d0,0x95a9842b84331da10201b400d4,0x869487624ce52c610088f40130,0xc2292b10cae31da10201b40134,0x562864135693b901019e4c04e0,0xb488e46a9c5620c100d9640548,0x9431a752cc520c410393bc0560,0xc2292b10cae41da10181b408d0,0x95a9842b84341da10181b40930,0xd51d0362cc44b8a2081a0c0948,0xb725ac41c83308012a820c0a11,0xb725ac3a064314410282b00a14,0x7119a928d6a43881031a340b08,0xe6b16a4a0e62904100df201218,0x43950d3098952c610388801448,0x5419233adcd628810098cc1460,0xd6256e20d07308012a820c1811,0xd6256e190e8314410282b01814,0xd498e25a8a343881031a341848,0x819d6d311c24b0a10294701a04,0xb4a0626b0e5238c1029a381a08,0x720969715aa620c100d9642148,0x3228ac5a44d3b901019e4c21a0,0xd3b1283154b20c410393bc21c0,0x869487624c252c610388802308,0x9198a8734eb628810098cc2380,0x95a98e2910730c4103435c2460,0x7428c22b9a362c810251f024c0,0x6128e868cae62c810251f02520,0xc7292b41ca430c4103435c2580]),
(0x26c16d8c4b08763c025020,[0x6b4312d13801,0x226010339566,0x163021cd12581,0x10008c856244b],[0xe6b16a4a0e131483101f780194,0xe6b16a4a0e331441011f740198,0xe6b16a4a0e629061009f7c0588,0x62886b61c8d429210388f40a90,0xb2a80c339070a5a41885a01029,0x6139ac5a9213a0032145d81089,0x912cad5398331c81020a6410a8,0xb2a84c339071a5a10108601228,0x9389051a8cc6ac8103826c1428,0xa238626a5853a0c102d2581a80,0x55a806621cd484e41886202015,0x71a8854896d619010382ac2054,0x55a846621cd48ce10108982114,0x651047625ae58d010147882310,0x62b84c5a869221a101d2982814,0x52384c5a86941da10199442844,0x71206569189599410391e82850,0x83b06d7088b3292101598c2860]),
(0x6090e0209f08601330be038,[0x4100d6d414ca,0xa40dc261429,0x640cec0b522],[0x869487624ce52c6100888c0134,0x95a98e2910230da101c490021c,0xd488ca1acec2390101499c04e0,0xe6a90762cc520c410253dc0524,0x86954c4886e59cc10102b80a14,0xb725ac3a0643144102826c0a18,0xe6b16a4a0e62904100df3c0b08,0x8394c9511ae62c4100d1f0101c,0x8394c950dae62c810092a81418,0x25a98e2910730da1024478180c,0xd620ca2904958ce10385181814,0xd6256e190e8314410282ac1818,0x17358b5250731483101f801824,0xb531cd399282904100df401848,0x23950d30d8952dc1010a281860,0xd3b1283154b20c410393d821c0,0x869487624c252c6103882c2308,0xa0b587719042a5631018c02380,0xb4b98a694e4418610088a82448,0x95a98e2910730c410343602460,0xb4b98a68ce2418a101062824c0]),
(0x4f02f25821ecfc00180cc0,[0x2221d2c43460,0x22231074b860,0xe2604047206d,0x18209d236808e],[0xd714c71206c4840a22d2201051,0xe68ce6408ac4840a22d2202811]),
(0x5b03b33021e9c90061c0c0,[0x224b14d1b804,0x646012141845,0x22025cd1a984,0x41625cd18144,0x12008d4621c4c,0x2900864530cd,0x83499813a040],[0xd7312a3a0c520c4102df780360,0xd2916a49988384031392d40d20,0xc32da7725424148100c5a81054,0xc4a0e620dcd128a102c99c1144,0xe6b16a4a0e628c41011f841150,0xc32da77254440c410148681450,0xc1ada772142490a10185d41814,0x53396c2292868c4101d9601910,0xa139a9599883840520ca6420a1,0x75150c4b48b70c410187f82620,0x7431ae3254359481009bd83810])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_33 : OK 14 L15.flatten (d14_1_33.map (fun x => x.1)) := bat_ok (by decide) d14_1_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_34 : List (ℕ × List ℕ × List ℕ) := [
(0x6300c3211e1823135efc000,[0x642b98a0a402,0x1c301022514c9,0x1114c45b86d,0x41339ab21403,0x22718a35b480],[0x21a0895b9a75040c2997580291,0x52292659d8e6840312137c0690,0x94184a59d8e684032910b41811,0x84a8866156e6840311d3482290,0x84a8a76196e68403110d982490,0x6229275a18e68403114da82610]),
(0x5b03b26821e9f90001cc00,[0x222012c2b468,0x830812c41845,0xc0a5cd22843,0x100214c70ac62,0x120230e612861,0x5121ae1ac24,0x41180a863889,0x830810561c49,0x221818943485],[0xb2b586721233840a1108441051,0xb33587725424148100c5641054,0x2524ec434cb7040520c5641141,0x34a0cc3b4ab728410108441144,0xc594c7511ae40403125bc81150,0xa139876a1664840520c56420a1,0x91b98669d654284101084420a4,0x559ccc438696840a1108442821,0x65a0ec4b84a6948100c5642824,0xd728c72a18b20c41025bc828a0]),
(0x26c15d8c4b08763c005020,[0x411a0e55900c,0x18032ce168c4e,0x2240c8561c0b,0x2201d0530c8c,0x416010339566,0x4101d0331584],[0xe6b16a4a0e131483101f8c0194,0xd111453a0ce6256100d1e80254,0xe6b02b5250731483101f900258,0xb2a84c339071a4810348600268,0xd728a638903625610112200314,0x62b9ac5a84341c810248e80584,0xa40c8b104a7331c04b452c1029,0x6139ac5a9213a0032145c41089,0xa3906b2a448331c103452810a8,0xa419cc4b4642ace100993c1580,0xb2a9ac339071a4810093041890,0xb288e66248d1b9010293081a80,0xb311ac2b9021a54101d2841c80,0x51b5c74896a620c10100f42054,0x5539a758923620c10105282114,0x7135cc51163424c10145642244,0xb311ac289033a5410388702250,0xe6b16a4a0e629061009fb82844,0xe6b16a4a0e628483101fbc2c04]),
(0x26c15d8c4b08767c006020,[0x18312ce643820,0x4160c07414cb,0xcc02ce270c2d,0x6c589c609c08,0x411a0e56100b,0x2238c8562006,0x411a0e02918b],[0xa311cc3b5221aca10207880590,0xe38d2d4314522c410199a81888,0xb311ac2b9023a54100ca282054,0x659045621cd49c610288a02114,0xb289ac3390720d410252ac2414]),
(0x2f00fd984668c4f8780000,[0x41200a63a86c,0x6460022598e8,0xe00b14e1b444,0x18021d0b13461,0x22380645198e,0x222018733865,0x64100ec32c25],[0x548ce6620020a88d72c3cc1015,0xc4a0e628c4d7288102c26c1054,0xa419cc4b4855840311d93c1250,0x7489832990d7040a22c26c1811,0xe4114d4b0c558c4101d93c1890,0x23b46a62dc8484042985642411,0x33b84b629a8490a10185642414]),
(0x7c03f2662663f0c0618000,[0x64280e80acc2,0xa60806462049,0x223012c234a3,0x51990712481],[0x942dac3148e38403128b6c0b10,0x559ccc40c81039a25248441045,0x559ccc40864539a10243c01054,0xc598a4539a3104074259381141,0xc4a0e6235ca28c4102c3a41150,0xe6b16a0a50731483101fc4240c]),
(0x60c033281999f00c061bfc0,[0x227292b1b404],[0xe6b16a48408398a4189f980015,0xe6a56720c4c41541019c040017,0x941ca10296660c82734f780055,0x21b88d60408598aa3a5dac0115,0xe6b16a4a0e628404189f9c0151,0xe6a5631040c41547219c000215,0xe6b16a48c48398a1011fa00414,0x531d831040b6a9044b9bb40415,0xe6a9062ad8321c410252b80454,0x531d892040b6a903139bc00614,0xe6b16a0a50731483101fa40a0c,0x941d6e20c4c31541035bac0a14,0x23b1cb50408199a42a5c901015,0xe6b16a48c4741881015fa01114,0xc6b9683148a38403125f141610,0xe6b16a49cc520c41021fa81a00,0xe6b12b3148311d01029b9c1a04,0xb524ee3148c40403135f501a10,0xe6a5631040c328a43a1c002015,0x9628ee68c452190102d4182107,0xe69d694040c1a844299aa02115,0xa3a585221a100c465b97782141,0xb720e66354100c4522575c2143,0xb439a311d81014c45257742145,0xe6b16a4a0e628404189fac2151,0x84b54c704031148732d59c21c0,0xe6b16a49483120e1019fb021c4,0x63b50c7040950c4522d58c21d0,0xe6a56720c4c328a1021c042214,0x92ad0c5040771883135c542414,0x76a58523943120c102d9342444,0xe69d8b525052040311912c2503,0xe6b16a4948838c41019fb42510,0x42accd70c4c384084a97182511,0x6634eb7212100c4522975c2540,0x52218a3a5c100c4b3357782541,0xc21da9438ab30c410290d42550,0xe6a9683148c38403125be02610]),
(0x23c17d8e4b88363e003000,[0x4138064620a6,0x7095861b844,0xa021d2a0b862],[0xe31ca44356c504031254040073,0xe6b16a4a0e131483101f88018c,0x42b92b60d42320e10359440514,0x74316e690432994102598c0584,0xe38cac33562521210114500a44,0xe38d2d43145111610199bc1184,0xb311ac2b90238d210292841224,0x62b9ac5a923120e1010a381244,0x9299833adc2229a10202b81844,0xe38d2d43145111610199741884,0x5624e65a1c2690610288301a04,0x8328e472dac28c41025e382310,0x23382b6254d01d032146202405,0x64a1872296568c41039eec2430,0xe6b16a4a0e628c41011fc02510,0x770ca86a989111610199b42844,0x9330a43b54870c4102df682860,0x8618aa3b48970c4102df343220]),
(0x3b01bdb04a68c1f2604000,[0x22214c762860,0x412914761803,0xc019d680a482,0xec30d4241424,0x6411d8502026,0x6411d80320a1],[0xb329ac3b9224148100c6281054,0xb3a9ac3392428403121bc810d0,0xb329ac3b92440c410148a81250,0xb1a9ac3b922410a10187001814,0x5239ac5a8e84840219995c2c01]),
(0x2cc15d984d0834b8801220,[0x41020e65948c,0x22030ab3a064,0x410158331d68,0x2201d041b0c5],[0x33a9a92ac4c321c10102ac01b0,0x9189053a8cd5b9810102ac0254,0xe6b02b5250731483101f840268,0x912c8d5398730d01014a640270,0xc58ca63a88d72121009bc80330,0x5431c75912650da1009f840514,0x2538e96996861061014a640590,0x8590c53a98d4b861009f8410a8,0xb2a9ac3390919c410108a01228,0xb3a9ac3386921501009bc81580,0xa699024b1c359c81014a641888,0x72ad834994e135010102ac1c80,0x7715466858442563101bc82244,0x53392b60d42434e10108a02504,0xd4b06a12cc4720e1014a642844,0x5499c718968531a10102ac2848,0xb720aa6b0c1490e3101f842c04,0x63b12d7150a0ac83101bc83808]),
(0x6300c1e1c60e38387ff8000,[0x23708a64808a,0x430b8c550089,0x620b98a20126,0x617092a2b004,0xc4714220346b],[0xe6a96523123120c101dacc004b,0xe6a965230e312020325c082049]),
(0x60c073281999f000061bfc0,[0x830382242547,0x12e180413ac88],[0x25b94c6840928d07310e840115,0x94184522967604037350b40151,0xe6b08b50c4940407299b740511,0x64398968c4758405229cf02510,0x832d2c51dc310405235c382540]),
(0x6060b8243ec018980039df8,[0x62704095b548,0x1c04296338446],[0x7299246a0207286262d82c0289,0xd73125418835a84101d7c02488])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_34 : OK 14 L15.flatten (d14_1_34.map (fun x => x.1)) := bat_ok (by decide) d14_1_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_35 : List (ℕ × List ℕ × List ℕ) := [
(0x27c17d864989363c007000,[0x222a0e45806c,0xa8100646242b,0x4129d6c21803,0x450a0e46006b,0x22394cc1ac04,0xa14088361c0b,0x450a0e35b080],[0xd7302951d0b31483101f94024c,0x62b52e61c8b40c410298e80590,0x6139ac5a92101d032145bc1085,0xe38d2d43145111610199b81884,0x8618aa3b48958c41039f341c80,0x23382b6254d01d032146442045,0xb6204530d47239a10248ac2054,0xd730c951d0b20c41015fc02850]),
(0x3e01fdb04ce981f0e00000,[0x6209547600c4,0x23208c7628a0,0x4309d8550086,0x62384a453006],[]),
(0x27c17d8c4b08767c006000,[0x61388cc22c05,0x436040831567,0x6209d6628184,0x23120cb28184,0x4309d0560086,0x4138c8562006,0x2240ca459c0c],[]),
(0xb0e03c783983c330000000,[0xa6380814086d,0x43004c561d04],[]),
(0x6c002e2139b0c7a701001f8,[0xce400232ac44,0x627040b3b4c8,0x4170ce05b506,0xe64380320445],[0x54a9cc5b4c820c4101d7ac18c0,0x92990c7116708062534f702141]),
(0x2f01fcb84664c0f8600000,[0x64099802a047,0x2021d8233865,0xa6111401a027,0xc011d451a424,0xa6189000a887,0x8329d000acc2],[0xe6858b5250731483101fc80170,0xe6ad416250521cc3101fc8044c,0xc4a0e628c2d7288202c1c81015,0x748ca861841035ca22c0e01045,0x74a1832984d7040a22c0e01051,0xc4a0e628c4d7288102c0e01054,0xc4a0e628c4d7288102c0941094,0x74a1832984d7040a22c0941211,0x748ca861841035ca22c0941805,0xe6b16a4a02731483101fd41a80,0xa6adc96050520c47301fc82043]),
(0x19e207f3000e077ffe00000,[0xe4314435002b,0xc521c625002b,0x432840c33887,0xa4099833804a,0xa430023530eb,0x2228ce663880],[0xc4a820438c71896523582000a3,0xd4ac626208a71420399b2000a9,0xe531074b4833144102ddc80898,0xd4b1ca3148341c4102d9480a18]),
(0x2f01fdb84e68c0f8600000,[0x4119d802b886,0x64309000b0a7,0xc509c0a1a444,0xc521d0012461,0x4131c0a1b8a4,0x64099803a045,0x22380642b0ca,0xe128142238c3],[0xb311ac2b8e3484081292a01211,0xe6b16a4a0e3118a101201c2144]),
(0x23c1fc964983353e000000,[0x6409d0032845,0x2531d6223003,0x83099003a445,0x223998522c03,0x41215003b066],[0xe6858b5250731483101fcc012c,0xe6b02a5a4e831483101fcc024c,0xe6b16a4a0e628c41011fd0101c,0x62ac4c49dae2040a1a0e181061,0xb618a83a4826840e1a88d41421,0xb614c7424446840e1a88d41841,0xc69cc9428a470c4102ce001c80,0xe6b16a4850731483101fdc2070]),
(0x61806620ff0078070e39c00,[0x8b015c330827],[0xe6b16a41cc520c41025fd82c00]),
(0x3701bd8643ee0530604000,[0x22214c753060,0xe0114c30a08c,0xc5091871a04a,0xc019d2812c81],[]),
(0x466201f3003e1f67cec6000,[],[0xc6b8c520d2a59c41021858002f,0xd72c203b106290625256b800a1,0xe6b0a45a928188e1019fe000a3,0xd72c203b104298625256b000a9,0x7424206b1c42994312d02000ab,0x849820534eb188a463954000b9,0xb734ec080a4418625256b80209,0xc6b96a290624a0e1019fe0020b,0xb734ec080a6410625256b00229,0x941dac080a67114312d020022b,0x64a14d080623aca46395400269,0xe6b16a4a0a418820399fe80281,0xe6b16a4a0a4188e1019fec0283,0xa4b1a8298203b86222d74c0289,0xd5b12472062298e1029ca0028b,0xc4a8a66a0ee0806222d74c02a1,0xc5b5c8490a6188e1029ca002a3,0x93954b33064408207350a802a9,0xa62ca46a0e6188207250380899,0xc735285a8a43984100da240998,0xc6b96629062424203a9fe00a09,0xb734e9080a4321431316b80a0b,0xa4b16d3a02029062339fb40a81,0xd5b126720a4188e1029c680a83,0xe635092986251c2022d1840a89,0xe6b16a41cc520c41025ff80b80,0xc7354820cc53ac41024a200b88,0xe6ad4941c8331441031cac0f80,0xc7342029128188e652d53c1019,0xb538624a020399a52319dc101b,0xe6b0c520d6a4a04101dffc1028,0xe62ca4188e869820525fb01029,0x8498a4188ee6ad41031fb0102b,0xe6b1073156a20c410260001038,0xa6a0620812b290e663959c1039,0xd730a4080624a0e652d53c1061,0xe52d28188e6081a52319dc1063,0xc6b8c541c835a8410260001068,0x86a820188a44ace663959c1069,0xe6ad4941c8331441031d401078,0xc734204a8e6188a442d5341099,0xd72c2061d09290623296c810a1,0x831ca47312d0814312dd6410a3,0xe6b0835a9283984101600810a8,0xe6b0625a9283982029200c10a9,0xe6b0c55a92820c4101e01010b8,0xc6b90720d493144102d5801198,0xb73587080a4424623296c81209,0x7321cc290204b54312dd64120b,0xc6b96a20ce64a0410160081228,0xc6b96a188e64a02029200c1229,0xd7312a08062398a442d5341261,0xc6b96a314834a04101e0101268,0xe6b14b424a41882031dfe81281,0xe6b16a4a0a4188e101a0181283,0xb7358729862424202296c41289,0xd72ca661d09188202296c412a1,0xc4248571ccd58c41028e9c12a8,0xa4b1a820cc53b84102c9a81388,0xe6b08341cc55244102d5801660,0xc4a8836a0ee3144102c9a816a0,0xe6b16a4a0e6290620820201780,0xe6b0a459909188203a9fe020a1,0xd72c203a4c8291431316b820a3,0xb629a829062398207250382261,0xc4a8e85b4a408062339fb42281,0xc5b5c849862290e1029c682283,0xd638a6425471882022d18422a1,0xd7316a4a0e62904100da242660,0xc6b9075a88331441025ff82680,0xd73083520eb31441024a2026a0,0xb6b907524c520c41031cac2780,0xe5358b41cc520c410253882807,0x9629076b8c520c4102da142880,0x8524625b8a4080e66358882881,0xe5a8626a4203990523157c2883,0xb73107524c520c410359e02980,0xa625ae41c833144102da142a00,0x95216e18820290e66358882a01,0xa5b9a9188e60810523157c2a03,0xe6b16a4a0c520c4101e0242a80,0xe6b16a4a0a41882039a0282a81,0xa4b1cb41c8331441035be82b80,0xc72d4941c83314410359e02e00,0xc4a90772cc520c41035be82e80]),
(0x4260580c3dc118000039df8,[],[0x4538a969c203306242cf400189,0x54b88a69ccc0806242cf4001a1,0xe6b16a225073144100dfd81a00,0xd7314b490c541c4100dfd82c00]),
(0x6a001e2039f01f9f0039c00,[],[0xe6a5686146222820399b7c0289,0x84a8ab310ec08062734d9802a1,0xd72568628a408062399e781281,0x6439875a862080a44b5cf01881,0xd7312b51c832a0410197c01888,0x6729896ad0720c41015dc81a80,0xe6b16a491073144100dff02500])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_35 : OK 14 L15.flatten (d14_1_35.map (fun x => x.1)) := bat_ok (by decide) d14_1_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_36 : List (ℕ × List ℕ × List ℕ) := [
(0x23c1bd964b88343c0040c0,[0x64398aa12401,0x6431d2a09402],[0xe6b16a4a0e609483101fe40423,0x83b9ac59444184065259880521,0xa234457256c184074192580621,0xe6ad8a0a0c749483101fe40843,0x83b5cc19482584065259880851,0xa209a51a58b704074192580a41,0x62ad8e08149690683886781025,0x62b16e6812a090683886781045,0x8330e56a9c20a40458cd9c1085,0x832ca96348a38403139ef01190,0xe6b16a4a0e62840418a0041201,0xe6a545620c758403111fd01203,0xc48c8a4142238166735d181205,0xc2acc34894e384046a088c1221,0xb31584425aa1040371c88c1241,0xb618a83a48a1040e1b53041281,0x62ad8e1894968408390a2c1421,0xb2b0cd12544384037213081601,0x62b16e6892a18408390a2c1841,0xb2998d3a48a104037213081a01,0xb618a838c8a1040e6a49002061,0xe6b16a4a0e62840410e0042111,0x749486429ab60403139f482250,0xe6b16a485073148310202c2260,0x7490a66296d40403139f482320,0x562cc34894e384046a12842421,0xd7292c594883040311dfc02520,0x561963389ca484046a12842841,0xd7254c315045840311dfc02850]),
(0x680066203f3060070effc00,[],[0x47358b525073144100dff41a00,0xe6a56418986514203a1c102029,0x4299283b14b08062734e5820a1,0x93a1861896d080a4539c082421,0xb635c641d4920c41015db82460]),
(0x2dc1dd984d0874b9000220,[0x6812cc562420,0xa3119683a420,0x224158301d66,0x430958b30107,0x221998029107,0x620a0e6600ab],[0x53a46b510c26b1c10205282054]),
(0x6380c6203d30078700ffc00,[],[0xe6a56520d8812820399b3000a9,0xa4b9ac31c20290625a16ac0299,0x62292b3950c08062734da802a1,0x6634e84a820188a45b975c0899,0xd62cce4a90720c41015be80a98,0x8315277348b08062629c8c10a1,0x832d2773462080a4629c381881,0xe6b16a491073144100e0142500]),
(0x6280c6203c7007273ff8000,[0xa4300225386c,0xa4038c350449,0x4100c85599cd,0x62004a45b8cd],[0x3610c53b568508204b9bd400a9,0x941caa5b0c311020734da40189,0xb230e82a4ca08062735eec02a1,0x32ad0a3998911020734da40849,0x4614e64356908062539bd010a1,0x44354b394cc080624b9a701821,0x47358b525073144100e03c18a0,0x831d8522da3508204b9bd42049,0xa394886192b08062735eec2241,0x93a1862ada408062539bd02441,0xc51d0b698a4080624b9a702501,0x7629cb6a1243144100e03c2540]),
(0x2dc1dd984d0874f9000200,[0x432a0e15b0c0,0x4331d01230a0,0x623840c2ac86,0x624040c31165,0x611148601d0b,0x2219d0522ccc],[]),
(0xfc3f0b85604c8c0618000,[0x412812a1b4c4],[]),
(0x698066203c3180070effc00,[0xa40394340449],[0x941ca352ccc11020734e6000a9,0x82a966080ed22462731da40229,0x9218a852cec08062734e5c04a1,0xe6b08b525073144100e0300a18,0xe6b16a20d28398410160340a28,0xe6b16a291281882039a0381221,0xe6b14b41cc520c41025d2c2260,0x851cc972c20188a46b18542481,0xc6b9665250720c410159e82580,0x96b14b41cc520c41039d2c3800]),
(0x39c1fdb04f0871f3000000,[0x622998102087,0x62284c70208c,0x6209d8540086,0x62384a4430c0],[]),
(0x4f03f139de10cc0060001e,[0xc5380641250a,0xa0398411a544,0x22500c5724ed,0x72a02a238c3,0xa6380640a502],[0x83b5cc29041028c34ad9880445,0xe6ad8a418e520c41025fe4044c,0x83b5cc29041028c34ad9a00505,0x7339ac5a88940c410153941290,0xe6a96c49cc311481021fcc1b00,0xb618a819141039a71248f02045,0xb61cc821543139a10248f820c4,0xe6b16a0a5073148310204022c0,0x9539a5311031316101dfbc2444,0xe6b16a4a0e3118a101204c2884,0x85b0c93b54101483138b6c2a80,0x7439ac329210148312d3903280]),
(0x3f01fd984e68c4f0600000,[0x6430507030a2,0xe6289040806a,0x2221cc562860,0x831158702026,0x6731041430a0],[]),
(0x60c170087879f0001e78cc0,[0x646814233825,0x222292e02c6d],[0x94184522967604037350780151,0xe6b16a0a507314831020441a00,0x932cea6040868c45238fd4211c,0x93accc521c310405235c58214c]),
(0x38601fcf00ce671f3e00000,[0x43095c7200cc,0x4338404730a6,0x6221d81038a6,0x43284c763880,0x6238485730c0],[0x952c83634c541c4103886c00f8,0xb5258d20d073144103886c0278,0xe6b16a4a062080e5219f1c0283,0xa730a4188e6081694355001803,0xc7286229020399694355003003]),
(0x6180e010fcf0001f3e39c00,[0x432040d52cae,0x622b9a102c8a],[0xe6a9275b0832a0410197ac2288]),
(0x25c1ed91cc69854c001020,[0x4101d0551066,0x64400ac11d61,0x42a0c16244b],[0x3530c9695c41216101d3d80588,0xb618a810c8a7352101c8f00858,0xb618a838c8a734410248ec2068,0x861569390ce534610099782128,0xe6b16a4a0e62906100a0482848]),
(0xfc3f1b85e00f8c0618000,[0x64100a659c2c,0x411818b33485,0x83300223aca8,0xc5180e812881,0x225806469989,0x60110c55a02c,0x6031022430a7,0xa62010712861,0xc5380644890a],[0xe6b16a4a0e520c4101a02c044c,0x45a8c56392100c483b59380541,0x8614874b5c1028c312d9840544,0x42b92b628c838c410359380550,0xe6b16a1a5073148100a040088c,0x9539a6291031316101df8c2444,0xe6b16a4a0e3118a101206c2884]),
(0x27c1bd964d89353c004000,[0x2221d0533060,0xa20a0e46006b,0x224148361c0b,0x412a0e36188b,0x22280645990c],[0x8328e472da548c41031e38018c,0x7490a66296d70403121f480423,0xc718eb19509204026a94a00581,0xa238a642cec684031242c80a50,0xc5a0e628883539a10248fc1054,0x63b9ac59528204031288a81250,0xe6b1683a486504031154a41850,0xb618a838c8a1040e6a48802061,0xb330a468d0a484023b88dc2841])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_36 : OK 14 L15.flatten (d14_1_36.map (fun x => x.1)) := bat_ok (by decide) d14_1_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_37 : List (ℕ × List ℕ × List ℕ) := [
(0x25c1ed91cce9854c000020,[0x4130c85520e0,0x22310654a0e0,0x4138c85520c0,0x412190a28d27],[0xb618a838c8a734410248e02068]),
(0x646098203cf180073e39c00,[0x4515871a4c1],[]),
(0x27c1bd964b88353c004000,[0x83114c742820,0x4121d0533060,0x832894741801,0x2239180320a3,0xa6091871a848],[0xe6b16a4a0e520c41019fc0018c,0xd7292c5948838403119fc00423,0xe6b16a4a0e628c410120700a50,0x84b5cc51d6428c4101993c1250,0xb2158a325a870c4101d9381850,0x45a8c5621c96840311d9382250,0x94314d710a75840311993c2850]),
(0x260f830300c6536cb80401e,[],[0xe6b16a4a0e6290620820500055,0xe6354b424e60948310201802a0,0xc6adc65250728403111c480340,0xd62d497190728c41011c4804c0,0xe6b16a4a0e6290620820540815,0xe6356a4a0e131483101fec0d10,0xc5a8a83b8c468c41025c541510,0xb628ee2a0c468403125c542510,0xe6b16a4a0e628c410120583050,0xe490eb430a650403135d043110,0x97110c3aca650c41035d043410]),
(0x27c1bd9e4d88343c080000,[0x64299024802a],[0x94314d710a73040312d93c0530]),
(0x260f830303c1500c381cc1e,[0xaa5b1c310081],[0x35090b69cc5491c1031d7c0154,0xe6b16a4a0e60948310205c02a0,0xe6b16a4a0e62906100a0680914,0xe6b1043a8a658c41025da40950,0x7419c34b1aa5840520a0381150,0x91898621d454040b6b9c002411,0xe60925398682040a5b4e8c3011,0xe6910b51cc548c41031db03050,0xc590c93b8a868c41029c403410]),
(0x25c1ed93cc69858c020020,[0x411990551009,0x4100c85520c9,0x41180ca29d28,0x41280c71a888],[0xe6b16a4a0e62906100a0600434,0x561963389ca235010252840438,0xe6b16a4a0e62906100a0640494,0x53316e6886a41c810252840524,0x83b5cc494825186102d9b80588,0xe6b16a0a5073148310204c0858,0xe635682a547204c310204c1304,0xb618a838c8a734410248dc2068,0xe6b16a4a0e62904100e0482128,0xe6b16a485073148310206c2260,0xb330a468d0a11dc10248dc2320]),
(0x2362c0e1003654b80f19020,[0x22031c922865,0x80315414304d,0xa0231a710d01,0x1128a44998e,0x802b0c242827],[0xc3adc5334884a861009f8002a8,0x752da362502214c10385a805c0,0x66a0a9608ee50d610111e80740,0xc4b9a63a8482906102ca640780,0xb73588498e2290610294400854,0xe531a4325633a0a10099600944,0x449d0e331ab10d4101495409c0,0xe6b16a4a0e62906100a0780a88,0x8198eb608aa735210107d00b40,0x72990b60c4a735210105180b80,0xe6b16a4a0e62906100a07c0c24,0xc3b961329a8190a04889901015,0x5699813adc8491431020701054,0x658d800a0e2228ae6a41341109,0xe2a0ca4ad8d11c610113301148,0xc3b961329a810ca04911f83005,0xb388ad30d2a411810380f43014,0x658c497214c01da12906fc3021,0x86396a214c7488610348303030,0x9291881acc7689c10293083048,0x558c897194c41da10099383420]),
(0x26338c001b194c30e018cde,[0x53b1cb1a8c4,0x833b1a92a006,0x6021d0933585,0xc561d4b23803,0xc53b1cb22803,0xa601d4b1b1c4,0x8301d092b1a6,0xc5031cb19d44,0x83031a931d05,0x6461d0933405],[0xe6b16a4a0e6290620820740015,0xe6b0831040b525073160500055,0xb524ae3b588008660911780095,0xe6b0ab3a928008660911d00115,0x35088e3b588584062a5d7c0151,0xa5a4ed2b9821a0060911780215,0xd730ea2ad221a0060911d00415,0xa188ed23981021662a5d7c0445,0xe6b16a4a0e520c4101a0840503,0xd538485b12100c8639549c0505,0xa6b96c121232040639549c0511,0xe6b16a4a0e3104062920880541,0xe6b0831040a5a12729a0500815,0xe6b16a4a0e530c820060740855,0xe6b0833a848584062a5d7c0911,0xe6b16a4a0e3104062920940941,0xe6b16a4a0e520c4101a0980943,0xa6b96c2a12100c8611d31c0945,0xa6b96c3212100c4521c704094c,0xa6b96c2a1241040619cc080951,0xe6b16a4a0e520c4101a0a00a80,0xe6b16a4a0e3104062920a40a81,0x96b1c452ca1018e312200c0a84,0xd4b14b710a63840312200c0a90,0xd730ea20c41021662a5d7c0c05,0xd731285a8e100c462920940c41,0xd731285a8e31148101a0980c43,0xd538a85b1210104619cc080c45,0xd538a85b1232040611d31c0c51,0xd538c85b1231040521c7040c70,0xa41d6e4b583104062920880d01,0xc53909335652040311d1700d40,0xe6b16a4a0e3104062920a80d41,0xd4b0e82b943111610187100d44,0x96b0ae3a14458c410187100d50,0xe6b0ab3a928008660911781015,0xd730ea2ad221a0060911782015,0xa41d6e4b58520c4101a0a03040,0xa41d6e4b583104062920a43041,0x4595c953581018e312200c3044,0xb2154d725863840312200c3050]),
(0x230ec320007e53a33960000,[0xc51804173584,0x6130830a8a8],[0xe6b16a4a0e628c410120800c30]),
(0x230ec321003ec3b319e0000,[0xc5100644282d],[0xd41d2e510cb60403115f8c02b0,0xa699c742d8920c4101606c3030]),
(0x203e3c280067330c1e7b300,[0xa0498e8131c1,0xc5480e8131c1],[0xe6b16a4a0e1018a418a08c0145,0xe6b16a4a0e62906100a0900154,0xa735654840710c8c3211c80415,0x76356a7244100c882992a40445,0xa6b98849ccb1148100dddc0454,0xe6b16a48c483840629209c0511,0xe6b0c548c4821d4102dda40514,0xb73587514c3104082253e80541,0xe6b0c522d431250101e0940544,0x44b16d72841014c740df9c0845,0xe6b16a4a0e62906100a0ac0854,0xe6b16a0a507314831020b40a0c,0xe6b0c520c485a8e1025d880a14,0xe6b16a4a0e3118a10120b80a44,0xc521ae59cc520c41025a100ac0,0xd7316a4040311cc5225bfc1103,0xa5b1c7314831040d424fd41501,0xe6b16a49483120e101a0c81504,0xe6b16a48c48398a10120cc2014,0x92886438408719aa5b208c2015,0x46356a72441018e8194e602045,0xe6b16a49d053104100e0902054,0xe6b16a48c48398a10120d02214,0xe6b16a48c48398a10120d42414,0xe6b16a48c41020e62920d83005,0xe6b16a48c48398a10120dc3014,0xe6b16a494831040839a0e03101,0x83316e68c495040521d8483110,0xa6b9884948b3040311de0c3210,0xe6858b52507314831020e43500,0xe6b16a49cc520c410220e83600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_37 : OK 14 L15.flatten (d14_1_37.map (fun x => x.1)) := bat_ok (by decide) d14_1_37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_38 : List (ℕ × List ℕ × List ℕ) := [
(0x230ec321003e53a33964000,[0x642b1c90a802,0x226150723403,0x412b1a722003,0x83615490b802,0x8301549131c1,0x22015071b1a4,0x64031c909542,0x41031a719504],[0xe6b16a4a0e628c410120c00540,0xd41d2e510cb28403131f8c0550,0xe4256d514c720403131f9005c0,0x8725653354720c41031f900740,0xe6b16a4a0e1314831020ec0950,0x96396a694c720c4102196009c0,0xe6b16a4a0e628c410120f00a80,0xc695c71a9264040222dfb80a81,0xd615ca49c664088102dfb80a84,0xd41d2a718856040312df8c0aa0,0xe214e86b169504031199800ac0,0xc4b965329a7204031219600b40,0x4714ec5a1a950c410199800b80,0xe6b16a4a0e628c410120800c30,0xe2152d520cb38403131f8c0d40,0x472d0c29da950c410199840e80,0xa291696b0c770c410219601150,0xd2916e520c748403131f901540,0x55116c325a7704031219602150,0x5691683394748c41031f902540,0xa4156e4b4e660c410120f03010,0x7521cc1b5262840222dfb83011,0xa3a1cd4b0662888102dfb83014,0xa3312d720853840312df8c3030,0x8628ee69169284031199803050,0xc428e45b9a928c410199803110,0xc3a9042b9a958c410199843410]),
(0x20f2f02000663c3c679801e,[],[0xe6b0cb5148940c4101e0980510,0xc73567325052040312956c0833,0x831d2311481029cd5b097c0835,0xb7358941cc520c4102956c083c,0xe6b12311d01014ca22e09c0845,0xe6b16312928384062920b00851,0x72992102043229cd5b18500855,0xa624c3135077040522d798085c,0xd629c521cc31250102d9dc08cc,0x96b1c740c410288532e09c0905,0x66254d40c477148102d7980913,0xb6b1ca48c48398a10120b00914,0x9298e8104032356a7318500915,0x7635c930c810150a12d2dc0945,0xe6b16a4a0e628c410120bc0950,0x7188a8719246840a5b20ac0951,0x5188e64a1c46a9610320ac0954,0x65b5c848405230e312941809c4,0x93a8c868c4c5948103972009d0,0xe629a7314831040942d9dc0b03,0xe5b4c10212520c4c3a94180b41,0x63a923121ac584052397200b50,0xe5b58520c4941cc10295b40bc0,0x66b1c522d494040311e0982050,0xe6858b52507314831020c43400]),
(0x2332cc201878cc8f6198000,[0x228483520ce,0x412814e22cc3],[]),
(0x230ec321801e53a33960000,[0x640154e124c1,0x22018ed1a0a4],[0xe6b16a4a0e628c410120800c30,0xa4116971dac30c410160803800]),
(0x230ec300803ec3a33964000,[0x60b1a81ac44,0xc098e81ac44],[0xe6b16a4a0e620c410160800290,0x74b1c64354b28c41011fdc0ca0,0xd5a5c8398a460c41029a3c0e20]),
(0x230ec721003ec3a33964000,[0x642a84071989,0x851b1c908142,0x83514c0485cc,0x832b1ca09922,0x832814e09922,0xa01b04151c89,0x4160064418a7,0x832a84171989,0x832b1ca10121,0x8560d2a0b802],[0x46150d71d4b30c410247f80780,0xe6b16a4a0e1314831021180950,0xe6b16a4a0e62906100a11c0984,0xe6b16a4a0e62906100a1300a84,0x4614ce69d6950c410208900b80,0x6411c7625aa58c41015a080f00,0xe53565320692040c11dd3c2051,0xe5b5863a48a284031214342150,0x7291c86996960c41029a542620,0x86396a214c7104034b48e03011,0xc439653288710d210348ec3014,0xc439653288710d210348803024,0xd3116a2b0e870c410252a83050,0x53916a6b0c970c410208783110]),
(0x26338c021b194c30e000cde,[],[0xe6b0831040b525073160540055,0xe5b0e86992520c41029fb0007c,0xe6b0834244b504073160680151,0x6290ec1b9aa0244142ccf80155,0x5390ca7312d4040312d658015c,0xd7310920c4102d473160680445,0x53106e3b1a91280142ccf80455,0x7291cc329210350312d6580474,0xc53928698e52040312d1700543,0xe6b16a4a0e3118a10120f40544,0xa2b0465b5c100d0921da7c0545,0xd731285a8e628c410120f40550,0x55316d119c34040921da7c0551,0xc2a4467290d58c8101dba40554,0xe6b16a4a0e520c4101a0980943,0xe6b16a4a027314831020f80a80,0xd731285a8e31148101a0980c43,0xe6b16a4a0e520c4101a0fc0d00,0x6290ec1b9aa0244142ccf41055,0x5490cb435cc38403129778105c,0x872da63b123114810297981143,0xc228a65886101dcd424fac1145,0xb4a187539a520c41019590114c,0x53106e3b1a91280142ccf42055,0x92910d32dc1030e31297782074,0xe42cec6992520c410297982443,0x462962298677040d424fac2451,0x95a14e61da3114810195902470,0xd51d6c72125204031195c43043,0xe6b16a4a0e3118a10121043044,0xb510ee621210344530de343045,0xa619a83b96311481025720304c,0xd731285a8e628c410121043050,0xa591883b92d1040530de343051,0x3409aa5b1c6490a101dea43054,0xc518ee6a16520c410257203070]),
(0x260f83028307130c387fc00,[],[0x30808e134a76296849a0540055,0xc5a92819da13100e115ae400c5,0x35088e3b4a662161025d840154,0xb628674a1a133844015ae40245,0x430cad3a9881040b4b9de402c1,0x620cea2b58812d21039de402c4,0xe6b16a4a0c520c4101e0a402e0,0xa188ed238a6604085a5d840451,0xe6b16a4a0e62840418a1000511,0xd731285a8e62906100a1000514,0xe6b14b424c520c4101e0a80550,0xa41dcb6a4c520c410320880560,0xe6b083104e50296849a0540825,0xe6b0833a8c512161025d840924,0xe6b16a4a0203948311a0980970,0xe6b1073156a20c410260b809a0,0x44b1422996d7040740dfac0a81,0x9230a65096d71d0100dfac0a84,0xe6b16a4a0e6094831021080aa0,0xd730ea20cc5104085a5d840c21,0xd731285a82038c4521a0980c70,0xa4156e4b4c76040418a1000d01,0x85152d5b8c76106100a1000d04,0xb4914e434a660c4101e0a80d20,0xd730c541d6a204031260b80e20,0x83992c1ac2d5100e115ae41025,0x72910e3354b60c410260b81150,0xe6b16a4a0e62906208210c1205,0xe6b1022996a4840321e08c1281,0xa639a742c83118a1025da81284,0x74186b4b02d53844015ae42025,0xd731285a8e62882418210c2085,0xc5390b69c83104062a5da82281,0xd730a64096a48c8101e08c2284,0x5390cd4394b604031260b82450,0x2339442a5ab6040740dfac3011,0x6138a9511ab61d0100dfac3014,0xd508a43990c1840b4b9de43021,0xa688e62910c1ad21039de43024,0xa4056e4b4c7614831021083050,0xa4116e4b4a660c4101e0a43060,0x23250e2b54b6040321e08c3081,0x7589aa43064718a1025da83084,0xb3890c6a864704062a5da83201,0x6124ad4394b60c8101e08c3204]),
(0x166207fc00c078070e39c00,[0xa40316230c27],[0xd5b14671c20290624a0fa80499,0x6639ab41d4920c410160300598,0xd62dca41cc520c41025fd81c00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_38 : OK 14 L15.flatten (d14_1_38.map (fun x => x.1)) := bat_ok (by decide) d14_1_38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_39 : List (ℕ × List ℕ × List ℕ) := [
(0x278383009bc1500c381cc1e,[],[0xe635283996a20c4101600c005c,0x4531601a022299ae3a5c880115,0x3218ad5a98772029008cbc0125,0xa624c571c831350102d6a40154,0xb6288510503038e66a5c880225,0x96b1c452cc74040311600c0283,0x64b142190ee2840d42d6a402a1,0x8639a22ac64498e102a0680514,0xd5a0867258750c410156940550,0x3218ad5a98772029008cc00905,0xe6b107314831040b52608c0911,0xa6b98b315072040312554c0950,0x44b142298e81840b6b9f9c0981,0x44b142298e81840b6b9fac0a81,0x7639a64254b08c45201bf00aa0,0xd7308341cc51040b5260900c11,0x87188c5a9a54840311e0d40cc0,0xe6b16a4a0e628c410121100d00,0xa415cb6a483104063b21000d01,0x7229691350c714c100de080d04,0xe6b14b424c520c4101e0f40d10,0x87188c5a9a54840311e0d00d40,0x87188c5a9a54840311e0dc0d80,0xd7308341cc51040b5260ac0e01,0xc32da8510ee48403114fcc0e80,0x53106e3b14b6a408088cc01025,0xa6248341cc512da1039fac1054,0xa6248341cc512da1039f9c1064,0xd730e15a92831483101bf01150,0x8635c2190a63ad4102608c1224,0xc735443a0a658c4102554c12a0,0xd7310920d65104063aa0682221,0x442daa3b12e3040311569422a0,0xd639664948a384031217e424c0,0x4639a2298e81ad410260ac3014,0xb635c531d09504031121103020,0xb510ee621a24840530de083021,0xe2a1421912d598e10321003024,0xd5998971c8a40c41014fcc3050,0x4339092b54b60c4101e0dc3060,0x4339092b54b60c4101e0d030a0,0x4339092b54b60c4101e0d430c0,0x4639a2298e81ad410260903204,0xa635c4299285840311e0f43220]),
(0x20f3b00818790c30679801e,[],[0x55316d7206638449011a780055,0x7190c252181015ab4b9de00145,0x620cea12d2568408639de00251,0x63a0492840322d8d539da80415,0x9639a7404031288532e0f40505,0xb639aa08c4732505201bf40a30,0x662d4429dcd40403124fcc0a50,0x8719843840b534a31260dc0c14,0xe6b16a4948838c4101a1140e10,0xa5b0c520c4103507724fcc1105,0xd731615148941cc3101bf4110c,0x241cc54b54b60c81039da82054,0xd73128394ca20c4102e0f42250,0xc3390720c4d2ad410260dc3014,0xb635c950403120e521a1143104,0x97350c59cc520c4102a1243c00]),
(0x203f8c0a001e4333e663300,[],[0xb628ee30da400448495b600115,0xb735422258638408194e8c0151,0xb735422258638408194e900311,0x72b0c86a5ca10c8102e1000314,0x66a86e59d81010a8125b8c0505,0x6395846ad231040a439b500541,0x7190c25b94c4040d2a5de00891,0x6224ae61d431040d42d7780a0d,0x519c824990b63541039ea40a14,0x53090148c8b635403b9e740a15,0xc524ee3148100c4d42d7780a31,0x96a14e5b0a7304031115bc0a8c,0x63a125111a373161029ea40a94,0xb511c2398610310d2a5de00c05,0xe6b16a4a0e3104062921200c81,0x26a085324ec58dc1029ea40e14,0xe3b58b52501014831195bc0e30,0x87192d52d831148101e0280e80,0xc234e571963121210294040e84,0xe5b4c561c8848c410294040e90,0xe6b16152507314831021281043,0x5510c74ada100c48639e281141,0x66a86e59d8111008495b602015,0xb628ee30da428408125b8c2091,0x4635225a9c1018e8194e902205,0xd73128398a32284102e1002214,0x87358651d2520c4102df502540,0x4635225a9c1018e8194e8c3005,0x9691672994310408639e283041,0xd49564330e100c4a439b503081,0xe6858b525073148310212c3140,0xa4b4e6431c31148102df503180]),
(0x27c1fd9c4f08747c000000,[0x4329d0103086,0x622040832ca7,0x620a0e55808c,0x2238c85620c0,0x61120c55900c],[]),
(0x27c1fd964f88353c000000,[0x8510cc742820,0x4121d0503066,0x83299023802a,0x2239464620c0,0xa339022520c0,0xa430c013a04a],[]),
(0x23c2c0e0406ef0ac0678200,[0x41031ca2a466],[0xa28964419834b5c101c8e8028c,0xc695c33a54222d01019fb80a84,0x43096a415834b5c101c8dc300c,0xa695c63ad881a4410120483014]),
(0x23c2c0e0406e74a80e58220,[0x221b1c92a806,0xac3006142447,0xc51b1a712001,0xa3301826a427,0x2260d492b806,0xa660d070b402,0x411a4cc028ae,0x4100d492b1c6,0xc500d070b1a2,0x41031c930d45,0xc9188ec728a1,0xa6031a708d02,0x22624c3538a0],[0x430d0569d4b4b841031e3c002b,0x2385a32b0c94100e52df6c00a9,0xe6b16a4a0e62906100a1340540,0xa28964419834b4e10388e80544,0x458cce495823b50102928005c0,0x85b989194c269c810288600740,0xe2a0c3231671254103489808a8,0xe6b16a4a0e6290620821500a81,0x76b1ca1a1242984102d7440ac0,0xd32ce34b982515010114400b40,0x3710ec5a1a6125410159740b80,0xe6b16951d0520cc100a07c0c0c,0x431d6a415834b4410388e80d40,0x3601a229cc94102e52df6c1029,0x3628ce2156712501034898102c,0xe2a0c44ad823b4610292801540,0x3720ed49982515610114402144,0x9291881acc269dc10288602540,0xa40d6e4b4e6291820821503005,0xa409c71b5242998102d7443044,0xc428e35b9a6124810159743104]),
(0x206ed82420c61b8730c5020,[0x10070cc76854b,0xe051868485cc],[0x3418ed291c15b1401246400215,0x26156d519c41a4e10202100254,0xd41d2e52c8331441031f740518,0x66acee6104a1a4a10214400614,0xa3ada84888560cc10385d40710,0xe6b16a4a0e6290231021380928,0xa6352e590463a0a100e11c0950,0xa731a758900298234913380a11,0x539902191cd62d210285180a14,0xe5b587308a44a0610294500a44,0xd3b1c84888550cc102d6dc0b10,0x621d6560869521a10388f40c88,0xa624446b86641ca102d2580e80,0x53918658c4d429210388f41150,0xa6352e59d01214c31021381414,0xe6b16a4888541cc100e11c1488,0xd320a33b88a62c201246402029,0xd2b1425b8c748c8102021020a8,0xe5b5863888548d410214402128,0x859d2a690461b0a10385d42508,0xe6b16a4a0e6290620821402700,0x76396a6a041314034913383009,0x231c65438895b1a10285183028,0x76acce614434248102945030a0,0x44b1aa10dc53a0c102d2583140,0x861d2d710461a8a102d6dc3408,0x3511a2638e64a0a102cb9c3a00]),
(0x203ecc0200e64f839803300,[0xc3212a0aca2],[0xa624446b963320e10152580914,0xc110e941861028ad72c1b40a05,0xe4254d5b06101cc5209fc80e80,0xe3a54d5b10101483119fcc0f00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_39 : OK 14 L15.flatten (d14_1_39.map (fun x => x.1)) := bat_ok (by decide) d14_1_39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_40 : List (ℕ × List ℕ × List ℕ) := [
(0x23c2c3201878f0a318780c0,[0x40704645994d,0x450c22499cc],[0xb3a18a214cd48403139404002f,0xe6b16a4a0e628c4101213c0540,0x752dac221253040313836806c0,0x7721453352b20c41031f780740,0x429d266ad4c4040e10cec008a1,0xe6b16a4a0e628c410121480a60,0xe6b16a4a0e628c4101214c0a80,0xe6b16951d052040219a0780a81,0xa730885a4c3288e10348f00a84,0xa730a8590e9304031353280aa0,0x76b1ca2212530c4102d6c00ac0,0xd731652292730c410221380b40,0x96b86a594e43040c121d440c81,0xa6b88b61905384031254380cc0,0x53a18b499a450c410388880d40,0x5131c71a96848404335e4c0e01,0x6221cc29da95040312df800e80,0x53a14c499c46840312d8cc0f00,0x6395a44a14c5b84100cec01034,0xa73569198e42b041021d441114,0xb7358a21d0530c410254381150,0xb41d25629a4304031388881540,0xc5a8876992540c410383682150,0x83158951d6468c410392d42260,0x5438c75112b68403131f782540,0xd731683a92530c410121182700,0xa6352e594e64040311214c3010,0x86396a214c3484023b48f03011,0x96354e591053886101a0783014,0x86396a298e920c410353283030,0xa63487719254040312d6c03050,0xa6352e594e6404031121483060,0x76086572568510c1035e4c3104,0xc410a6729a938c4102df803110,0x56388d59927504031221383440,0xc41d25535c430c4102d8cc3500]),
(0x20f2b0e801983c33618001e,[0x400b1ca29d06,0xe8031c222823],[0x86b1c458c49514c101d7100a14,0xe6b16a49cc520c410221440f00,0xd3a1c4304021b16552499c2015,0xd3a0c47154c5886102499c2054,0xe6b16a49cc520c410221542700,0x86b92b6040451cc31152bc3014,0x86b98b48c452194101cb783104,0x86b92b604065148311cb783410,0xd59dcc5040522503119fc43500,0x9629a85948730c41038b283a00]),
(0x23c2c0e0606694a80679200,[0x220286e3248c],[0x658ce86904e4b141014d84008d,0x42a8c011d6940da1639d4c0095,0x42a8c201d684b461639d4c00a9,0x77214523523588c1031f7c0740,0xe2a0ca2316712461035330088c,0xe2a0c45316238d21034a2c0894,0xe2a0ca2316712461034a2c08a8,0xe6b16a4a0e6284831021480950,0xe6b169520e5310231021480a60,0xc53527439623146101211c0b40,0x331d8a4156d139210113080c84,0x331d88515626a5c10113080c88,0x4298486acec5392100d22c0cc0,0x92ace66284d191010381b40d04,0x92acec328436a0810381b40e08,0x42a9a111d0958cc0731d4c1015,0x42a9a209d0b49860731d4c1029,0x3218486acec53921014d841031,0xe6b161525073148310215c1094,0xe6b16a0a506390a310215c10a8,0xb52446614e4434610381b42150,0xb5244c314e820da10381b42260,0xc438ea4b561218a31021482504,0xc438e953564094c31021482608,0xd731683a9232984101211c2700,0x863964514c3488e1034a2c3014,0x86396a214c919c41034a2c3028,0x86396a214c919c410353303030,0x728d6a4198e4b4410113083050,0x728d6851989709a10113083060,0x6590e86944e4b14100d22c3440,0xe1b58b50928398a10121643880]),
(0x23c2c0e0606674a80e58200,[0x410248e28d4c],[0xe6b16951d05208c100e0780154,0xc695c33a54222cc1021fb80544,0xe6b16a4a0e6290231021580a80,0xe6b16951d0520cc100a07c0c0c,0xa731a4120e9198a102d998102c,0xd731683a9242984100e1302504,0x93896e5350520d8101a07c3800]),
(0x21e2c1e4003e7898c039c00,[0x620a1857008a,0x4140c857300a,0x436052a2b804,0x61608a44a00a,0x6250408491cc,0x221a80e62124,0x4140ca45018e],[]),
(0x23c2c1a0486c71a80a70201,[0x60124c55058e,0x62a0623918d,0x4060d06510a9,0x531c4c6a501],[0xe6b16a4a0e629062082160002d,0x430d0569d4b4b841031e1c002e,0x620d0a3b4a208169731e1c0035,0x25186d5b02941007715f4c00aa,0xa1186162da03b928215f4c0115,0x64044473147480a35b5d780151,0x83044a638851ace9035d78028a,0xd7316742542080c520e1500541,0xe6b16a4a0e62904100e1500688,0x64a98b11d03215a00b85d806c0,0x9329883896d004642b85d80740,0xa730885a4c3284476808f00950,0xe530864ad023b4650808f00a82,0xa731ab398a3491000893380ac0,0xe531a531d68004692093380b40,0x640444731474b4a3581d580c09,0x46b0484acc12a80770c20c0cc0,0xa730485a4c12900768c6fc0d40,0xe530464ad003b42520c6fc0e80,0xd230465a5003b82550c20c0f00,0x820d8a089a65a40e29ded81029,0xa730c40a1271b44b28199810a8,0x462da611d0950dc0095d481112,0x440d8d10540714cb49ded8200d,0xc22da8388ce0052a195d482092,0xe530c940482594e36819982105,0x3328816384b014e96a1dd83090,0x61a882730274b5602a1dd83102,0x640044731474b4a3585d583800,0x4680484acc12a8677302603804,0xd200465a5033b8255302603820]),
(0x23c2c0e0606654a80e59200,[0x41028ac224ce,0x41024cc728a3,0xc315423a428],[0x64a8ad58ce4409810380fc0154,0x64a8ab69c68230410380fc02a8,0xa730a8590e930da10093280950,0xa730ab41c864b4610093280aa0,0x45b0496a0c72b94100daac0cc0,0x431d6a415824b4610388300d40,0x431d68530a910da10388300e80,0xd1b0a65a4e2439410102b00f00,0x43994e1056560d004b41401015,0x43994272c2c2a0604b41401029,0x3219216ad4c3b848014c9c1031,0x76b0c3511054adc10096ec1054,0x76b0ca1a0892b9610096ec10a8,0x84998d2916371d41009ec02504,0x8499856ac8e1a8e1009ec02608,0xd731683a923298410121302700,0x228d68230c971da10293083060,0x228d644198e4b4e10293083090,0x64804d591033b9812a82603801]),
(0x20f2f000199e3c3c6180cc0,[0xe20a1ca20123,0xe85098008d2e,0x413b8804b50a,0x413a14e18124,0x71206453029,0x1070a88073049],[0x74b1c640c4d5040522dfdc0113,0x97348c388c5584081a9f200151,0x77254520c4d58406431fcc0311,0xe3254312cac384046a0e1c2051,0x862d4730c4d70405225fc820d0,0xd3256a28c4c384047211742111,0xe4acc46a8ac38403120e282150,0xc6adc8398aa48824181a282700,0xe6858b52507314831021703003]),
(0x214ec324003e6393c067000,[0x412b1a719804,0x64400a17304a,0x8360022520a9,0x41031a7194c4,0x22014c723583,0x41614c7201a3],[0x753168299cd20c41025f840650,0xa3ada94118628c410388680740,0x859d2a6906c708c10145d40924,0x96396a6950730c41011bd80960,0xa231a542dc730403125f800a50,0x921d0c6acca70c410142200b40,0xe6b16a4a0e628c410121680ca0,0x93a8c8231ae584031143a41490,0xd320a33b98b011411249882025,0xb39068531cd484023147003081]),
(0x213ecc2400e64f839803300,[0x223b1a430065,0xc560022520e9,0xe100883331a5,0x70b0c522443,0xe20b1a428066],[0xd41d2e52cc101483131f94050c,0x76b1c352c41021242997540a05,0xa731a559c83121210199940b04,0xe6b16a0a507314831021541083,0x96b98b3a0a100c44518b703041,0x76290e6a481015631199783044,0x86b98b3248100c4551cb743081])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_40 : OK 14 L15.flatten (d14_1_40.map (fun x => x.1)) := bat_ok (by decide) d14_1_40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_41 : List (ℕ × List ℕ × List ℕ) := [
(0x3cfc0c781e0cccc000331e,[0x412812a3acc8,0x1201296c2b826,0x5098e853449,0x22500a65a12c,0xc5100e84b42a],[0xe69cc520c4102d486260e800c5,0xe6a507314831316102a0e400c7,0xe6948c58c4a4a0e101a16c0114,0xe68c4b5040941ccc2160580115,0xe6948b60c49520c101e16c0117,0xe68c485a8e1018a4625db00145,0xb6040d31d05239231296f40147,0xc58c49214ce41da1029c9c0154,0xd728e100c48598a4625db00415,0xc59d052040d339231296f40417,0xd52d852390100c473255c40443,0xa42dc3125a1014c72320a40445,0xa42dc5225a3118e10321080447,0xd5b123138e6504052210400453,0xc4a883114c76b90102d9080454,0xc6b9410148730c4942d5b804c3,0xb614ce40c4921da1029c9c0514,0xb6b8e653123104052210400543,0x9614c76a8831390102d9080544,0xd70c4101cc522d486260e80c05,0xd71483125073316102a0e40c07,0xd614873394100c4942d5b80c43,0xc5948930c4e41da1029c641114,0xa60c4b6a50731481039fa41130,0xb60c4e4148931da1029c642114,0xc5250730c4b69481039fa42310,0xe6ad4941cc520c4103217c3030,0x869ccb7148950c410321283110,0xd71cc522d4940c4103217c3300]),
(0x23c2c0c0206ef0a80e58220,[0x411a4c57300a],[0xe6b16951d0520c4101a07c0284,0x431d6a130a91a1c103488408a8,0x96b86a594e430901031d440950,0x331d88515626a4810393080a60,0x431d6a415834b4410388e00d40,0x3389c45a1a662541015a380f00,0xe6858b52507314831021743004]),
(0x34327c001987c3001863fc0,[],[0xe6094b6840929cc3410e8c0115,0xe491886840758c45329d040511,0xb6112651dc100c45435c400541,0xe6b107314831040b5260e0090d,0xe6094b6840929cc3410e880915,0xe6b0c522d431250101e1040944,0x2338e81a8810152d5b1fac0945,0x86396a4b4c10148311e114094c,0xc2396a494c74344100e0ac0954,0x64312a3840520c4b73584809c1,0x76b98b5250100c452195b80d0c,0xa624c52040d41dc312d7180d14,0x84a96e69483104073318880d30,0xd599442b123138e1020fcc0d44,0xe6b16a0a507314831021783200]),
(0x207ed82400ce1f8730c6000,[0x430b107280c4,0x2260ce62a004,0x43004c76b105,0x61608c728104,0x4360485301a7],[0xa731a9591073144100dbdc0918,0xe6b16a4a0e62904100e1400928,0xc214cb3a020734625248900a09,0x86b98b324622902051cb6c3081]),
(0x214e631007066060a06701e,[0x14c2a4830a002,0x94314121443,0x105624830a802],[0xe325445958740c41034e1c0c50]),
(0x30c3f00018183c3c679801e,[],[0x5320e102443229cd5b180c0055,0x531d09104032356a73180c0115,0x431dc3121256840a5b20dc0451,0x4338e848c456a9610320dc0914,0x96b98b50403114873215c00c30,0xa624c3135077040522d7200c50,0xa6192d40c477148102d7200d10,0xb731a7325052040312a12414c0,0xb7358941cc520c4102a1241b00,0xb62881038e3120a66a5c402045,0xb6114e38403119a82a5c402105,0xe6858b525073148310217c3003,0x63a50311481029cd5b09a03005,0xe6b02942d4730c4520217c300c]),
(0xfcf0e660663c3c6180000,[0x414012a230e3,0xe00a0644ac4a],[]),
(0x23c2c0c0206ef4a80658220,[0x22024c55306e,0xa030d823a428],[0xe6b16951d0520c4101a07c0284,0x952064719851356101d3bc08a8,0x5131c71a968499a1011e4c0950,0x92acec328436a1c10101b40a60,0x431d6a415834b4410388ec0d40,0x972ccc4348551c61008e280e08,0xb3a8857312243461019f200f00,0xe6858b52507314831021803004]),
(0x243e7c1006660c001e7b300,[0x126614413a808,0xa642989704e0],[]),
(0x603088c89a5fc0005efc000,[0x642a5420182d,0x64329220142c],[]),
(0x283e3ce00660c0c31863300,[0x2604a821cca],[]),
(0x66011813042f80171ebbe00,[0x62694810398a,0x430948d0314e,0x23135ca610a0],[]),
(0x660081c0fb3e7860c039c00,[0x622a1c14a880],[]),
(0x278283e080d9e00f381c0c0,[0x226006433948,0x83028c270585,0x416014443866,0x41201867206a,0x41181ca32c8c,0x64031c232827,0x18008d0651c44,0x830818651c4e,0x640b1ca31c40,0x64131c651c20,0x221b1c652080,0x83081ca3144c],[0x72912832dca60c410358e8005c,0x36292e29d62311a10208980314,0x7291883396a484031358e80483,0x3628ce2ace2484046a08980701,0xe6b16a4a0c720c4101615c0ac0,0xe6b16a4a0e628c410121900b00,0xa731a441d23304025959980b01,0xa730c4424e3689610159980b04,0x56998772d2450c410220700b10,0x76b0ca411257040312d6ec0b40,0x76b1ca4248530c4102d6ec0b80,0xe6b16a4a0e628c410121980e10,0x7721856ad2450c4101a0700f00,0x5311033b14b6a42e0090ec1025,0x6395244356c7284100d0f41064,0x6395c442dac4840a10d0f410a1,0xe6b16a4a0e1314831021a42610,0x86816a31483105893b9e183005,0xb70869394c4621410354a03014,0xa699c75b10448c4101601c3020,0x950864330ab6840e3a13d83021,0x9509a43158b1b8e10213d83024,0xb70989398a4184085354a03401]),
(0x603018d284d8036fbe04000,[0x22198a763880,0x64118a03a82c],[0x8280e64b0221b5ca22c7980115,0xe6b16a4a0e60948310218408a0]),
(0x60c060da0760030c806331e,[0x41380a67312b,0xa60a40762848,0x100119c962825,0xc5380226b12a],[0x359589235c1028c241d3180885,0xe6b16a4a02731483102188088c,0x961563235c2428c101d3180894,0xe6b16a4a0e520c4101a18c2380]),
(0x66010c11841f400f9f83fc0,[0x83688e153980,0x6408987501ae,0x8311d4e6002d],[0xa62cc321507708204b42181051,0xe6b16a4a0e628c4101219c1150,0x66216a71d2520c41034d2c1940])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_41 : OK 14 L15.flatten (d14_1_41.map (fun x => x.1)) := bat_ok (by decide) d14_1_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_42 : List (ℕ × List ℕ × List ℕ) := [
(0x23c2c1e0406ef0a80e58220,[0x430a4c57018a,0x183124c551c20,0x221a8c04918e,0x221a4cc700aa,0x411a4cc028ae,0x414b1c301945,0x430b1ca28126,0x2250c80619c9,0x6c0954931c40,0x1231018571c2a],[0xa4acc7138a343581011e10002b,0x3610ed7194812ca10247880780,0x3610ae699681254101c87c0b80,0x7289c8699645258100da340f00,0xe535653206c1248101ddc02144,0x5391c65a1a362541009a542700,0xc4a90b2382531c601359583005,0x658444721474b4032b1e143101,0x430d6a6b0a9121c101c8283104]),
(0x660007d03f0e1860c0ffc00,[0x620a5c54008a,0x432a5c142880,0x612890972880,0x4148ca40390a,0x854840363902],[0xe6b16a398a4189210221881403]),
(0x23c2c1e0406ef0a80e78200,[0x620a4c55018e,0x430a8ac2012e,0x411a8c071189,0x61128ac71924,0x4350404619c9,0x620a48a281cc,0x2260c06490aa,0x430a8a970184],[0xc535242b9681984101e1400b40,0x830dc969d855a841011a0c0f00]),
(0x6c000f019e66c0c079e001e,[0xa0518221b924,0x12a300640b0a2,0xa6500640b922],[0x3394c44a1c1031425b49ac0145,0xb20ca2619aa424e1039d1c0154,0x432d4311d85725010353200854,0xd62cae39943111210213480944,0xd62cae3994448c410213100950,0xe6b16a4a0e6290620821940c0c,0xb635c101cc941483128c201430,0xd4a0ce51d8520c4102de981940,0x17358b52507314831021a01b00,0xe6b161020e3128c4494e702045,0xc290c311dc95a1410354142054,0xc5a9c520c47325010358f8240c,0x64b9a10216c38c452297482450]),
(0x61810614c50e60f80039df8,[0x4350409431cd,0x616890a4b80c,0x231250a639a0],[]),
(0x23c281e0406ef0ac0678200,[0x221a8ac2240e,0x221814e2a486,0xac300223a468,0x60090a65204e,0x2260d2a33805,0x411b1ca2a406,0x360506510a2,0xc02a02369187],[0xa5a4a61a187235c100996800ac,0xe324e51ad82435410112cc028c,0xe2a0c44ad823b54100d2800688,0xd324e35a982438a10107880740,0xb41d25629a430dc10088880950,0xe2a0c44ad823b54100c8f00a84,0xb41d23629a2315c10105d40b40,0xb6a50c389c6290610299640f00,0x1381a25b0c94114e195f581029,0x53110371d8a5b4090891181031,0xe2a0c14ad803b5441889441111,0x820d4c4b8ad5984101c2b42054,0x75b98928c4a6a0810182782064,0xe38d014ad80135462919583101,0xe4888551d8642c61035f403110]),
(0x49830008b91e97e000bbe00,[0x128235c119440,0x221948d0212e],[]),
(0x22d2c0e0406ef0ac0678200,[0xa660ce813401,0x2218185524c4,0x33308242825,0xc5031a810ce1,0xc500ce8131a1,0x22028c34918e,0x22180ac224ca,0x22600c3510a9,0x3311824282d],[0x84b4eb51462730c10100fc028c,0x9291881acc269d410388600688,0x5438c75112b68d81009f780950,0x46a50a62ce2199c10160780a84,0xd2a16a230c910ce10388740c84,0x972cc8634e2191410148340d40,0x72a16c329a4189210391f00e04,0x7121ac3254520d61038a640e80,0x7424cb115a3231c10292501114,0x72816a419814b5c418864c3011,0x86396a214c911c6103482c3028]),
(0x60c090cc1ae70c00980331e,[0x4149d05728c0,0x41320e9038aa],[]),
(0x4b030008787e3ff01e78000,[0x4408ca6481ae],[]),
(0x6c013007807e3f3f1e78000,[0x8230c2d030ae,0x642880d730c1,0x43690a663801,0x82184c5639a0,0x8368805638c1],[]),
(0x660007d0c7300760c0ffc00,[0x620a5c54008c,0x620958970104,0x432850973080,0x61488850390c],[]),
(0x238ec320805ee3b018e00c0,[0x416192440067,0x41331a8180e4,0x41331a722503,0x4c0992438068,0x41331a720103,0xc1009071b1a4,0x223b1a648d00,0x460b1a8200e3,0x4c0046439928,0x83624c10384a],[0xb7358941cc520c4102943408b0,0xc438e95356428c4101a1480a60,0x8499856ac8e5040311dec00aa0,0xc535242b96830c4101e1380b40,0x53a16a4998468c410388e40d40,0xe6b16a1a5073148100a1a410b0,0x96290e32ca4384031359783003,0xe6b16a4a0e628c410121c83060]),
(0x48630009398ea79801c01f8,[0x41435c3324e0],[]),
(0x60c1501c041e700f9e03fc0,[0x432040d3b14e,0x441840a3b9ac,0x62204e05398d],[]),
(0x63014011841fc0301e7bfc0,[0x4418409531cd,0x821840e6a54c,0x441840d72989],[0xe6b16a49cc520c410221a80e00]),
(0x2386c160406cf0a80c70241,[0x60124cc504ae,0x1802992340447,0x606082a29126],[0xe6b16a4a0e6290620821ac002d,0x3480246a90b3b8c5131d50002e,0xe6b16a4a0e6290620821b000a9,0xb628c7724a803462091b08020d,0xe6b16a4a0e6290620821b40489,0x55188b6a58813861381f3c04c1,0xe6b16a4a0e6290620821b80541,0x750cac4b5c40ac483008ac0609,0xd525662a0e01882e6106480701,0xa191660044569d0c725e1c0825,0x40a1c6125476140d58dd780941,0x96354e59105384433020780950,0xa49982090657200b69dd180a90,0x7601a311489405ca32df08102a,0x53110371d8a5b52100906c1032,0x9509a4098ac58dc74013d810a8,0xa3a08c004456ac66724be41a02,0x648c4e6a0870302552c2601a40,0xb52466615043b4410383202150,0x72816a419814b48313864c2540,0xc439653288111c696808e02700,0x3110371d8a5b5211150dc2890,0xc329274382d1140b190944300a,0x56286e69d065a4440819443012,0xb638ea6a4a0320221908243050]),
(0x66011413041f100f3e7fc00,[0x831040a635c5,0x441840c534ae,0x82184055398d,0x441840d2b14e,0x432040e6a8ac],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_42 : OK 14 L15.flatten (d14_1_42.map (fun x => x.1)) := bat_ok (by decide) d14_1_42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_43 : List (ℕ × List ℕ × List ℕ) := [
(0x461f8003c0ce6778f0001f8,[0x620b58938106,0x43685093b006,0x221b58932907,0x2200d093b586,0x620b5883a4c0],[0x831daa080a44b1c312e038020b,0xe6b16a29128188e101a1bc0223,0xb629c7291a6080624a10880a21,0xd730a4398624a82042d5ac1069,0xd7290762cc520c410255801078,0xd624c571c8352c410220101088,0xe5a020698a43b0625257981089,0x752420434a462cc3139704108b,0xd62d07724833144102a0001098,0xd62483714c752c4102200810a8,0xa41c205948c4b462338c5c10a9,0xd7248361d4b31441021ffc10b8,0xb6b1073148372441029be81188,0xa5a062290204b4e66395901189,0xc7350720cc55244102e0301198,0xd6396a290203a0623260c81209,0xe6b16629109188203aa1bc1221,0xe6ad87189092982022942c1229,0x83a54e315ab20c41030a101238,0xe6b16a4a083398410161c41288,0x521d4b43820334624b20b81289,0xc6a16a49c83314410394d81298,0x9621ca31da520c4102d94c12a0,0xa62dc7299a418820424b9412a1,0xa41d6c70da6214410258d812a8,0xb4b1ae41c8331441029a041380,0x95218d29062080e65b93441381,0x83b94b314834b4410320241388,0xb41cc572483534410320101688,0xd5b94941c83314410319d41780,0xe6b128398a4188205aa1cc2801,0xa6b128188a4399610399e42803,0xe4a0a41894b398206b1bfc2821,0xd4394b39820188a44b20e82a01]),
(0x2252c1e04066f0a80679200,[0x41624c0538a3,0x4160cc0490aa,0x414b1c019945,0x12010dca2ac2c,0x411b08049945,0x180124c519c2a,0x410248a2b86c],[0x84b4eb514667304101009402a8,0x9331c83aca1511a3101a3c0704,0x36352e21ca64296100a1480894,0xa6352e594e640c8100a1480950,0x728d6851989708810353080a60,0x6231a75894e2a50100d2580a84,0x228d68230c971d410353080aa0,0x76396d518a9188810213040ac0,0x9231a74284e2996100d2580b40,0x85b8e9185426b0a03101d0100d,0x53110371d8a5b4090890dc1015,0x438d027198a5b4a900445c1031,0xd31103030ea595c90890dc1111,0x9308646b14b2b90101d3dc1114,0x75b98928c4a6a0c10102781504,0xc68dc53a54812cc1011fd01a10,0xc4b4eb10ca6721410100942260,0xe6b16a4a0e6094831021c82608,0x86396a214c919c4103492c3028,0xc5b8e92a8226a0603101d03101]),
(0x303f03c380e07f7ffe00000,[0x8208cc7580ac,0x2220ca602cec,0x43204a65b4ec,0x411958b3a086],[0x310405238e66250b53556c0093,0xa498a83ac8373041035cac0097,0xa498a83b5c41882062dcac00b1,0x3104052358732d4943956c00b3,0x31148d3996a6250103a17c0193,0xa4906d41dc6288205b1cec01b1,0x62a5683b98418820534b3804b1,0x62a0e41b4410316a4b95800c83,0xb6a922080a41a0e6638a941071,0xe6a9283b041018a41ae1d41083,0xa58c452352871cc10320b41093,0xa590683b5c6288204b1ff810b1,0xe6a92c41c41018a41ae1d81183,0xe6b16520c410250732a1dc1403,0xe5b52208083518a83b09341413,0xc6ad2208107314835388581431,0xd5a9c62a441020e41b19481483,0xe698a941d8b50c41011a183070,0xb51489435c730c4103202030b0]),
(0x4c0c0f39801ec0c079e0cc0,[0x83500a613921,0x149180a612c81,0x1492140612c61,0x644802233145],[0xb3a0a3125aa704062321980051,0x32b1a1019444b8e25a13bc0055,0xe6ad4520c494040661e18c00d1,0xd6146e39944484025a13bc0151,0xb21462619aa424e1039d8c0154,0x43158851dc958c410354340550,0xb424a10314670c47235f180851,0x54a1631314670407235f181051,0xa62dcd321252040311da2c1540,0xa72d8940c47314810358ec1700,0xe6ad4520c493840c32218c1811,0xe52da101cc522503130c201830,0xc2988311dc95a1410354342054,0xe6b16a4a0e6290620821c02430,0xb3a0c5225aa70c410321a42450,0xc5b94520c47325010358ec280c,0xe5b14102125234c311da2c2844]),
(0x23c13c207e003f3f1e78000,[0x83088a66816e,0x4309166680ae,0x6412dae30025,0x4359025734c0],[0xc3a5441a1a6288205b89a80471,0xe3b58b5250520c4101a02004f0,0x941cce5906568820628bc80511,0xa5b9873148100c49434a3c1803]),
(0x63010c28041fc0301e7bfc0,[0x8268d414b980,0x820a923681cc,0x64089aa70189],[0xe6356a49cc520c410221a81600]),
(0x670003d0659903306183fc0,[0xe80a40c23443,0x22480645b90c,0xe81a54013481,0x30910772922,0x41225c042c67,0x224240c1ace4,0x10748c040a84c,0x10710c044a82c,0x2240c0463927,0x64409400b8e9,0x1224040c1ace4],[0xb20ca2005866a9093b9e040055,0xb48ca87040c3288269c8840115,0x828d2b709ac3288101c8840154,0x32ad8d111265040e3a13c40851,0xe6b16a49483120e101a1e01504]),
(0x22d2c1e0406ef0a80678200,[0x4160c06490aa,0x626040a31125,0x185300623a428,0x2248dca2900c,0x41024cc50cae,0x41181492b986,0x4100dca2a486,0x411a8a903984,0x225192c2146e,0x1853002242467,0x6c080c552049],[0xe6b16a4a0e62906100a1d000ac,0x75090c48cad72cc1010354028c,0x56388d5992750d0100a1380950,0x6590e86944e4b06102922c0a60,0x62a4eb40da263941011d440a84,0x86346451965125c101c1dc0c84,0xc409a71a924299c102c5a80e80,0x77110c589a6524610159640f00,0x8638ea215260ada010c5cc1029,0x7424cb115a3231c10292501114,0x660cad71d2812d41010dac1a10]),
(0x630083c87b9f30006183fc0,[0x8340921038ea,0x441a541438e0,0x831292101d0e],[]),
(0x23d281e0406ef0ac0658200,[0x6c28022428c7,0x4160066510a9,0xc5181070b582,0x4118185224ca,0x5331a712501,0x41030832a8c9,0xa6180e813581,0x628da8110e1,0x180184e5524c2,0x22028ac2246e,0x1801954242427,0x36194241027],[0xc42d250b9a6228e31018cc00ac,0xc42d232b9a6128e10116dc028c,0x430d6a6b0a9120e1038828048c,0xc390a6589a3525c10211e80644,0xc41d25535c4305631018cc0950,0xc3a9045b9a5124c100d97c0a44,0xc399044b5c22ad4100d97c0a84,0xc41d23535c2315610116dc0b40,0x431d6a415824b4610388280d40,0xc438664a8a222da101c35c0e04,0xc3b8a64b44a1ac810211e80e80,0x658d812a0ea0088e6a45bc1029,0x53110371d8a5b4090891041031,0xb7098951cc520da10214a010a8,0x65918111d005146e6a45bc1111,0xb73589198e42a8410214a01150,0x820d4c4b8ad5984101c2b42054,0x75b98928c4a6a0810182782064,0x65b98928c4a6a08101c2782890,0x720d4c4b8ad598410202b428a0,0x5329875886e6a4810203c03030]),
(0x20f10f260600cc8f61180c0,[0x830ad8641402,0x22600c452c6d],[]),
(0x60e081c83a7fc0007ff8000,[0x433292103885,0xc4114090b46a],[]),
(0x20cd0ce60600c30f2941200,[0x411ad8429807],[0xa2358e2a50311cc102c2b4240c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_43 : OK 14 L15.flatten (d14_1_43.map (fun x => x.1)) := bat_ok (by decide) d14_1_43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_44 : List (ℕ × List ℕ × List ℕ) := [
(0x119c99dc3c300078f0001f8,[0x4158ce64a808,0x158c474a8c8,0x221ad46020e9,0x61008e642d49],[0x72998b22420438625349480289,0x6425cd1882061ca45a9e982209]),
(0x20cd0ce60600478b4940300,[0x6802dae09c82,0x2202d8639483,0x412ad8640c07],[0xb6254628c44720e1034284180c,0xc5b523120ee218a1028278240c]),
(0x307f07d80600e0e03effc00,[0x64095426012b,0xa410d6c50029,0x651112a6002b],[]),
(0x66011813043f801f3effc00,[0x441942a035cc,0xa351022031cd,0x851a982705a0],[]),
(0x2c31c3218182c182611328d,[0xe01b0a143524,0x169cc5425cc,0x33b0a922828,0x12050cc52056c],[0xd5b98848c452280131ded40131,0x7314897350b0086a0b0cc80294,0x83944d7312a2182b00c644048a,0x62a44162ce46a90e00dd54048c,0x83948d7312a0986b1009c8088a,0xe6b16a4a0e6290620821e40921,0x8539a41ac2c018a249de9c0a0a,0x7408a60a88c4b5cb00c6480a22,0x3399092ac015308d709b100b20,0x4494e60886b0350a730cc81058,0xc40c2a6a40b111c73141d01218,0xe6b16a4a0e6290620821e81222,0xc4b9a65a80520c4141def81230,0x150d88311cb124076941d01290,0x8498677308152c0d289b101821,0x5308e8035cc4a88b08c6481822,0xd2390a498ac02c2219de9c1882,0x371902014245316969c23c1a01,0xe6b16a4a0e6290620821ec1a02,0x81186e6b1645142901c23c1b00,0x2695070182a2312b70c644208a,0x20a4c5029046acee60dd5420c8,0x251cc50a00d7312b20c658240a,0x221cc50a00e6b16950c24c240c,0x230d49391ab4058e015d782414,0xb705062a92d38d841021d02430,0x91b58b03827418452286182448,0xa48c460058b411ae395d782450,0x629c4a2312d7200b08c6582482,0xc5b52321847438250286182484,0x629c445316e6a00908c24c24c0]),
(0xc3ca3db85e00080007bfc0,[0x8208d005a989,0x8208c094296c],[0xe4ad4d620c520c4101d9241a00,0x972d4c3b4c520c410219242600]),
(0x1f0133f980000f0f6183fc0,[0x64088e87016c,0x646082872ce0,0x834040c5b8e2,0x22190e872d80],[]),
(0x2c3143618180c1826113685,[0x23390a942c0c,0x830b1693a808,0x613a50402d85,0x54ace13386a,0x123090ab62807,0xa4ad8428866,0x83605493ac08,0x836250102cea],[0x6390a21ac086b92c0a90dc0168,0x74b9660888c4340550c0e001a4,0x74b96610c8c434255007980294,0xe6b16a4a0e6290620061e8060a,0xc380ad1ac88105267290dc0921,0xd120ac4a88609c0b1b86440a0a,0x912c6a6b0c47002829c2241150,0xd09c4e530a34980822dab81940,0x81186e6b1645142901c2241b00,0xb110a14a90660c0d3b86442051,0x269d654a1865006e2061e82411]),
(0x1f803fc7f83e1f1f0000000,[0x652090771801,0xa410ce871820],[]),
(0x2c3143618180c18261136c4,[0x830b16942807,0x646054942c07,0xb4a82428866,0xa4ad8430865],[0xd4312e218e30816550924c00d4,0x8394c27312d5914118211c0154,0xd4394c58c26380854892540168,0x5310e80b5cc4a80b188e1801a4,0x7314897350b0886a0312340294,0x208d69391aa4140e331d54040b,0x6381247350b0886a2b12340494,0x82a4ea589c660c8d004ffc0521,0xc4b9a65a80520c413a1ef8060a,0x7410a61a82c4b5cb10092c0622,0x8384c50288c4b5cb10c1d80823,0x3208e8519cc4816d095d180921,0x11192b391aa4140e1b1d540a0a,0x540147589c660c8d484ffc0b20,0xd128ae021862242b38de141882,0x15b8cd2a928388041b21b41a02,0x269dc5021862242b50de142083,0xb08da62a928388047321b42403]),
(0x704070106259a00339640de,[0x220314b31da8,0x223818b7350a,0x414016772986,0x4102ccc521a7,0x2201cc8531cb,0x22031c859ccd,0x22620076b966,0x2262c076a906,0x413a00c5196e,0x413ac0c5350e],[0xe6b16a4a0e62906100a1f00484,0x50314b20503119c74b5dd80485,0x542da76394648c41012164048c,0x7191c95b542330a10213300494,0x96a88260d0e594c101d30804a4,0x9111a7339435b0a10213300584,0x7425ac329c558c41011fe40650,0xd4a06e59142614c101d3080684,0x50314b20503119a93b9dd80845,0xe6b16a4a0e628c410121f40950,0x83b9455b52c30c41011fe409a0,0x953585720e458403119a4009c0,0xa49d045b1a570403119a400c50,0x30468209cd4b0e55a9f541025,0x669d2c7202a58c452021e0102c,0xd5b8ea40820614c91914c81205,0x2728695910d614c101d3081484,0xd4394c398a448c4102dee41610,0x6538a238d6823121035f241824,0x5639a83292758c41011fe41c10,0xb6844061dca414c91914c82025,0xc238cd4a8a838c4102dee421a0,0xc2a5475b5c830c41011fe421c0,0xd43866208204b0e55a9f542205,0xa6052d720e658c452021e0220c,0x812caa38dc623121035f242244,0xe1208d60d49594c101d3082484]),
(0x2c3143618180418243132c4,[0x83031693a828,0x1404ad8428866],[0x1598881b0aa381227341d00294,0x150d88311cb124072b41d0060a,0x7410a61a82c4b5cb1008d40622,0x442dcc31c02484aa68c2600b20,0x760d46214485b9a90808d41290,0x4118ec5b9a85142900c2601b00]),
(0x70407010324da0092d2c271,[0x40b14b31da8],[0x61ad896910a388ae0819b80152,0xa4386d5912c088e60152340194,0xd4394c30c2b49c85009ee80252,0x101d6e6a0ac3244450dd480485,0x4080c54092a6396768c1340494,0xd6388a08d28588e60152340514,0x550044619214396768c1340584,0x65086162da041ca9711b0c0648,0xa1258b70ca131c8d4012840650,0xe6b16a4a0e6290620821f80950,0x51218169d6e20cca48198809a0,0xb53123698e522041039f5809c0,0x32b0cb224ea6a041039f580c50,0x63ad895102d189c54019b41025,0x484686896433987515f541026,0xe6b16a4a0e6290620821fc102a,0xa0386d6104b424c70950dc10a2,0xd4394c30c0b49ca4089ec41205,0xd4394c30c0b48485389ec8120a,0xd5b88a40c40624c70950dc1422,0xd4394c30c4049ca40aded01610,0x1720e52316268cca4819881c10,0xc5b86d4a80831ca4089ec42025,0xc5b86d4a80830485389ec8202a,0x10096640daa61ca9711b0c20c8,0xc5b86d4a82831c85009ee82142,0xc0386d4a84831ca40aded021a0,0xb0a46a330a271c8d40128421c0,0xe6b16a4a0e6290620822002205,0x430467515c242d89681f242206,0x228d26411800a9cd59e1e42209,0xe6b16a4a0e6290620822042242,0xb608616b880328e84961ac2248])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_44 : OK 14 L15.flatten (d14_1_44.map (fun x => x.1)) := bat_ok (by decide) d14_1_44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_45 : List (ℕ × List ℕ × List ℕ) := [
(0x2c31c3618980c0826313285,[0x1215148301d66,0x69510a161d60,0x292ace33100a,0x69090aa03167,0x2b480a623943,0x1600a9c6208a3],[0x5621a409d221a80b7188d401a4,0x73148e4a1ab0044c1a8ffc0294,0xd2390a498ac02c2238de9c060a,0x7410a61282c4b5cb1808800622,0x638d4b495ac0044e4114740b20,0x740443239ac599490159581130,0x2594833998a4052d0386581150,0xb110ec099c850c0d495e141230,0xb625ae09d0610c850285981920,0x72988e6b163004495201081b00,0x1490e0114ca7356c1a1ee82049,0x658d2801dcc2054d289b142409]),
(0x70407010324ba0082b34231,[],[0x50314b2050311cce6a5dd80115,0x12a1231298021cce6add180251,0xe6b16a4a0e6290620822080482,0xd7316911548398811813ec0849,0x50b1402250311cce6add180921,0xb23025028e21a0ce6a5dd81025,0x219d24029012b0ce6add181209,0x1b1251290121cce6add181811,0x409d422a503030ce6add182029,0x3021412258511cce6add182141,0x459d4218585020ce6a5dd82205]),
(0x1fc1fdf87e00f0f1e00000,[0x8208cc7600ab,0x8208cc562ce0],[0xb525073344101483639a2400f1,0x41b1662b841020ea4b5e600483,0xc698a2080835a9283b93a01013,0xe6250208147314836aca801031,0xb610683b441018aa4ba1941083]),
(0x704070101a49a008291c21e,[],[0x542da763946484831021640113,0xe3ad09690c3608a1028e180254,0x732d856a548710231021640483,0xe3ad89234c341441028e180648,0x6431a9395c152c83101fd00650,0xe6b16a4a0e62906208220c084c,0x7719a34316921441028e1808a8,0x77188362169688a1028e180924,0x8338a1535893ac83101fd009a0,0x7219a34b0a872c41028e1809c0,0x439588734c34ac41028e180c50,0x762dc543429328831021641023,0xe62d091904d398a1028e18120c,0x74ad0a28586691c3101fd01214,0x74adaa0958643883101fd01608,0x3499076916e608a1028e181814,0x3499872356e41441028e181c08,0x14b9a83958652c83101fd01c10,0xc7088d3a169198a1028e18202c,0xa32ca7435890b883101fd020a8,0x91adae430c721441028e1820c8,0xa32c276a189291c3101fd02124,0x91ac8e620c7688a1028e182144,0x90b0a6535c83ac83101fd021c0,0xc385a933965428831021642203]),
(0x206d06e3050047e330c5020,[0x2202d0720cc5,0xe040cc272c2d],[0xe6b16a4a0e6290231022100228,0x94186d709853ad410117540514,0x9431ab538a3398810093200914,0x32ac474988d521c1031d141884,0xb325456088d38d0103888c2094,0x83888e68d895196101597c2444,0x52186b609cd3a1210299442504]),
(0x638007c0f9feffff0000000,[0x6539041438c0,0xa410cc1720e0],[]),
(0x2c3143618980c1826113285,[0x123010a162cea,0x55a5c119cca,0x2019d6543924,0x1404ad8428866,0xb285493106e,0x69010ab60547,0x801a5075302b],[0x83948d7312a1186b0049c0008b,0x37190201424531693b423c040b,0x83944d7312a2182b00c64c048a,0xe6b16a4a0e6290620061ec060a,0x7410a61282c4b5cb18082c0622,0xc380ad1ac88105267290dc0921,0xa118ec4b5c80142b1906580a0a,0x92ac8a6b0c3700470a06181150,0x15b8cd2a9283880460e1b41230,0x72988e02d834882d4289881850,0xd5b068094ca224077091f81940,0x861865004475b9a95104601a10,0x81186e6b1645142901c2441b00,0xb710e1618495340540dd802051,0xc428a372c49081a73105d82481,0x2419c36b1645142901c0ec2d00,0x53a08e031635044969a2143050]),
(0x233133218406f0f3000331e,[0x41281cd428c7,0xa0098e872c4d,0x22680a6521cc],[0x94186d7040c29d622297540215,0x62a467589846a901039d3c0254,0x9521ae60c452040732d5bc08c3,0x9431ab50c41018ee2154c40a05,0xe6b16a48c48398a10122181014,0xd70c874040a331222ad97c1015,0xb410663898a495a1039d441054,0x5725643840a6b0c31213281114,0xb6992838c4e230a102a1481214,0xe6948848c475b0c10296c01814,0xa2b5cc5a48311d01018e701844,0xe6a0cc5948a48c4101dfe41910,0xe5b5095040521cc3131f041b00,0xd70c87404065316512597c2015,0x5221a9384031198e52df482205,0xb21ca96040672143135ec02214,0xd5a4c74040522983139f282304,0xd710a740c46531610259682414,0xd60dca5840941487309a482430,0xd7190a48c4c5948101df882510,0xc539ab304084948311df383110,0xe6b16a48828398a41822243300]),
(0x704070106259a102395c0c6,[0xc1009282398d,0x4339a24a823,0x1203398819c24,0x11196c73504,0xc10092e6a08c],[0xd4394c30c2b490a011dee8011c,0x228d2c5110d385607181d80198,0x3052a7088858d8d29cbf00509,0xd6388748c255a8c01212340518,0xd0258b094ee411461889c00682,0xa0b0ce3aca8490620346180930,0xe6b16a4a0e6290620822140950,0x952c813b100695c311995409c0,0xd4b94c58c26410a011dec4102c,0x501166139833b5014a90dc10a4,0xd4394c00c8b498e1289ebc120a,0xe3b16a01869410a11343201830,0xe3b16a4984040c812b414c1910,0x16a5061b14272ce42817441c10,0xe4b08b6a041514c038e1e82144,0x609d042b163539a24808e821c0,0xe6b16a4a0e629062082220220a,0x44046c595a2324ea701ee0220c,0x6520e50b1221b5cb0106182282,0x5208295998040cee6a846022c0,0x922cce3b0a868c4102921c24c0,0x51218619d2a0b5cb0106202602]),
(0x704070103a47a00c273c318,[0x60339a242824,0x36a8c12384b],[0xe6a8c822d8938ca2080be40095,0xe6b16a4a0e6284831021f40113,0xe6b16a4a0e6290031061f80151,0x641d4968c2b63804289f080251,0x400d27698412b90b62a1fc0485,0x7324ab53102191a1039f70048c,0xe6a8c822d8938ca1008bec0494,0xd731693994820ca2080be40505,0xd731693994820ca1008bec0584,0x7324ad5218219161039f100648,0x42adca431a1498e3101fc00650,0x63b1021952d51161039f1008a8,0x651d6d4a18e290031061f80911,0x83046b628e96b804289f080921,0x5235814b96a418e3101fc009a0,0x229d8d5994e1a081025e20102c,0x3219055a8e2731a1025e3c1610,0xb4854868ce663804289f081811,0x3106c5b94d088a74261ac1821,0xe6b16a4a0e62906100a21c1828,0x26b0a65212719161039f101c08,0x1535c543164498e3101fc01c10,0xd125071958651161039f1020c8,0x959c66628286b804289f082141,0x511943720e45b1a1025e3c21a0,0xa0ad844b9a5418e3101fc021c0,0xe6a985598e21a081025e20220c,0xd628665b880088a74261ac2241,0x651d6d4a18e2906100a21c2248]),
(0x704070106a59a0023b54485,[0x61290e95380d,0x61510ee6a405,0x61215c969c0a,0x232a9276b804,0x14100d6571da4,0x232292e69c05,0x141280645b9a7,0xa0534eb23023],[0x60214d49c8c1942b7085800198,0x31d215206b209ac7145200298,0xd71d265958a400430922140950,0xb231232980d50447721f58102c,0x42b16a0984900dc76a05201085,0x96ac8103067538a8309954120a,0x6ace20b106538851a51f81814,0x14b0a312da8038c722a2281824,0xb0a4642b0c77284868086021c0,0x9221ae61ca10286b11a1b8220a,0xb224222b0c77280868c5a022c0,0xb1a4a0130c87282769080424c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_45 : OK 14 L15.flatten (d14_1_45.map (fun x => x.1)) := bat_ok (by decide) d14_1_45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_46 : List (ℕ × List ℕ × List ℕ) := [
(0x704070106a59a003395c0c4,[0xc00910e6a443,0x2050864599cd,0xa0916d71443,0x46a8c11b845,0x1a00916a31443,0xe0910652443],[0x40316a498e12b8626a05200099,0xe6b16a4a0e628c410121f8011c,0x61ad896910a395c11019a80154,0xe6b16a4a0e6290620062140254,0xd71d265958a400221921f80483,0xe6b16a4a0e62906208222804c1,0xa0b0c42ace04b8626a05200509,0xa18651d63139a92905c40641,0x1514e83258e5804323459806c0,0xd71d265958a4004320621408a2,0xd71d265958a404432022280918,0x102d43609063952d7105c40928,0xa0b0ce3aca8490620345980930,0x3321aa61d692082e2819a80c82,0x111da3499802394b2a1f6c1610,0x332c413a9006152d7105c41818,0xe6b16a4a0e6290620822301822,0x332c413a9056012d71052c1830,0xe4316a498a1390620345981910,0x12ad43609063812d71052c1920,0x651cad4258e580432062141c02,0x61a0e013161539a92905c420c1,0xa3310e2aced490620062142144,0x301cc1235824b94b2a1f6c21a0,0xd71d265958a404432022302244,0x61a0e513161539a901052c22c0,0x87152159d8a3004323459824c0,0x50a18651d63139a901052c2640]),
(0x704070105a57a0043764106,[0x22510ee2a40d,0x41490e53280e,0x41215c969c0a,0x414b8a722806,0x22238aa49c06,0x412292e69c05,0x412254571c06,0x222a9276b804],[0x4395887186d4a9610093300198,0x8694c44b067729610093300518,0x43956e499436b101009f900650,0xe3ad802182d408a35251ec0921,0x3321aa61d69209c10159a80950,0x8694c41b1227296101d2801610,0x6acce43027208a35251ec1811,0xa4b10e6ac4530ce40062281821,0x4115887192d1a96101d28021a0,0xe194c46ad474b101009f9021c0,0x74adaa2b064119c1022048220c,0x7225061b5825b9410145a822c0,0x6125a75a1841b9410145a82640]),
(0x704070104a59a210395c0c6,[0xc97086043081,0x803046e1292d,0x464858073504,0xc91398020d01,0xc20a5a04308e,0x1339a442849,0x1c03046442922,0x1043046e1292d],[0xe42ce9684a2600ca20c1c800b8,0x12a12312980219ab71dd180119,0x269d644b103538253008ec0483,0x8719634b1a53a824009b080924,0x9311a753963430220161b40944,0x429d215b100729a219995809c0,0x369d0113120728ab2199580c82,0x1488c538daa2218e02ded8102c,0x360965229a0324283b86481403,0xe6b16a4a0e6290620822381814,0x99a3231653a9c9409b081822,0x129d23221cb1354c01a2041824,0x9167139a3430ca4961b41c02,0xe6a1835a920218a209dd18201a,0x7089a542960325841b86482144,0x609d042b163539a91008ec21c0,0xa104eb1b1046b8c54821302209,0x74ada1331001a9c4289ab82281]),
(0x233033c199e7f00f0003300,[0x2240064328e5,0xe8080a622443,0x22400a61b8e4,0xe80806433045],[0xe6b16a48c48398a101222c0414,0x32ace9304046a902639d140415,0xc5a4ae509a730403410e980451,0x62a4eb189846a901039d140454,0x9419ae20c4c29d610296ec0514,0xb638aa6a48740c41018e940550,0xc7354940c473148102e12c09c0,0xe6b16a48c48214c101e22c0a14,0xa4a0ed599c520c41031dcc0d40,0xc5b9a9504062a0e311222c1014,0x9398a35840a411a2639d141015,0xe2a96c489a101cc3410e981045,0xb38ca64898a411a1039d141054,0xe2ad8d5040311d09218e941205,0x66a504704075b0a31296ec1214,0x8491ab30c4c3b8a102a15c1414,0xe6910930c475b0a10296ec1814,0xa2b58b7248311d01018e941844,0xd3ad2a419c311481031dcc1940,0xc5b9a9504053208311e22c2114,0xd531c84840521cc312e12c2203,0xd628ae5840740c49218e942411,0x4439a64840c29d631296ec2414,0xb4b4e85040520c46731dcc2601,0x83a92b6840311486731dcc3201]),
(0x704070105259a0100b540cc,[0x62039aa31029,0x600a5a63918e],[0x429d86505034b84d580e181205]),
(0x704070106a59a201395c0c4,[0x648864635c8,0x17194313488,0x41b5c62882a,0x1203398819c44,0x1a0204aa32c62,0xe205261a04a,0x8068c4652425],[0x641d4968c2b610a2039f08011c,0xe6b16a4a0e62906100a2140154,0xd4394c59483498e1101f400254,0x52056e61d265004868e1b80483,0x8714c43b16068d490891ec04c1,0x12a96c2090e3812d30c52c0681,0xe42d89698a13906202882006c0,0xa0463a963624a47345c40918,0xa1b12e59ca0311a81048940930,0x25a4854314670c27681f400c82,0x6a8484ac85604e670e1ec1403,0x2598a71b9246010d5048941818,0x6b023425443ac45339f081822,0xe3b16a0984940c850345c41830,0xe3b16a4984140c850345c01910,0x494e86a9646182370a2141c02,0xe0316a4984140c8569c6fc20c1,0xe4b08b6a041514c700e1ec2144,0xd62927239600990228e1b82244,0xc729a542ce1181223109902281,0x621d022b160539a908c52c22c0,0xd4a04602963604a471c6fc2601,0x13b56c710c32812a4091ec2640]),
(0x704070106257a0103764106,[0x22700863b52a],[]),
(0x704070105a59a011395c086,[0x67086443521,0x1208aa32dae,0x2719414b488,0x140684645b8a2,0x4535c129843,0xd50464598a2,0xe1194440c29],[0xe534ec18509300a45892540099,0x9311a7539634302028a1b40254,0x61952b3a8824302e681f7c0483,0xc4b42e31d0a180ab209254050a,0x64adc3434875302500a1b40924,0x1b02e3992d5088b2a1f4c102c,0x33ada6538894302028a1b41814,0x14b0a0135663b9041aa2301824,0x7191c9435665302500a1b42144,0xd72423399805088b2a1f4c220c,0x602ca9135813b9041aa2302244]),
(0x2c35c3618180c082611b2c4,[0x241b16a00928,0x2a4ad8400866,0x69228e059581,0x8150c404a16c,0x1412244059983,0x69510a061d61],[0x628c4b69d48491c1601f740154,0x65a920391ac28c414391ec1121,0xc5a86e6a0e6288202249c01901,0x53a08e03163504493362141a02,0x81186e6b1645142901c14c1b00,0xb32543130a4680e14391ec2085,0xb60d42098a83b9a02249c02405,0x72910110d4c5b809336214240a,0x240cc50914c5b9a901c14c240c]),
(0x2c19a1a0c0c060e030c45a9,[0x434316a3a406,0x416212a3ac03,0x16a0250328444,0x12a02d8328444,0x1831212a30407],[0xe6b16a4a0e629062082234002a,0xe6b16a4a0e62906208223c0052,0xc5a82e68107314831246481901,0xb601ae0a907314831246482481]),
(0x70407050625ba10239540c4,[0xc17244823003,0x29718e81b004,0x260244823983,0x29018e823983,0x1c13012341c82,0x1c1480c440867],[0xd4394c30c404948159ded0011c,0x61ad896910a395c11019740154,0x5391661b9200a1ac1292340198,0xe3ad890984040c856a88040682,0xe42d89018a1390626a880406c0,0xa0b0ce3aca8490620346200930,0x111da3499802394b415f6c0950,0x8694c41b1227282b3812800c82,0x8714c413163685493812800cc0,0x63ad895102d1b8a8101974102a,0xd4b94c00c26410a259ded0102c,0x509166039833b50912923410a4,0x121da301969129cc415f6c1822,0xa4b0ce42c4708c850346201920,0x72054b1b1267340828a150220a,0xe6858b5250731483102248220c,0x77054b33103201a928a1502244,0x651d0203121235cb28c14c2282,0x621d020b160539a928c14c22c0,0xb724ad430e11114600d21c2482,0xb124ad0b0c87288700d21c24c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_46 : OK 14 L15.flatten (d14_1_46.map (fun x => x.1)) := bat_ok (by decide) d14_1_46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_47 : List (ℕ × List ℕ × List ℕ) := [
(0x704070505a59a0103954486,[0x1c01254440c26,0x1708e822d2a,0x80708660b52a,0x1c00a54440c47,0xe2254131c43],[0x1a58d5a90e218a111dd180039,0x6246d5b8aa2090131dd180099,0x7054262da81a4c72922000219,0x51dc36212b134a13122040254,0x219dcb228c562029681fb80483,0x69d644b1055384608d1f804a2,0x23a1600a88c68cc971615004c1,0x7094362da8224c72862200603,0x72384d4a96130cac021dd80819,0x2321255b0e4729a11819ac0854,0x9688c352dc823027015d480909,0x64adc3434875302500a1b80924,0x14b0a0135663b90450e2300944,0x83b9415b52c3148310204809a0,0x672d2341c2d5008560a1b809c0,0x6996a4b025209c740d1ec0ca0,0x271c6b2142a634c9401fb8102a,0x25a0e00b0ca6b889196150102c,0x59da44944c5050670d1f810a2,0x509c3620cb215a7486220120a,0x360965229a8324270385c41422,0x3589852202a301a74b85c41482,0xe6b16a4a0e6290620822401602,0xe6b16a0a507314831022441610,0x599aa495cc2202710d1ec18a0,0x7191c9435665302500a1ac2144,0x720d4b2b1267342800a160220c,0x750c8b2982c7012868a1602241,0xe6b16a4a0e6290620822502244]),
(0x21cd0ce065803cfc060001e,[0x733088134a1],[0x52186b60941039a74259440245,0x9438ca5b0e100c4523602808f0,0xc588642994101d0e6a59441045]),
(0x2c0da0e0c0c044e030c50f8,[0x416200a3acc3,0x411b1693a808,0x224300a3a4c3],[0xd4394b624a3398810093b80514,0x62a848391c35b1a10253040894,0x72150250d6d4b1c1019f3c1904,0x438d424156d4b1c1019f3c2484]),
(0x2c0d82e1818044884940fc0,[0x604b1613904d,0x22028ec5a504,0x91b1616a847],[0x93a8cd58d0563881008dac0524]),
(0x207d07e3050067e730c6000,[0x430ad07200c5,0x430ad8538086,0x62584c72a004,0x61008e62ad0c,0x235888533007,0x230088542d87],[0xe6b16a491073144100e2240518,0x83948e68d8b328410259a40528,0x83a8c95b46229020639dcc0a81,0xb4b4c7428a418820639dcc1881,0xd70c87414ca62c410259a42428,0x95116d730c541c4100e2242460]),
(0x233133f018603c3f6180000,[0x20388835950a],[]),
(0x704070504a59a21039540c6,[0xc9708600b088,0x1c93046011c88,0x100488e132dcc,0x24858822cce,0x6488640b5c8,0x1708e832d24],[0x16090648da43ad4e0150dc0039,0x960d05009a732d4e205370011c,0xa299271010d6056e20c1c80198,0x5589c33212c2282d381a380483,0xe6b16a4a0e6290620062380854,0xe435853acc34a822011b100924,0x23ac2672880415a91b21b00944,0x9209a552161301cc38de1809c0,0x8714c43b163685491012a00cc0,0x47286b130283b4c9281754102a,0x73350c488032ad41711494102c,0x362c41029a7324a82385bc1822,0x484c438daa2a18e12dee81824,0x43350c48c413ad407150dc201a,0x3299883adae4a820111b102144,0x85846e131443b4c54817542209,0x360106489a72ad4e091494220c,0x70b44c02963324a44385bc2241,0xa234c938c202a18272dee82244]),
(0x608ce012c6860438a9010f8,[0x20a4c81b147],[0x430cea2b848625a102df240238,0x72314d2a5683386100981802a8,0xa7106513568618e10253dc0330,0x440d8b2b44649d41039ee004a8,0x358948235c5618e10253dc0a30,0x4329c82a46d62ce1009fbc0ca0,0xd13163321c92a8e10111f00d04,0xd4b16e31c62515010111f00d80,0x74314b28da4719210098181054,0x7514861b5024b1c102df241058,0xa4106b11cae331a10253dc1148,0x430d822a9683a5a1039ee01414,0x32894e21d0b331a10253dc1848,0x46a9c329d065b121009fbc1c04,0xe6b16a4a0e62906100a2481c20,0xc594881a8c23a5a1039ee02054,0xe4148651da35b121009fbc2144,0xc114861b50b49d41039ee02288,0xb3a5c6621aa2906100a2482340,0xe1948d524c862ce1009fbc2380,0xd4256538c823298103a2442414,0xb29da84b0445186103a2442488,0x7520c2624646b9610146282504,0x7220c362c4a735210146282580,0xb719a9620432a8e10111f02904,0xb199a261d2e515010111f02980,0x61b0e4425426b9610146282c04,0x6130ea42c83735210146282c80]),
(0x704070105a4fa0082f5c220,[0x22339a44a803,0x60094c95304d,0x22535c429803,0x41719444b403,0x416a8c41b805],[0xe6b16a4a0e62906100a24c1824,0x651d6d4a18e2906100a24c2244]),
(0x704070506a5ba2103954085,[0x23710ea49406,0x61238aa49c06,0x9098e8231c3,0x648864635c8,0x4719434b422,0x61010ea4b8a6,0x1c93006111c88],[0x961cc5181a44382b128ffc0099,0xa2a58b22043301a70b88040682,0xe42d89698a13906202881406c0,0xe3b16a0984940c8503464c0831,0x360965229a03242871c6580851,0x9167139a3430ca2a61b40854,0xe435853acc34a822011b180924,0x24858419dae280ca5a1f080944,0x494e86a9646182313a2140950,0x96ac861b027538a810198c102a,0xb6a4c7414035044e611dfc102c,0xd620e5028624982b7105cc120a,0x129d23221cb1354c01a1f81824,0x45a542185854180e69dd78220a,0x651d022b121235cb00c1542282,0x5509670998e40c0d49064424c0,0xe59ca620d2a6082d0209882602,0x92350c2b8e658c410299542640]),
(0xc3fc3061866c0c06183300,[0x15086431d25],[]),
(0x704070105a4fa0182f5c020,[0x226906a338a0,0x225106d718a0,0x225008d718a3,0x830a8ce2ac4d],[]),
(0x608ce012c68e2038a9010f8,[0xe35002273525,0x411812a620ed,0x1201a9813a04e,0x4100d096a987,0xe050c850b5c2,0xa3b8492a064,0x22480674354c,0x41031496a066],[0xe4314d19d69290410182b40170,0x872c69634a750480309afc0249,0x2385462380942da32b1d780289,0x440d8b2b44649dc1029ee002a8,0x33a58d7194512c810202780330,0x8698676244e515610104900d04,0x3620c9134e55a9c40054941029,0x1498a71b544431c202dec41049,0xa694e460d0b7192100981c1054,0x2498a71b544431c102decc1058,0x512cc3730876a1210292501148,0x430d822a9683a5a1039eb81414,0xe3316248d4d2150101e2481c04,0x812966190ae3b5810261d02288,0x71a0a662c8a735210088f82380,0x752066624456b9610102682504,0x72a06662c4a735210107002580,0xe68d663b089128a1021e4c2904,0xb199a261d2e515010112e02980,0xe598e52254c189a102099c2c04,0xb1a18251da9314810389282c80])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_47 : OK 14 L15.flatten (d14_1_47.map (fun x => x.1)) := bat_ok (by decide) d14_1_47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_48 : List (ℕ × List ℕ × List ℕ) := [
(0x704470106259a310395c086,[0x22601266910b,0x46025a14308e,0x64918173443,0xc00a5a460c48,0x93398819c44,0x1800ad2829c4d,0x2063522590c5],[0xb684a623983400e9128ffc0099,0x9690233a1c05144c59a2000119,0x641d4968c2b610a2039ee8011c,0x8694c23b1207288b08c2440682,0xb52503331a00b8e4289b0c0911,0x8719634b1a53a824009b0c0924,0x9311a753963430220161b80944,0xd6292723960099021961b80950,0xc2adc442847301a908dea009c0,0x8714c43b162685491808dc0cc0,0xa22dac70c202a50231dedc1019,0xd4b94c58c26410a201dedc102c,0x5011660b9823b5091a8ffc10a4,0x13888c28d4b4990d039ebc120a,0x77054b2b103201a911a1501602,0xa234c938c202a1825b9ee81814,0x129d23221cb1354c01a2001824,0x609d042b163539a91008dc21c0,0xa014eb0b1026b88919a150220a,0x651d022b121235cb00c2442282,0xc6846752dc8280c91114882482,0xb0a4ad030c87288718928824c0,0x64052c6b8a4381631288942602]),
(0x283d872303018063a0670c0,[0x225a8033b086],[]),
(0x704070106a4da0183d6c041,[0x646a8c113805,0x2270c0a4b486,0x64028ce2844d,0x64535c111805],[0x429d215b1007194d1899580252,0xa1255b0e47194d1899581812,0x672d2341c2d508042b21b81822,0xd1852e41d66508042b21b82242]),
(0x21b01bcc1b1f1f60a004000,[0x64118a703028,0x832858749802,0x41220a903866],[]),
(0x2c3183e19980c0c36183300,[0x41580a61b944],[]),
(0x704070106a4da0193d6c001,[0x836844a338a0,0x835044d718a0,0x646802a338a2],[]),
(0x704070107a47a00c377c100,[0x820a8c32b5c0,0x8d10caa02c26,0x14410cad72c20,0x820b5c329940,0x83535c10184b,0x22228ce6a465],[]),
(0x383183c31b011063a667000,[0x1615086431407,0x222adc721803,0x835954160049,0x14b100643b026],[0x65a8a44b8ed60c410221680340,0x8490eb619cd50c410156c00c50,0x75a9042b58648c410388781450,0xd5b12431d45404031392a81c10,0x732145625ae584021908342111]),
(0x704070107a59a003397c0c0,[0x416a8c30388b,0x837194103449,0x22339a302888,0x836a8c103845,0x831194e6a420,0x411994e6a080,0x64128cd0142e,0x41228cd02c6e,0x1cd2092652061,0x221b9a652080,0x830b9a60244a,0x640b5ca01446,0x41719444346b,0x22235ca02c66],[0xe6b16a4a0e628c410122741820,0x3221aa49dcc304025959ac1821,0xa62123699c4389610159ac1824,0xd71d062ad8a48c410122742240,0xc539a449d03304025959ac2241,0x41b92c6990a389610159ac2244]),
(0x2c0d8ce16180c0b0196031e,[0x412b16a3a408,0x222a8ec5a506,0x412b16a424c7,0x5118e85382b,0x14032c41224a3,0x41500a662169,0x225152c31c0b],[0x6288083b9a12316352521c0055,0x768900290291998e52df5800a5,0x740443239a02b1665259540145,0x72150252dc61b121035f3c0544,0x6288083b9a12312a1ad21c0885,0xe6906c5994911d010159880a14,0xe6906c5994911d010159900b04,0xb338e34b482530a10212801884,0x84b8c752da361481009f941940,0x9430c71b56a71481009f8820b0,0x569dc45b10a48c41019f5c20d0,0xe62ccd21d05484031295042430,0x92adc4530e640c410361f42450]),
(0x283d932383018033e01b300,[0x2a0088332d85],[]),
(0x2c4d88e16120c0a019e001e,[0x1650286411921,0xa05198122043,0xc95a80221423],[0xd62cae3a12430c41028b701910]),
(0x383143c19981c030679b300,[0x415a92428066,0x644b04b42807,0x2252c6432405,0x2b008642a926,0x1620a92428066,0x41594061b944,0x225a92301486,0x645a5423802c],[0x7408642b9ac599410259640254,0x75a888715ac30c410248780550,0xc5994938c4d71481021fe40d10,0xb335093948a60403139f380e10,0xa4a18b3148e68c4101df941a10,0xe62da849cc3114810295082103,0xd2a48e3b103104065a9f5c2141]),
(0x2c0db0e2606030f0180331e,[0x107080c55384b,0x22500e84996c],[0xc5a82e68128398a41886480055,0x72150250ccb6a581039f3c0254,0xe6b16a4a0e520c4101a25424c0]),
(0x383107c31b011063a667000,[0x222adc721803,0x225a8a338086,0x640304b428a9,0x41014c722dc3,0x1400ac833b046],[0x65a867220ac704024b482802a1,0x43ad4d618ae404031253280e40,0xa5a187315cd20c41025f901a40]),
(0x704070107a4fa0082f7c200,[0x62099444b9a0,0x620a8c42b9a0,0x620a8c4281cd,0x620b5c4500c5,0x620912e500cd,0x221a8ce2a48d,0x6220406525ae,0x411994d710a9],[]),
(0x704011105a46240c2f5c200,[0x1460a48e6a040,0x1245050d1180e],[0x75a5ac2394641461009fd01380]),
(0x708061d0c2b1c02071381f8,[0x620ad283018a,0x620b14b480c8,0x625840a638c8,0x620b1c958106,0x624040e5a92c,0x23121404b96c,0x620b14640169],[0x9718e54314d20c4102d3780cc0,0x55198969dc820c4102d3781c80]),
(0x710043d181678370981b300,[0x22720892b006,0x60610293b84b,0x417012333088],[0xd4b94c1990429c2b009ed00055,0xd4b94c31d031040b215ee40071,0xa58d864b9a4284023a22480851,0x971d06629a520c4102d38c0d80,0xe6b16a4a0e520c4101a25c1880,0xe6b16a4a0e628c410122601890,0x662568534e520c41038b0c1980,0x76a1265b14520c41038b781c80,0x6625a852ce310405238b181d00,0xe6b16a4a0e520c4101a268220c,0xe6b16a4a0e62906100a26c2214,0xe6858b52507314831022702230,0x7425865b54520c4103a2582580])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_48 : OK 14 L15.flatten (d14_1_48.map (fun x => x.1)) := bat_ok (by decide) d14_1_48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_49 : List (ℕ × List ℕ × List ℕ) := [
(0x708044d062b95020791801e,[0x410314b49905,0x92b9811a044],[0x7238cd494225310058ddf00035,0xc51d28315ae58c4101218c003c,0xc0a4680396d51cc229124c0225,0x762dc56a92640c41012164050c,0xe6b16152507314831022580950,0xb51d88699c428c4102539409c0,0x76a12532d8a20c41038b9c0c50,0x8531ab338e919481009fcc1680,0x562167525a620c41038b7018c0,0x3539a9330eb41481009fcc1c20,0x55198969dc820c4102ce1c1c80,0x66a567531017148310225821c0,0xa214c24b82d3b10058ddf02205,0xd7052a31d6860c4520218c220c,0x762d454112e68c4101a1642450,0x46ad2a3218538c41038b9c24c0]),
(0x708064d0e299c020599801e,[0x41020cb730a9],[]),
(0x708061d0a2b1c02071380f8,[0x411a0cb4b00e,0x41180cb73148,0x411ad2853006,0x60138ca49428,0x601292e3142b],[0xe6b16a4a0e62906100a2640134,0x1488c538d444300b6b9ed00229,0x250dc66256569d0101226c0234,0x25a0e00b14d710653261500829,0x5218269d61710653261500909,0x26b0e542564519c100e2440928,0x9439435b5873148100a04c09c0,0x9718e54314d20c4102d3800cc0,0xe6b16a0a507314831022601620,0x3639a93a90b3148100a04c1c20,0x55198969dc820c4102d3801c80,0x550861219274300b6b9ed02109,0x658d222b94c69d0101226c2114,0xa4312e3ada13148310226021c0,0xe6b16a4a0e62900310627c2209,0xe6858b52507314831022802214]),
(0x704071107a47a008275d200,[0x225006e6a485,0x3138a921c2a],[0x3221aa49dcc308a102d9ac0154,0xe6b16a4a0e62904100e24c048c,0x83a9cc125a530d61011fb8060c,0xc2a928339a710d61011fb8208c,0x5535c742d83118810260602244]),
(0x704070107a4fa018377c100,[0x221912e680ca,0x2220cad70146,0x440b5c3500c5,0x820a8c3281cd,0x411900a315cd,0x2220c06525ae,0x430912e680ca,0x6220406525ae,0x4130c0e2292d],[0xb53122698e32b881021f300113]),
(0x36026610383e7860c039c00,[0x622850972804],[]),
(0x704070107a4fa0183f7c000,[0x221b5c42a8c0,0x4450c2d018ae,0x836882a338a0,0x430b9a449940,0x23209c65240d],[]),
(0x70c060d06299d02059180de,[],[0xb2b10e4a8646844601de1c0035,0xe1b14b220a96844601de1c0115,0x640c822a4203b5ca5b21e40125,0x1301253a86412da8639ed40225,0xb434ae48d446180111de1c0825,0xe5346b215096180111de1c0905,0xc6b8e652d04484031161200930,0x84ad4d1b1c22040639577c0931,0x85112d1b982598e101577c0934,0xd72126230e55040312df640c90,0xe6b16a0a507314831022681620,0x6628ed2b92440c4102df641850,0x518141224c712da8639ed42105,0xa4312e3ada13148310226821c0,0xe6292d3ad06094831022542203,0xe6b16a4a0e6290620822782205,0xd5850e3312750c45202254220c]),
(0x70846190c2b1c12071301a9,[0x3120cb4858e,0xc4044339969],[0x72094b2b0ce0b5201a21600035,0xb30987728850b5201a21600115,0xa4b10e6aca610c8101e200012a,0x5711096ad461898009e2000131,0x62384d40d2061cab505f540138,0x969c664298b291c0089edc0151,0xd4b94c58cc8214e1009edc022a,0x1488c538d44621ab039ec40234,0x65a5442b0ee68443022160082a,0x43a5867296568443022160090a,0x90b46a218a7430405b9ec40948,0x661d4958da8291c0089edc1031,0x56894321d895a0c17020641051,0xe6b16a0a5073148310226c1620,0xa214c24b82d6200b19ddf01680,0xa2b4c938c24430405b9ec41828,0xd7090732d49191800962781841,0xe6b16a4a0e62906208227c1848,0xc3386d4292b214e1009edc210a,0x55086121927621ab039ec42114,0xa4312e3ada13148310226c21c0,0xe6b16a4a0e620c410162782206,0xd298ec4a86442c4e082064220a,0xd70d0732d492902c00a27c2214,0x2095ca698896200b19ddf024c0]),
(0x610cc315870640709803fc0,[0x834802271d8a,0x41024ec50c88],[0xd4a98b1990429c2e009ed80055,0xc30da85256429c2e009ed80215,0x82154619c496040b6b9f240251,0x7514861a04962da1039f240254,0xd7214c4acc31148101e1e00270,0x910d44314e86040b6b9ecc0291,0x2498a71a88862da1039ecc0454,0xa29927188886040b6b9ecc1051,0x972166634e31040522a2541083,0xe6b163525073148100a2701c40,0xd725463ad031148103218c1d00,0x550c44324e862da1039ecc2214,0xd7292862c673040520a2702380,0xd5a1c6624e31148102a254240c,0xe69d684a8c31040523218c2980]),
(0x704051105a4f24183f5c000,[0x4130da471409,0x221b8a44a806,0x41719441b409],[0xe534cc215093ac4100d250041c,0x2498672a98d7110102d3dc042c,0x622d43695c84b0e100a1c80924,0x41b16d498a8128e10382840c24,0xe3b4cc220a252d2100d2501428,0x81b944695664b0e100a1c82144,0x84b9446aca71b0c100a1c821a0,0xd3b0692a8c27110102d3dc240c,0xd73069299483904102d3dc2428,0x86956349984128e10382842444,0x8115634b0c76a88103828424a0,0x2614c7221ae52d2100d2502608]),
(0x704070107a5fa0103f7c000,[0x626902a338a0,0x43710c153520,0x62091c62812a,0x620914d480ae],[]),
(0x704071107a47a018375d000,[0x225100d198ae,0x41238a332540,0x221912e2980a],[0x5535c742d83118810260642244]),
(0x7080661038bf58278f06000,[0x22181c569c86,0x22180ee510a6,0x8503989120e3,0x6271d412b404,0x2010ce55388d,0x8571d0913001],[0x8714c462c6d3882052528000a9,0x322cce6150d388205252800829,0xe6b16a4a0e620c4101628c1700,0x4439866ad45080623a604c1841,0xa32d886b885080623a604c2281,0xd2a1875a4ca20c4103a2882540]),
(0x704052103a5f28103f3c000,[0x41311a34940e,0x61238a24a806,0x237194223409],[0xe6b164525073144100e2880928,0xa498a72316e1b441020fdc0c28,0xe6b16a225073144100e28c1610,0x72216d5258e3144100e2882148,0x73216d531252384100e28821a0,0xa430ee6906b4944101a20c2428,0xd3b0a322cca4b841020fdc2448,0xd4b0a32196e3a841020fdc24a0]),
(0x704072107a4fa0102f3e000,[0x61128c0239a5,0x221a92e68085],[0xe6b16a4a0e62904100e2842248])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_49 : OK 14 L15.flatten (d14_1_49.map (fun x => x.1)) := bat_ok (by decide) d14_1_49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_50 : List (ℕ × List ℕ × List ℕ) := [
(0x27c1fc9c4b02747c000000,[0x43299013ac80,0x43204083b0a6],[]),
(0x700c7010e259a0133fe0c00,[0x1a22840b23143,0xaa181a222c2e,0x836a8c513801,0x1a51814132c44,0x1422840b19da4,0x4a6816119ca4,0x220298b234e3,0x51a8c40b5c2,0x65035c4128c1,0xaa680645b822,0x2252c6d3b0a0,0x640142a73446,0x416ac6a01cac,0x22034eb1a984],[0x32194959d8d284024387880341,0x9718e54358a20c4102c86804b0,0xa21d886acc548c410392c40690,0xd6254832dc7284031121681380,0xd5b989320e450c410154381430,0x5419846acea48c410392c41490,0x84b9446aca76040311a1c81680,0xd4b14459cc3284024387881901,0x762125339aa20c4102d8a41c20,0xd7308931d4828c4102d3b82430,0xa2b0ee434c920c4102c8682490,0x449d8b321cd50c410154382610,0xa2b52c3390720c4102d8a42640]),
(0x138258043a0f980000c61f8,[0x623040a4b4e8,0x4132543438e0],[0xe6b16a48d0731441010fdc01a8]),
(0x7080a4007cb8233c99180c0,[0x220350b224c3,0x220192b1a1a4],[0xe3b16a1a4cd4148100a258003c,0x83b8ad62d4648c41011fd0060c,0x4321cb69ca960c4102997808b0,0x622d4d2b909384031321c80b80,0x8694c75918e48c41028dac0c50,0x54198d59c8970c41028e280ca0,0xe6b16a4a0e6288241822880d80,0xe6b16a48d073148100a258104c,0x44a1cb3b58628c410299781940,0x3539a662d0939481009fdc1c20,0x54998d3adc820c41028e281d00,0xe42d8d31d4428c4102530c2380,0x83b88d62d4648c41015fd02450,0xa2b126220eb68c41038a302490,0xa5b126411a538c41038a302540]),
(0x708024d060be533c9900c00,[0x4e395211a004,0x412b9871a404,0x2271d092b004,0x413952c1a00e,0x41715201b107,0xa201d01231c3],[0x5321c76a48a60c4102d84408b0,0xa498a722dcc68c41020dac0c50,0xe6b16a4a0e62882418228c0d80,0x5521c74b58620c4102d8441940,0xc3b5ca4a0a620c4102d8442380,0x74adca230cd28c41021fd02450,0xe3aca92194c68c41020dac2490,0xe62ca9311a750c41020dac2540]),
(0x704070d07a59a0103964c00,[0x1238aa49c62],[]),
(0x705072105a47a410273e020,[],[0x3221aa49dcc3144102d9b40158,0x32350c2b8ea124c102d9b4018c,0xc535c3120e42a4c102d9b4041c,0x5539a3231674a04101a060048c,0x5539a3231674a04101a06404c8,0xc539a449d03308a102d9b40914,0x5535c742d831112101a0600950,0x5535c742d831112101a06409c0,0xa2b163139a74248101a0640c50,0xa2ad874b5c32090101a0640c84,0xe6b16a4a0e6290620822840cc0,0xc438cd1916929d4100a2801610,0x96996c5388838ca100a2801824,0xd4b88c2996819d4100a28021a0,0x86116d538c93946100a2802248]),
(0x708060d0a0b74338a901c20,[0x22239882a407,0x2271c092b064,0x223b8092a064,0x222398828127],[0x5321476248e5b46100984408a8,0xe6b16a4a0e62906100a2441848,0x75216d4b1c62906100a2442288]),
(0x704070905259a001396484d,[],[0x2198a871c8a5b52c082060011a,0x629d6d7208950c41032200011c,0x659cad72448504830322000152,0x1509c56212b234c700e27c021a,0x129d23221cb135460321fc0254,0x5428490b5cb030e620c204042a,0x55304b191a10392641ddd8048a,0x948c599ae4292219ddd804a2,0x6956a4b0e6209c808c20404a8,0xe5b1aa49c8830c2510226404c2,0x70b46e0144b320895322000641,0x428d27099cd02d481321fc0845,0xc515c209d2d02cc820e27c08a1,0x51dc46212b1b4a608a2500914,0xd4b900504833944b3322000924,0x1331a43aca81b92a00a2500950,0x83b9415b52c3148310206009a0,0xd4392050c413ac8533220009c0,0xb86d3a44852c853322000c50,0xb2302502922199ae41ddd8102a,0xe6b16a4a02731483102264102c,0x95a9a5009c80b0e620c204108a,0x595aa499cc220e208c20410a2,0x312d4c2b926411a101ddd810a8,0x71b42e02c85324485322001205,0xa614c0235cb4a0e208c2041422,0xc32dc342922291a101ddd81428,0xc714c0411a15a92219ddd81482,0xa3158022ced489c808c2041488,0x66a18e09483129275820601601,0x3b1a512cc82392a08e27c1610,0x1b82d3a0895144b3322001814,0x2694ec0392a0acc820e27c1c01,0x16b98831c8a58d251020601c10,0xe2b56730483024485322002025,0xe2a0661352c09c8a58206020a1,0xe5b4a730c410208953220020c1,0x5589012392a634c700e27c210a,0x359d01125c5235460321fc2144,0x543160234c71392a08e27c21a0,0x7690cc0b92a02ca818a2502205,0xb504ee414831352c302060220a,0xa4810e6ac8530c413b2200220c,0x7311ac0a8ae0212b18a2502241,0xa4012e6944b304833b22002242]),
(0x383143c99981c000679b300,[0x414adc6200a3,0x4b5046432405],[0xd5b089718ea284031212a80550,0xd62dc75212310404298b742141]),
(0x383113c39b014033e603300,[0x2231d4b710a0,0x470adc6180a4,0x161388642a806,0x1625002429c66,0x162504a619c04],[]),
(0x21cc6ccc63797c00800001e,[0xa63a58220023,0xa94184121c03,0xc511d0961020],[0x73212c10c8a2b5c102c8340454,0x73216c29143139a10248a80544,0xd62d09214ce38c41028b741850]),
(0x21701bcc1b1f1f60a004000,[0x64114c703029,0x22311c83a403,0x41224c82b860,0x22424033148e],[]),
(0x708064d0e09f432c9980c00,[0x1c22848349c08],[0xa620e36b8892840232d97400b1,0x4439866ad4548c4101e04c0590,0xc438cd22d253840312a2802290]),
(0x270db0f060610030618331e,[0x1093ad8220023,0xe802c411a544,0xe80a54b0104c],[]),
(0x30c03c0a05004f8f0003fc0,[0x43205c069d0c,0x2362d0269c80],[]),
(0x381d87c3c3018078f039c00,[0x8552c6238026,0x430b0ab48148,0x435040c2a564,0x14b0918330045],[0xa4ad07315ae20c410322240e20,0xe5b14941cc520c410355ec1e00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_50 : OK 14 L15.flatten (d14_1_50.map (fun x => x.1)) := bat_ok (by decide) d14_1_50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_51 : List (ℕ × List ℕ × List ℕ) := [
(0x20ed0ee60600c3a731a0020,[0x2222d8538cc0,0xa62094c58c01,0x460950b2006c,0x4132c0419ca8],[0x4498a76394368961021f402414]),
(0x21f01fcc1b67730c9800000,[0x2229883480e8,0xc53898448061,0xc511c8303029,0xa611d0918024,0xe62898408069,0x8331d4c0aca2,0x4131d09180a4],[0x74194c5b5c520403125f2808b0]),
(0x30c2191804888b4be002de0,[0x222398740c0d,0x22431c321c0b,0x222200e60dab,0x414100c71d6d,0x414100e61dab,0x412200c70d6d,0x800b58b71502,0x41720e368184],[0x26b96c38d4921501019f400858,0xb19c88494cd539810088680864,0xb29c4848ccd539810105a808a4,0xe589a92150c38d41019f402184,0x722c6d53988494c10088682244,0x712cad5398848cc10105a82248]),
(0x20bd0be606005cac271c000,[0x41331640146a,0x8332d8201428,0x223316451469,0x22614c302c89,0x6402d8139448],[0x760c4d311254394102dee01814,0xc388644b4c54040e52dee02411]),
(0x21e23830023e87e03039c00,[0x12268ca473001],[]),
(0x1c310cde1980303079e001e,[],[0xe6b16312928398a10122900054,0xe1ad0101caa125a6231e4c0055,0xc6a1c102cea31483126258005c,0xd621c312ce5228c10262580074,0x372d0621ca96a841031e4c0154,0x55a123119cc51c81035f000454,0xc52da52250100c473384100703,0x55a123119aa610e1039f000854,0xb4b507329c520c410321440c40,0xd621c312d252194101e2580c44,0xc6a1c102d265148311e2580c50,0xd5b1452250730c41038b280cc0,0xd731641a9262a0e2081a50180c,0xa43963130e5219a102538c1844,0xe6b1620a928398a4181a502830,0x853961030e66948312538c2850,0xd6392101cc312d4522217030c0,0xe6b16941cc520c4102a2943800,0xb4b507329c520c410321543840]),
(0x161d861f00c0071830ffc00,[0x430ada960104,0x4158c8548188,0x2258d8540089,0x16208c8548188],[0x6410a7081896b94312ce28002b,0xb429c7081862b4622251740429,0xb5358e20cc541c410261c00618,0xa61d0b081ae29062325fcc0c21,0xc69dc820d692a84101a2880c28]),
(0x170dc31f806003001863fc0,[0xb0a48342847],[0xb4306d7040a214c911c8ec0115,0xb4b08d70c4a298e10208e40314]),
(0xc3e0ff80186303079e0000,[0x221b1402a086],[]),
(0x601c8c09426fc0006f78200,[0x2312546010ad,0x620a9260148c],[]),
(0x601c9803c0ff9867ce00000,[0x623848553406],[]),
(0x601ca80e034f180031c01f8,[0x620a1a750126,0x411a92801ccc],[]),
(0x20ed0de60600d8b40738020,[0xc208c850316a,0xc20b16550083,0x22298032296c],[]),
(0x20bd07e606005cac271c000,[0x22614c402c69,0x83598a203028,0x222316602465,0x640ad8532040,0x41618a302c8a,0x64594c23b020,0x412140c3246b],[0xc5a848398a41b9a102482c1824,0x5621a939963510410388a01844,0xb6094531d032040e6a482c2411,0x5609c65a4e3504046a08a02601]),
(0x20ed0de62600d8b80718020,[0xa61106b0202c,0xab198e809002,0xa402d8141847],[0x9214ce51d831350102df400154,0x760c4d3112572961021ee002a4]),
(0x640c8604a136e0e000ddc20,[0x224906562140,0x2248c856a140,0x225106562120],[0x1530e8024cb1b9a22912340245,0x349d6628948235c1031d3c0704]),
(0x20bd0fe28600ccac2718000,[0x831180c5a025,0xc21840c2a88b,0xc408c0c2a04b,0x220186453165],[]),
(0x20bd0fe08600ccac2798000,[0x22215860286b,0x64589060b005,0x226192a21403],[]),
(0x20ed0de62600d8b40718020,[0x22298032296c,0x16530c8101c48,0x222992c1a88b,0xc20954058d84,0xc50050b60c82],[0xe53167310624a0a10353801818]),
(0x6c000fe079e0f0f01e78000,[0x83088c5581ca,0x640b94b28046,0x62090ce480aa],[]),
(0x1fc99cfc7c018070e00000,[0x2238c8502cca,0x85080c75a062],[]),
(0x650c8304619ef0b00003fc0,[0x22225070346a,0x223a5046806c],[0xb1a588135c53288101c8e00154]),
(0x644c8304613ed0e0007fc00,[0x41225050346a,0x412154903068,0x49095446006d,0x450a5046006d,0x1222840c229a3,0xa24840d1a184],[0xb131076b86a214c1025d3c0154,0xb6086e21d0a694c1025d3c0514]),
(0x407d18303b307867ce00000,[0x2230c853b40b],[]),
(0x2c1da1e4c0c060e000c61f8,[0x430b16938146,0x435040c41d2b,0x2250c0849d6c],[]),
(0x20fd0fe60600f0b31878000,[0x450988c4006b,0x8330981028ab,0x221994c58085,0x412910b600c3,0x640b166500a2],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_51 : OK 14 L15.flatten (d14_1_51.map (fun x => x.1)) := bat_ok (by decide) d14_1_51 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_52 : List (ℕ × List ℕ × List ℕ) := [
(0x3602e000e438606086e3cc0,[0x831392a0142d],[]),
(0x2c1d89e1c180c0a031c01f8,[0x625040662169,0x620b16901d48,0x430b16a38128],[0xe6906c599493a0410159a40b08,0xe5316941cc520c410353781b00]),
(0x20fd0fe606005cac2718000,[0xa21840c3248b,0x8608c0b2a04c,0x462040c5a865,0x8508c0b61c46,0x221980c2a88b,0x8332d81408a0,0x266088302caa,0x411b165024c4,0x6412d8501cc1,0x831180b62025],[0xe5316941cc520c41035844180c,0xa72d8732505204031358442403]),
(0x3031cc078006cccc061bfc0,[],[0xe6b1631040a4a0e62922980015,0xe6b16520c4a4a0e101a29c0017,0xb635c31148a4840839a29c001d,0x339841029646a1c54b20900055,0x231c6a58404695287320900115,0x641cab6a841025832398740145,0xc539a53040742c831260b00514,0x43952d5a9c3119010319340544,0xe6b1631040a4a0e62922a00815,0x17358b5250311cc52018940c0c,0xb699c52040c3a1231297200c14,0x74a0ce59481029a31318480d04,0xe5b14941487304031359e40f00,0xe6b1631040a21d053262a01015,0xe6b1673148a48c410222a41810,0xb635c31148a3040742629c1811,0xe6b16520c4a31d0102629c1814,0xb73587304094148312a1241830,0xd72981014c740c4b2260b02051,0x929c8a73563104064319342141,0xc6b82942d43114873018943003,0xe335610148c38c484a97203011,0x6424e52396100c4a6b18483041,0xa62dc52250730c410359e430c0]),
(0x1660e610fcc000070effc00,[0x16a2808340449],[0x629d240810d52c627320b00229,0xa5b52c298e80806223a0d802a1,0xd73164525073144100e1d81c00,0xb520c9080ed188a47320c82221,0xd530eb20d097144101a0342228,0xe6b08b525073144100e1d42260]),
(0x301e41d60381380071c1df8,[],[0x53288859d210346273209c0149,0x84acc750403138a46361bc0909,0xd7314b49cc520c41021a001600,0xe534a7599041a44103194c2148,0xe6b12b51cc520c410219fc21c0,0xa7352b61cc2080a41a17d82a00]),
(0x28e330080271c00768d8c20,[0x1450b1a401843],[]),
(0x28b330088259c00358fcc00,[0x6a0b58429840],[]),
(0x11ce60d387000f707860000,[0xcb10ce503424],[]),
(0x28b330081259c01156e4086,[0x15144d6388b,0x8d018aa48462,0x1443358311401],[0x4325c3429671158d0061500063,0x5031ab71c8208d0a32627c0603,0xa730a0135681a4c13922400861,0xb389c3428864958d0061503003,0xb4114e634a0124c708e2403011]),
(0x28b330001a59c01156ec084,[0x1a408c4602545,0x144098a3031a2,0x64698aa03029,0xc450c4d0242c],[0x6290e04ac23609cd4292340065,0x7024c52056e6886c42923400a5]),
(0x28b330081a5bc01056e40c4,[0x1a41a92600825,0xc11254438da0,0x2d1254470cc0,0x8650c4d0242c,0x8d0a923114c0,0xc16886951c80,0x8d30c4a01429,0xc12254219da0,0x866a92303022,0x8668c4a4b020,0x1a120869038ca,0x2d3254203883],[0xe6b16a4a0e6290620822a80184,0xb034c12094c71d091961e801a4,0xe6b10312ce6291490822a80602,0xb034484994c71c241961e80622,0xa638c12096069d091961e81184,0x7091cb634c02a92818a23c14a0,0xa638484996069c241961e81602]),
(0x107d31f8c040c7a731c0000,[0x4158ca439808,0x430ad8720105,0x623048542c0c,0x624040b614e6,0x43304854016c],[]),
(0x10bf08d86180e39318e4000,[0x413308b39408,0x6402daa124a1,0x6b01022494ca],[0xb328a76a5c46040312216802a0,0x9410ed52cce60c410143680e10,0x83886c5b9aa484062919641091,0xb3a90c315a4484031391742610,0x83912c535c6584031147f82a10,0xb6b12a298e440c410392c82c10]),
(0x119f01d701301f9f00c6000,[0x4100c853b106,0x2200c853a186],[0x9410ea69462598207303680289,0xd71187414695184102d9a410a8]),
(0x10bf04d86180e39318e4000,[0x4132d0c214e3,0x6432da908142,0x41594c362080,0x16301022518a9,0x2202d0c198a4,0x6402da9128c1],[0xa3104c38dcd4840b2a13800161,0xb3148c3a9ae484031212c40960,0xe690aa4b16838403119fbc0d20]),
(0x288f30086257c01056bd200,[0x4a684061b085,0x2d1292429860,0x226a8062b083,0x2251864625a0],[0xa73169299a740c41012244060c]),
(0x288f30086257c0101ebd200,[0x1a110cc402925,0x223292d60c80,0x1a208cc42812a,0x1a2090aa48066,0x416a8062b083,0x22690aa48066],[0xb1b1095184d391c1015aac024c,0x71a8853258273561021f3c060c,0x972d82194ea310206a05981091]),
(0x139f01d700301f9f00c6000,[0x43404e620165,0x62404eb280c4],[0x83912a614206b86232c7f80289]),
(0x288f30006257c0045e9c300,[0x226a9261b080,0x41335892140a,0x4122926031a3,0x413292d19480],[]),
(0x10ff09d8c180c7a731c0000,[0x4130c8560168,0x430b0ab380c8,0x62098854016c,0x6612d0c20025,0x620b0a640167,0x2258c86620a0],[]),
(0x288f3008621fc01056bd200,[0x1a208cc402545,0x4168cc92808a,0x4d0a92628083,0x1a2090aa30069,0x411a924619a5,0x22690a330149,0x415186d0248c],[0x5198e84ac4d611c102922c024c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_52 : OK 14 L15.flatten (d14_1_52.map (fun x => x.1)) := bat_ok (by decide) d14_1_52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_53 : List (ℕ × List ℕ × List ℕ) := [
(0x39821e00383f9867ce00000,[0x23308a453807],[]),
(0x119ea1e3013078f800001f8,[0x2200cc752d0c,0x620a8e662d09,0x625040b41d2c,0x430a12a33167,0x4158ce64a00a],[]),
(0x381c1fccc0f07867ce00000,[0x620b0a7580ca,0x22180c7590aa,0x623040c22ce5,0x6209804514ec],[0xb6350720d4931441038b081860,0xe6b16a4a0e6104a41822ac1e00,0xe634c541d4920c4102da502860,0xd62cc541d4920c41038b143060]),
(0x3302b0c8641e30336183300,[0x6411dca02428],[]),
(0x30c29c007c99803ff818000,[0x41199a052c85],[]),
(0x340ec4016458c0c05ee40c0,[0x22035433988b],[]),
(0x30728b021c47805f5f04000,[0x519c412354b,0x64128062b027],[]),
(0x10728b009c47804f7f80000,[0x142218e12b860,0x83128072b026,0x41218ea2b860],[]),
(0x87c61c7c6c080180039c00,[0x622ad4143080,0x23008a462d49],[]),
(0x3602d0007c983030e01bfc0,[0x831392a69c20,0x820a9a3021c9,0x83125ca01c28,0x821a9ae48028,0x222352872c60],[]),
(0x3602c6003c3e6060b03fc00,[0x6a2882972080,0x43515092002e,0x62504a4481c8,0x43505002b52e,0xa4128090b06e],[]),
(0x3622c4003c2e4860a03fc00,[0x620914969500,0x2248caa23808],[]),
(0x1422c4007c2e6060b03fc00,[0x4150d2570088,0x4150dc023509],[]),
(0x31e298003c0f1867fe00000,[0x23308853b40a],[]),
(0x704041950b8106291d74341,[0x860adc35080d,0x141335c859c04,0x141335c041c8b,0xc4004435396d,0x141698e82380b,0x860adc068943],[0x9135412b0c85906703898800b2,0x2194e4305c84816c5349440432,0x952da66046e200e828994004a2,0xd71d0628c414916c02a1f80612,0x952c4428ce0685864389880845,0x96914061d05598237099401045,0xa46231d4b6a0ae611dd41610,0x23a46032d8a2902e4349441841,0xd425c42ad80398620aa1f81848,0x1b428315cc488ea591dd41c08,0x1721a560d2a3888b3019bc1c10,0x60a983595cd4804821dd802045,0x6624205890450cae69dd8020a2,0x651c616096e400a96908142144,0x61a1406152d3844b7108142182,0xe6b16a4a0e6290620822b02184]),
(0x3c028701185ec0905efc000,[0x412392603465,0x641152a0302e,0x221914670125],[]),
(0x1582b8083d0e189800c61f8,[0x14209dc348106,0x4338409534c8],[]),
(0x111e81c3c471403ffe00000,[0xa61900a3b841,0x433040722caa,0x622a8013b0c4,0xa4180e61342a,0xc5101443b861],[]),
(0x3602e00304c018182ec5c38,[0x430adcd4940c],[]),
(0x3602e00304c018180e64d18,[0x21858972d4d],[]),
(0x7044431503850b201964f06,[0x47425a573020,0xa1635225a0e0,0xe56a18152440,0x22625a5020e4,0xe50a1896a840,0x413b10d010a9],[0x7138cb1a14c0a4a403482000a9,0xb00d266882c71caa2208200314,0xd62827714084916219a1b40914,0x12b9a7531280116311a1b40944,0x913566181cc09ca45208200a44,0x640ceb7082c524a0234820102a,0xd530242b84b19d0049a1b410a1,0x1715a46286b11d0901a1b410a2]),
(0x287f3808023fe0003effc00,[0x440946d6012a,0x43291a162540,0xa3510416a580],[]),
(0x307e78100700601f3effc00,[0xa408da26014b,0x43204ad0296c,0x832ad4d60022],[]),
(0x141e81c9c470c0c07ff8000,[0x85128064b861,0x1233040222caa,0x143304024b0a4,0x14348402230c5,0xc5190090b542,0x23328024b0a4],[]),
(0x40ff001e07803f3f7ff8000,[0x83098ac1016d,0x44195a65840c,0xa61116c68023],[]),
(0x30fff00000003f3f7ff8000,[0xc41944b68580,0x4508c86581ac],[]),
(0x49830008f93e9fe000ffc00,[0x6511029039a8,0x8518901039a9],[]),
(0x78000fc1fb81c03f7ff8000,[0x83094cb70142,0xa21994b71020],[]),
(0x1f018ff1f800003f7ff8000,[0xc409443501cb,0xc3215610284e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_53 : OK 14 L15.flatten (d14_1_53.map (fun x => x.1)) := bat_ok (by decide) d14_1_53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_54 : List (ℕ × List ℕ × List ℕ) := [
(0x3606e0830444181828d542d,[0x2302d492b0ed,0x14902061330e2,0x1600b1a549068,0x84b0c259141,0x138d0a6b12b,0x201ad49620e5],[0xc58d417104629c096a05200131,0xb6392a20d073142d00898804a8,0x7418206b943625651101900816,0xd731283982a2906b10195c081a,0x7199cb105482a40c6901900a12,0x65b0813a00e5092d1961ec0c88,0x55844322147331a903859810a8,0x92a80112ccc19dc869019010e0,0x728804704695b1466a05201103,0x53850d0094b4b0662385981428,0x96296e680c541c231101901460,0xb3b8610250c695462089881488,0xc4a862034263950b2385982016,0x532023229cd62d270089882206,0xc329a820c29594470385982212,0x56a149005c63ac6c2089882214,0x2501283858d5988e1961ec2244,0xe3058b524043b50518a23c2848,0x4284663a18b7352a10195c3060]),
(0x160ae04314c2181828c50e6,[0xea0a5c040cc2,0x4641c804b42a,0x1280898032d47,0xc1389c049148,0x1000a48252ccc,0xc0089c743544,0x1400a5c740ccc,0x2a41d8033922,0x283248053047],[0xb3992d7002a620a410c1c800d1,0x64aced0a9c0620a410c1c80131,0x8398a07348a62d2110c1c80213,0xd5a9cc4a0e628483101f200344,0x15a8884b0662b5c7101f200582,0xe289a16200932c8750de040889,0xa205681992c2b5c7101f201062,0x26b8a10258832c8750de042029,0x7531a9309c02ac614122382809,0xe6b16a4a0e6290620822b82818,0x222ca83a581339a050de042a01]),
(0x21ffe00000fe7f7ffe00000,[0xc71904103585,0xa7199a40804c],[]),
(0x4e030003f8fe7f7ffe00000,[0x8509cc3101ae],[]),
(0x7fc7fcffbffff000000000,[0x1260950720062],[]),
(0x281f2808003eb8d80f38000,[0x222b1a332880],[]),
(0x30e23600398edfbf0100000,[0xa419cc813020,0x6241cc50048e,0x43304a401d0d],[]),
(0x3382d8003e0e188030c61f8,[0x143088e8480ce,0x61508e64810e],[]),
(0x604ca338011e50e0207fc00,[0x831250a2b820,0x22225850346a,0x641212a63820,0x83409ca60121,0x41495446006d],[]),
(0x180c70c5fb18f0300060000,[0x43204c84940a],[]),
(0x281f1804c23f7880c039c00,[0x1242804d38c26],[]),
(0x107e66033bc1f8070e00000,[0x4321961034a7],[]),
(0x301e31c1c1f0ffff0000000,[0x1032882733080,0x1071198328024,0x6238486400ac],[]),
(0x30c28c0c06800c0b99832c6,[0x410398769148],[]),
(0x13e2f001fe0e38380e38000,[0xc40146243427,0x62005a6710aa,0x853002258da8],[0xb4b507514c1038622322600149]),
(0x107ce6133fc000070ec6000,[0x2250ca432c07,0x61008c7229a5],[]),
(0x281e660300fff8070e00000,[0x61388856b006],[]),
(0x10fecc067f800f0f6180000,[0x8308907581a6,0x8208d66400ad],[]),
(0x87e66133fc000070ec6000,[0x2250ce6281a4],[]),
(0x604c8b1c047e403fb918000,[0x413140c53483,0x831180a638a1,0x460a98440ca0,0x643140c51c41,0x83614223a8c0,0x222980a62083,0x830b14501c46,0x41229861a0a0,0xa430c0c51c41,0xc410c0a0b8ac],[]),
(0x30c28c0c1e800f0c999b300,[0x168928195c4],[]),
(0x30c28c0c16840c0c998168d,[0x1c70354920443,0x109029ae28446,0x1cd01d0920443,0x12a020ee28446],[0xa4b9a81b166390a208223c0016,0xe6b16a4a0e6290620822b4002a,0x13286b600472b8886a62200a41,0xa4b9a81b1673148100a23c0c03,0x110d4062cc72b8886a62201481]),
(0x107c7e133fc018070e00000,[0x2228cc72280b],[]),
(0x30c28c0c1e840d0c998b284,[0x122038c868547,0x20134c872d24],[0x13286b600472b8884b6220002b,0x21ac2d299c83a9206121b80115,0x3488c83848e6ad402b21e80429,0xc5b9472b504188203262781481,0x532c2e10daa4a0e06121b82015]),
(0x6c00332600783c2f61180c0,[0x640b98601448,0x22600c45386d],[]),
(0x6c0023e480d86c5cc01c0c0,[0x640b98641c02],[]),
(0x6c000be1618653a33964000,[0x222b98722003,0x4103883414c7],[0x55994e4b4e460c410221680160,0xa2a566638643890103487c0914,0x55994971dac40c410121681830,0xc32d4e2912740c410344842450,0xd6288b4950638c41039ec03050,0x772d496918530403121fbc3410])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_54 : OK 14 L15.flatten (d14_1_54.map (fun x => x.1)) := bat_ok (by decide) d14_1_54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_55 : List (ℕ × List ℕ × List ℕ) := [
(0x61c023e065863cfc0000cc0,[0x70a0645184c],[]),
(0x141e81c9c471c0007ff8000,[0xc51100a0b869,0x413240352c85,0x61225422acc0,0x430a5450188b],[]),
(0x630c0f21841ef0f31860000,[0x4030464428a7],[]),
(0x6c000fe160a6c3a33960000,[0x1c6091002ac43,0xce189600a085,0x830192a12cae],[0xc5a9062b9a448c4101df900a30,0x4595cd520cc4840311df902150,0x95b5863a8a8204031392d43030]),
(0x3602e000e4386060a666c06,[0x85129ae48c20],[]),
(0x580c630378d85c63a604000,[0xe0218a173443,0x8303847494c8,0x2203487514cb],[0xe6b16a4a0e6094831022bc02a0,0x3230e9320ae684025a9eb80511,0x41b0c83a4ae68961029eb80514,0xe6356a4a0e530c41011f1c0d10,0x8391ae519895840311449c1850,0x7411466b98958c4101449c2850,0xb2a18a390ce68c41025f003050,0x9634c75116540c410392bc3810]),
(0x430c4f2879e1f0001860cc0,[0x640384b2a926],[0x83912c2b5ca3040312c49c0550,0xe6b16a49cc520c410222c02a00,0xb4b54e60c45204073221443500]),
(0x1c0d3321f8003c3c6798000,[0x112cc34948a],[0x9635c63a88b28c410212bc0550,0xd5b14311cc940405238b280c30]),
(0x21b3600084c01c6c9e80cc0,[0x41231a70286b],[]),
(0x21b3600084c01c7c9e00cc0,[0x41231a70286b],[]),
(0x21b360101cc01c6cbe04c00,[0x201148372ced],[]),
(0x21b360109cc00c3c9e80c00,[0x41194ed5a880],[]),
(0x21e3601024c01b78ae01c20,[0xe51358419820],[]),
(0x3cec0e60068f4a80040226,[0x223010722cac,0x41380a65b109],[]),
(0x340ec4016478c0a039780c0,[0x64518022b42e,0x831192a69420],[]),
(0x300e0ed82470c0a037b8020,[0xaa1a4c171040,0xa60806a63844],[]),
(0x1e0260d300c6181828c50f8,[0x223a06903146,0x2238d090314e,0x121408ea00ccc,0x4148cc763940,0xe2484061b90a],[]),
(0x30c21f101c99803ff818000,[0x85199423802c],[]),
(0x66011803383fe71830c6000,[0x23389283340e],[]),
(0x60c1500c181f730c9803300,[0x413b8a91a004],[]),
(0x706019c43ec01f87f000000,[0xc7200a148c4c],[]),
(0x30720bd80446c0a03f7c000,[0x440a983280c9,0x831312532c20,0x4102883498ae],[]),
(0x461e1820ff00671830c6000,[0x43484c742c0d],[]),
(0x2a330c081c9f0070e603300,[0x4121d2d0386a],[]),
(0x24cf3010607ec3cc6180000,[0xad0986412809],[]),
(0x4fe30e98419c30079e0000,[0x65311206844a],[]),
(0x1fe61e304318778f000000,[0x61388853300b,0x80199850a847],[]),
(0x260cc4d307180060a06701e,[0x14c2a46412001,0x14c4240219424,0x1050244123143],[0x55b98d224ca40c4101d3102250]),
(0x233f1c08051943b00003fc0,[0x2220c0849d8d],[]),
(0x23c03cc07e66cccc0003300,[0x51192a3b028,0x20408642b8e6],[]),
(0xc1cb1d9c5f000c00001df8,[0x74298320445],[0xe5b54861cc520c41025a301a00,0xe5b54961cc520c41021a302600,0xe6356a3a50520c41019a4c28c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_55 : OK 14 L15.flatten (d14_1_55.map (fun x => x.1)) := bat_ok (by decide) d14_1_55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_56 : List (ℕ × List ℕ × List ℕ) := [
(0x2530e3101ee000038603fc0,[0x8351d090b002,0x18a024a61a0e4],[0xa6396d1a502284073112480251]),
(0x219c99d0c7c0001f3ec6000,[0x63b14340449,0x4100cc72a98b,0x43004a43ad46],[0xa5b98d4946239820410e580289,0x74b94d28cc44304102dd0c02a8,0xb629ae20cc541c410261942218,0xe69d6a20d85424410197502228]),
(0x1702b0c984660c0f1863300,[0xe82a82033049],[]),
(0x1c0ec306199830306183fc0,[0xe810c040b949,0x492040a3ad03,0x831240a3b028,0x4a3840922d03,0x14438c090b102,0x6411c084b82a,0x644240a3b041,0x2221c081b549],[]),
(0xb1c71d7c3f100000001df8,[0x149400e120866],[0xe6b16a3a50520c4101a2c41600,0xd72d875250520c4101a2c42900]),
(0x8f1330c7a61c00061180c0,[0x12b091c801c43,0x221a54603488],[]),
(0x8cd30c87a61c0002941200,[0x12b090e803843,0x66205a91140a],[]),
(0x1fc1fdc7f1e7070e000000,[0x4408d2a28106,0x43090c7500a8],[0xa4b9883b441010662addb80483,0xe6292208107690662addb81013,0xd72d8520c410250732a2c41403]),
(0x50e0c1d9f98ec0c071c0000,[0x2a3086903885],[]),
(0x28c330080261c00f2760f00,[0x411b98b69c80,0x1636102203948],[]),
(0x28c330082261c00b2f41e20,[0x400b8a35b4e4],[]),
(0x28c330082a61c00a2d49a61,[],[0x40b067119a8581457262400056,0x71882462d0d3280e2a624000a9,0x54914e63566404e218224c0154,0xa12466594ec4002e6922280170,0x91346a430cb215c138224c01a1,0xd0a40e5b0a83994311222801b0,0x2524c35b1053802e69222801d0,0x2524c35a1872b9a009222801e0,0xe6b16a4a0e6290620822c80605,0x12316d720e6181451262500606,0x12316d71d03314405262500609,0xa730a92356640c4708224c0852,0x332d42494ec435c10122280870,0x3521226b0cb21c2e28224c08a8,0x72da14b0a83886a31222808b0,0x61ac4a4b1053b5c101222808d0,0x61ac4a4a1872840d71222808e0,0x30b0023952b435c65122280930,0xd31d4e6156940c410122280950,0xa731a63aca84886009222809a0,0x11b0403ad054b5c651222809c0,0xb46a41982590e57262400a12,0xb46a430cb115c43a62400a28,0x14ad473348c415c218224c0a30,0x10354340966610e57262400c42,0x10354342c4c315c43a62400c88,0x90acea3310d215c218224c0cc0,0x352001699825b8a72262401114,0x3520016b0cb11c8e2a62401121,0xa398295b48c40c4e28224c1130,0x12984d3b903611605262501205,0x269c25321cc1ac8a026250120a,0xe530051190d58c272262401230,0xa1a02068966638a72262402144,0xa1a0206ac4c31c8e2a62402181,0x7519215b10d20c4e28224c21c0,0x5099a238d8e411605262502405,0xd11ca13306872c8a026250240a,0xa730a01356640c2722624024c0,0xb6b824620e6188aa0262503006,0xb6b82461d03328022a62503009,0xb525cd61d0530c811022c8300a]),
(0x1330c3c79e66c0c00003300,[0x22050751869],[0xd72d8100c4732505229da02403]),
(0x14ccf0d9e5980000618001e,[0x122004a642d47],[0xd72d852040311cc9429da02700]),
(0x283f1404021f5080c07fc00,[0x23209855240d,0x811a92203588],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_56 : OK 14 L15.flatten (d14_1_56.map (fun x => x.1)) := bat_ok (by decide) d14_1_56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c14_1 : OK 14 L15.flatten (d14_1_0.map (fun x => x.1) ++ (d14_1_1.map (fun x => x.1) ++ (d14_1_2.map (fun x => x.1) ++ (d14_1_3.map (fun x => x.1) ++ (d14_1_4.map (fun x => x.1) ++ (d14_1_5.map (fun x => x.1) ++ (d14_1_6.map (fun x => x.1) ++ (d14_1_7.map (fun x => x.1) ++ (d14_1_8.map (fun x => x.1) ++ (d14_1_9.map (fun x => x.1) ++ (d14_1_10.map (fun x => x.1) ++ (d14_1_11.map (fun x => x.1) ++ (d14_1_12.map (fun x => x.1) ++ (d14_1_13.map (fun x => x.1) ++ (d14_1_14.map (fun x => x.1) ++ (d14_1_15.map (fun x => x.1) ++ (d14_1_16.map (fun x => x.1) ++ (d14_1_17.map (fun x => x.1) ++ (d14_1_18.map (fun x => x.1) ++ (d14_1_19.map (fun x => x.1) ++ (d14_1_20.map (fun x => x.1) ++ (d14_1_21.map (fun x => x.1) ++ (d14_1_22.map (fun x => x.1) ++ (d14_1_23.map (fun x => x.1) ++ (d14_1_24.map (fun x => x.1) ++ (d14_1_25.map (fun x => x.1) ++ (d14_1_26.map (fun x => x.1) ++ (d14_1_27.map (fun x => x.1) ++ (d14_1_28.map (fun x => x.1) ++ (d14_1_29.map (fun x => x.1) ++ (d14_1_30.map (fun x => x.1) ++ (d14_1_31.map (fun x => x.1) ++ (d14_1_32.map (fun x => x.1) ++ (d14_1_33.map (fun x => x.1) ++ (d14_1_34.map (fun x => x.1) ++ (d14_1_35.map (fun x => x.1) ++ (d14_1_36.map (fun x => x.1) ++ (d14_1_37.map (fun x => x.1) ++ (d14_1_38.map (fun x => x.1) ++ (d14_1_39.map (fun x => x.1) ++ (d14_1_40.map (fun x => x.1) ++ (d14_1_41.map (fun x => x.1) ++ (d14_1_42.map (fun x => x.1) ++ (d14_1_43.map (fun x => x.1) ++ (d14_1_44.map (fun x => x.1) ++ (d14_1_45.map (fun x => x.1) ++ (d14_1_46.map (fun x => x.1) ++ (d14_1_47.map (fun x => x.1) ++ (d14_1_48.map (fun x => x.1) ++ (d14_1_49.map (fun x => x.1) ++ (d14_1_50.map (fun x => x.1) ++ (d14_1_51.map (fun x => x.1) ++ (d14_1_52.map (fun x => x.1) ++ (d14_1_53.map (fun x => x.1) ++ (d14_1_54.map (fun x => x.1) ++ (d14_1_55.map (fun x => x.1) ++ (d14_1_56.map (fun x => x.1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (ok_append b14_1_0 (ok_append b14_1_1 (ok_append b14_1_2 (ok_append b14_1_3 (ok_append b14_1_4 (ok_append b14_1_5 (ok_append b14_1_6 (ok_append b14_1_7 (ok_append b14_1_8 (ok_append b14_1_9 (ok_append b14_1_10 (ok_append b14_1_11 (ok_append b14_1_12 (ok_append b14_1_13 (ok_append b14_1_14 (ok_append b14_1_15 (ok_append b14_1_16 (ok_append b14_1_17 (ok_append b14_1_18 (ok_append b14_1_19 (ok_append b14_1_20 (ok_append b14_1_21 (ok_append b14_1_22 (ok_append b14_1_23 (ok_append b14_1_24 (ok_append b14_1_25 (ok_append b14_1_26 (ok_append b14_1_27 (ok_append b14_1_28 (ok_append b14_1_29 (ok_append b14_1_30 (ok_append b14_1_31 (ok_append b14_1_32 (ok_append b14_1_33 (ok_append b14_1_34 (ok_append b14_1_35 (ok_append b14_1_36 (ok_append b14_1_37 (ok_append b14_1_38 (ok_append b14_1_39 (ok_append b14_1_40 (ok_append b14_1_41 (ok_append b14_1_42 (ok_append b14_1_43 (ok_append b14_1_44 (ok_append b14_1_45 (ok_append b14_1_46 (ok_append b14_1_47 (ok_append b14_1_48 (ok_append b14_1_49 (ok_append b14_1_50 (ok_append b14_1_51 (ok_append b14_1_52 (ok_append b14_1_53 (ok_append b14_1_54 (ok_append b14_1_55 b14_1_56))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H2 :=
  c14_1

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H2.leaf
