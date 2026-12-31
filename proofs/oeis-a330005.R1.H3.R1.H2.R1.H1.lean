import OMAReductions.R_oeis_a330005_R1_H3_R1_H2_R1

-- Credit: @ordinarybob

namespace SolverH_a330005_H1

open OMA.S_oeis_a330005 Finset

private def eqPrefix : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, a :: as, b :: bs => (a == b) && eqPrefix n as bs
  | _ + 1, _, _ => false

private lemma eqPrefix_iff (n : ℕ) (a b : List ℕ) :
    eqPrefix n a b = true ↔ n ≤ a.length ∧ n ≤ b.length ∧ a.take n = b.take n := by
  induction n generalizing a b with
  | zero => simp [eqPrefix]
  | succ n ih =>
    cases a with
    | nil => simp [eqPrefix]
    | cons x xs =>
      cases b with
      | nil => simp [eqPrefix]
      | cons y ys =>
        simp only [eqPrefix, Bool.and_eq_true, beq_iff_eq, ih, List.length_cons,
          List.take_succ_cons, List.cons.injEq]
        constructor
        · rintro ⟨rfl, h1, h2, h3⟩
          exact ⟨by omega, by omega, rfl, h3⟩
        · rintro ⟨h1, h2, rfl, h3⟩
          exact ⟨rfl, by omega, by omega, h3⟩

private lemma prefix_take_iff_eqPrefix (L : ℕ) (r t : List ℕ) (hL : L ≤ r.length) :
    r.take L <+: t ↔ eqPrefix L r t = true := by
  rw [eqPrefix_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hlen : (r.take L).length = L := List.length_take_of_le hL
    have htlen : L ≤ t.length := by
      rw [← hu, List.length_append, hlen]
      omega
    have htake : t.take L = r.take L := by
      rw [← hu, List.take_left' hlen]
    exact ⟨hL, htlen, htake.symm⟩
  · rintro ⟨_, _, htake⟩
    rw [htake]
    exact List.take_prefix L t

private lemma replicate_flatten_reverse (j : ℕ) (Y : List ℕ) :
    (List.replicate j Y).flatten.reverse = (List.replicate j Y.reverse).flatten := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.reverse_append, ih]
    clear ih
    induction j with
    | zero => simp
    | succ k ihk =>
      simp only [List.replicate_succ, List.flatten_cons] at ihk ⊢
      rw [List.append_assoc, ihk, ← List.append_assoc]

private lemma isProperPower_reverse_imp {X : List ℕ} (h : IsProperPower X) :
    IsProperPower X.reverse := by
  rcases h with ⟨j, hj, hrep⟩
  rw [Finset.mem_Icc] at hj
  refine ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by simpa using hj.2⟩, ?_⟩
  set Y := X.take (X.length / j)
  have hYlen : Y.length = X.length / j :=
    List.length_take_of_le (Nat.div_le_self X.length j)
  have hrev : X.reverse = (List.replicate j Y.reverse).flatten := by
    rw [← hrep, replicate_flatten_reverse]
  have htake : X.reverse.take (X.reverse.length / j) = Y.reverse := by
    rw [List.length_reverse]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [hrev, List.replicate_succ, List.flatten_cons, List.take_left']
    simpa [List.length_reverse] using hYlen
  rw [htake, ← hrev]

private lemma isProperPower_reverse_iff (X : List ℕ) :
    IsProperPower X.reverse ↔ IsProperPower X :=
  ⟨fun h => by simpa [List.reverse_reverse] using isProperPower_reverse_imp h,
   isProperPower_reverse_imp⟩

private def isProperPowerAux (X : List ℕ) (len : ℕ) : ℕ → Bool
  | 0 => false
  | 1 => false
  | j + 2 =>
    let d := j + 2
    (decide (len % d = 0) && decide ((List.replicate d (X.take (len / d))).flatten = X)) ||
      isProperPowerAux X len (j + 1)

private lemma isProperPowerAux_iff (X : List ℕ) (k : ℕ) :
    isProperPowerAux X X.length k = true ↔
      ∃ j, 2 ≤ j ∧ j ≤ k ∧ (List.replicate j (X.take (X.length / j))).flatten = X := by
  induction k with
  | zero =>
    simp only [isProperPowerAux, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj1, hj2, _⟩; omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [isProperPowerAux, Bool.false_eq_true, false_iff]
      rintro ⟨j, hj1, hj2, _⟩; omega
    | succ m =>
      simp only [isProperPowerAux, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨_, hrep⟩ | ⟨j, hj1, hj2, hrep⟩)
        · exact ⟨m + 2, by omega, le_rfl, hrep⟩
        · exact ⟨j, hj1, by omega, hrep⟩
      · rintro ⟨j, hj1, hj2, hrep⟩
        by_cases hjm : j = m + 2
        · subst hjm
          left
          have hlen := congrArg List.length hrep
          simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
            List.length_take_of_le (Nat.div_le_self X.length (m + 2))] at hlen
          have hmod : X.length % (m + 2) = 0 := by
            have := Nat.div_add_mod X.length (m + 2)
            omega
          exact ⟨hmod, hrep⟩
        · right
          exact ⟨j, hj1, by omega, hrep⟩

private def isProperPowerB (X : List ℕ) : Bool :=
  isProperPowerAux X X.length X.length

private lemma isProperPowerB_iff (X : List ℕ) :
    isProperPowerB X = true ↔ IsProperPower X := by
  rw [isProperPowerB, isProperPowerAux_iff]
  unfold IsProperPower
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
  · rintro ⟨j, hj, h3⟩
    rw [Finset.mem_Icc] at hj
    exact ⟨j, hj.1, hj.2, h3⟩

private lemma reverse_rtake (r : List ℕ) (n : ℕ) :
    r.reverse.rtake n = (r.take n).reverse := by
  simp only [List.rtake, List.length_reverse]
  rw [List.drop_reverse]
  by_cases h : n ≤ r.length
  · rw [Nat.sub_sub_self h]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

private lemma reverse_rdrop (r : List ℕ) (n : ℕ) :
    r.reverse.rdrop n = (r.drop n).reverse := by
  simp only [List.rdrop, List.length_reverse]
  rw [List.take_reverse]
  by_cases h : n ≤ r.length
  · rw [Nat.sub_sub_self h]
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]

private def endsWithSquareAt (r r1 : List ℕ) (L : ℕ) : Bool :=
  if L == 0 then false
  else if eqPrefix L r r1 then
    if eqPrefix L r (r1.drop L) then false
    else !isProperPowerB (r.take L)
  else false

private lemma endsWithSquareAt_iff (r : List ℕ) (L : ℕ) :
    endsWithSquareAt r (r.drop L) L = true ↔ EndsWithSquare r.reverse L := by
  unfold endsWithSquareAt EndsWithSquare
  by_cases hL0 : L = 0
  · subst hL0
    simp
  · have hL1 : 1 ≤ L := by omega
    simp only [beq_iff_eq, hL0, ↓reduceIte, List.length_reverse, reverse_rtake, reverse_rdrop,
      List.reverse_suffix, isProperPower_reverse_iff, List.drop_drop,
      show L + L = 2 * L by omega]
    by_cases h1 : eqPrefix L r (r.drop L) = true
    · rw [if_pos h1]
      have h1' := (eqPrefix_iff L r (r.drop L)).mp h1
      have h2L : 2 * L ≤ r.length := by
        have := h1'.2.1
        rw [List.length_drop] at this
        omega
      have hLle : L ≤ r.length := by omega
      have hpref1 : r.take L <+: r.drop L := (prefix_take_iff_eqPrefix L r (r.drop L) hLle).mpr h1
      by_cases h2 : eqPrefix L r (r.drop (2 * L)) = true
      · rw [if_pos h2]
        have hpref2 : r.take L <+: r.drop (2 * L) :=
          (prefix_take_iff_eqPrefix L r (r.drop (2 * L)) hLle).mpr h2
        simp [hpref2]
      · rw [if_neg h2]
        have hnpref2 : ¬ r.take L <+: r.drop (2 * L) := by
          rw [prefix_take_iff_eqPrefix L r (r.drop (2 * L)) hLle]
          exact h2
        simp only [Bool.not_eq_true', hL1, h2L, hpref1, hnpref2, not_false_eq_true, true_and,
          and_true]
        rw [← isProperPowerB_iff]
        cases isProperPowerB (r.take L) <;> simp
    · rw [if_neg h1]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ h2L hpref1 _ _
      exact h1 ((prefix_take_iff_eqPrefix L r (r.drop L) (by omega)).mp hpref1)

private def chainLen : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, r, L =>
    if endsWithSquareAt r (r.drop L) L then 1 + chainLen fuel (r.drop (2 * L)) L else 0

private lemma chainLen_spec (fuel : ℕ) (r : List ℕ) (L : ℕ)
    (hL : 1 ≤ L) (hfuel : r.length ≤ 2 * L * fuel) :
    ∀ k : ℕ, 1 ≤ k → (EndsWithChain r.reverse L k ↔ k ≤ chainLen fuel r L) := by
  induction fuel generalizing r with
  | zero =>
    intro k hk
    have hr0 : r.length = 0 := by omega
    simp only [chainLen, Nat.le_zero, show k ≠ 0 by omega, iff_false]
    intro hch
    have h0 := hch 0 (by omega)
    simp only [Nat.mul_zero, reverse_rdrop, List.drop_zero] at h0
    have := h0.2.1
    rw [List.length_reverse] at this
    omega
  | succ fuel ih =>
    intro k hk
    simp only [chainLen]
    by_cases hsq : endsWithSquareAt r (r.drop L) L = true
    · rw [if_pos hsq]
      have hsq' : EndsWithSquare r.reverse L := (endsWithSquareAt_iff r L).mp hsq
      have h2L : 2 * L ≤ r.length := by
        have := hsq'.2.1; rw [List.length_reverse] at this; exact this
      have hfuel' : (r.drop (2 * L)).length ≤ 2 * L * fuel := by
        rw [List.length_drop]
        have : 2 * L * (fuel + 1) = 2 * L * fuel + 2 * L := by ring
        omega
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          constructor
          · intro _; omega
          · intro _ i hi
            obtain rfl : i = 0 := by omega
            simpa [reverse_rdrop] using hsq'
        | succ m =>
          have ih' := ih (r.drop (2 * L)) hfuel' (m + 1) (by omega)
          constructor
          · intro hch
            have hsub : EndsWithChain (r.drop (2 * L)).reverse L (m + 1) := by
              intro i hi
              have hi' := hch (i + 1) (by omega)
              rw [reverse_rdrop, List.drop_drop,
                show 2 * L + 2 * L * i = 2 * L * (i + 1) by ring]
              simpa [reverse_rdrop] using hi'
            have := ih'.mp hsub
            omega
          · intro hle i hi
            cases i with
            | zero => simpa [reverse_rdrop] using hsq'
            | succ j =>
              have hsub : EndsWithChain (r.drop (2 * L)).reverse L (m + 1) :=
                ih'.mpr (by omega)
              have hj := hsub j (by omega)
              rw [reverse_rdrop, List.drop_drop,
                show 2 * L + 2 * L * j = 2 * L * (j + 1) by ring] at hj
              simpa [reverse_rdrop] using hj
    · rw [if_neg hsq]
      have hnsq : ¬ EndsWithSquare r.reverse L := by
        rw [← endsWithSquareAt_iff]
        exact hsq
      simp only [Nat.le_zero, show k ≠ 0 by omega, iff_false]
      intro hch
      have h0 := hch 0 (by omega)
      simp only [Nat.mul_zero, reverse_rdrop, List.drop_zero] at h0
      exact hnsq h0

private lemma chainLen_le_length (fuel : ℕ) (r : List ℕ) (L : ℕ) (hL : 1 ≤ L) :
    chainLen fuel r L ≤ r.length := by
  induction fuel generalizing r with
  | zero => simp [chainLen]
  | succ fuel ih =>
    simp only [chainLen]
    split_ifs with hsq
    · have hsq' := (endsWithSquareAt_iff r L).mp hsq
      have h2L : 2 * L ≤ r.length := by
        have := hsq'.2.1; rw [List.length_reverse] at this; exact this
      have ih' := ih (r.drop (2 * L))
      rw [List.length_drop] at ih'
      omega
    · omega

private lemma card_chain_eq_chainLen (r : List ℕ) (L : ℕ) (hL : 1 ≤ L) :
    ((Finset.Icc 1 r.length).filter (fun k => EndsWithChain r.reverse L k)).card =
      chainLen (r.length / (2 * L) + 1) r L := by
  have hfuel : r.length ≤ 2 * L * (r.length / (2 * L) + 1) := by
    have hlt := Nat.lt_mul_div_succ r.length (show 0 < 2 * L by omega)
    omega
  have hle := chainLen_le_length (r.length / (2 * L) + 1) r L hL
  have heq : (Finset.Icc 1 r.length).filter (fun k => EndsWithChain r.reverse L k) =
      Finset.Icc 1 (chainLen (r.length / (2 * L) + 1) r L) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hch⟩
      exact ⟨hk1, (chainLen_spec _ r L hL hfuel k hk1).mp hch⟩
    · rintro ⟨hk1, hk2⟩
      exact ⟨⟨hk1, hk2.trans hle⟩, (chainLen_spec _ r L hL hfuel k hk1).mpr hk2⟩
  rw [heq, Nat.card_Icc]
  omega

private def nextFastLoop (r : List ℕ) (len : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | L, t :: ts, acc =>
    let add :=
      if endsWithSquareAt r (t :: ts) L then
        1 + chainLen (len / (2 * L)) (r.drop (2 * L)) L
      else 0
    nextFastLoop r len (L + 1) ts (acc + add)

private lemma nextFastLoop_eq (r : List ℕ) (L : ℕ) (cur : List ℕ) (acc : ℕ)
    (hL : 1 ≤ L) (hcur : cur = r.drop L) :
    nextFastLoop r r.length L cur acc =
      acc + ∑ l ∈ Finset.Icc L r.length, chainLen (r.length / (2 * l) + 1) r l := by
  induction cur generalizing L acc with
  | nil =>
    simp only [nextFastLoop]
    have hrle : r.length ≤ L := by
      have := congrArg List.length hcur
      simp only [List.length_nil, List.length_drop] at this
      omega
    have hzero : ∀ l ∈ Finset.Icc L r.length, chainLen (r.length / (2 * l) + 1) r l = 0 := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      have hl1 : 1 ≤ l := by omega
      have hgt : r.length < 2 * l := by omega
      simp only [chainLen]
      rw [if_neg]
      rw [endsWithSquareAt_iff]
      intro hsq
      have := hsq.2.1
      rw [List.length_reverse] at this
      omega
    rw [Finset.sum_eq_zero hzero, add_zero]
  | cons t ts ih =>
    have hLlt : L < r.length := by
      have := congrArg List.length hcur
      simp only [List.length_cons, List.length_drop] at this
      omega
    have hts : ts = r.drop (L + 1) := by
      have hdrop : (r.drop L).tail = r.drop (L + 1) := by
        rw [List.tail_drop]
      rw [← hdrop, ← hcur]
      rfl
    have hstep :
        (if endsWithSquareAt r (t :: ts) L then
          1 + chainLen (r.length / (2 * L)) (r.drop (2 * L)) L
        else 0) = chainLen (r.length / (2 * L) + 1) r L := by
      rw [hcur]
      rfl
    simp only [nextFastLoop, hstep]
    rw [ih (L + 1) _ (by omega) hts]
    have hIcc : Finset.Icc L r.length = insert L (Finset.Icc (L + 1) r.length) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    omega

private def nextFast (r : List ℕ) : ℕ :=
  match r with
  | [] => 0
  | _ :: ts => nextFastLoop r r.length 1 ts 0

private lemma nextFast_eq_next (r : List ℕ) :
    nextFast r = OMA.S_oeis_a330005.next r.reverse := by
  unfold OMA.S_oeis_a330005.next
  rw [List.length_reverse]
  cases r with
  | nil => simp [nextFast]
  | cons x ts =>
    simp only [nextFast]
    rw [nextFastLoop_eq (x :: ts) 1 ts 0 le_rfl rfl, zero_add]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [← Finset.card_filter, card_chain_eq_chainLen (x :: ts) L (Finset.mem_Icc.mp hL).1]

private def revTerms : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | n + 2 => nextFast (revTerms (n + 1)) :: revTerms (n + 1)

private lemma revTerms_eq (n : ℕ) : revTerms n = (terms n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change nextFast (revTerms (m + 1)) :: revTerms (m + 1) =
        (terms (m + 1) ++ [OMA.S_oeis_a330005.next (terms (m + 1))]).reverse
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih,
        nextFast_eq_next, List.reverse_reverse]

private lemma a_eq_revTerms_getD (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    a k = (revTerms n).getD (n - k) 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkeq : k = n + 1
    · subst hkeq
      rw [Nat.sub_self]
      unfold a
      rw [← List.head?_reverse, ← revTerms_eq]
      cases revTerms (n + 1) <;> rfl
    · have hkn' : k ≤ n := by omega
      have h1n : 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hsub : m + 1 + 1 - k = (m + 1 - k) + 1 := by omega
      rw [hsub]
      change a k = (nextFast (revTerms (m + 1)) :: revTerms (m + 1)).getD ((m + 1 - k) + 1) 0
      simpa using ih hkn'

private lemma revTerms_length (n : ℕ) : (revTerms n).length = n := by
  rw [revTerms_eq, List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp [terms, ih]

private def checkSteps : ℕ → List ℕ → Bool
  | 0, _ => true
  | k + 1, x :: xs => (x == nextFast xs) && checkSteps k xs
  | _ + 1, [] => false

private lemma checkSteps_add (a b : ℕ) (l : List ℕ) :
    checkSteps (a + b) l = (checkSteps a l && checkSteps b (l.drop a)) := by
  induction a generalizing l with
  | zero => simp [checkSteps]
  | succ a ih =>
    cases l with
    | nil =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp [checkSteps]
    | cons x xs =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [checkSteps, List.drop_succ_cons, ih, Bool.and_assoc]

private lemma checkSteps_revTerms (k : ℕ) (l : List ℕ)
    (hchk : checkSteps k l = true) (hdrop : l.drop k = [0]) :
    l = revTerms (k + 1) := by
  induction k generalizing l with
  | zero =>
    simpa [revTerms] using hdrop
  | succ k ih =>
    cases l with
    | nil => simp [checkSteps] at hchk
    | cons x xs =>
      simp only [checkSteps, Bool.and_eq_true, beq_iff_eq] at hchk
      simp only [List.drop_succ_cons] at hdrop
      have hxs : xs = revTerms (k + 1) := ih xs hchk.2 hdrop
      rw [hchk.1, hxs]
      rfl

private def L602 : List ℕ := [
  3, 2, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0,
  0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 1,
  0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 4, 1, 1, 0, 0, 1, 0, 0, 2, 1,
  1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3,
  1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0,
  2, 1, 1, 0, 0, 1, 0, 0, 3, 2, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 1, 0,
  0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1,
  0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 1,
  3, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 3, 1, 1, 0, 0, 1, 0,
  0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1,
  0, 0, 3, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0,
  1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 4, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0,
  1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 0, 2, 1,
  1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3,
  2, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0,
  1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 1, 0,
  0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 1, 3, 1, 1, 0, 0, 1, 0, 0, 2,
  1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 3, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0,
  2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0,
  0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1,
  0, 0
]

set_option maxHeartbeats 8000000 in
private lemma chk1 : checkSteps 100 (L602.drop 501) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma chk2 : checkSteps 100 (L602.drop 401) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma chk3 : checkSteps 100 (L602.drop 301) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma chk4 : checkSteps 100 (L602.drop 201) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma chk5 : checkSteps 100 (L602.drop 101) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma chk6 : checkSteps 101 L602 = true := by decide +kernel

private lemma chk_drop : L602.drop 601 = [0] := by decide +kernel

private lemma L602_eq_revTerms : L602 = revTerms 602 := by
  apply checkSteps_revTerms 601 L602 _ chk_drop
  have h5 : checkSteps 200 (L602.drop 401) = true := by
    rw [show (200 : ℕ) = 100 + 100 by rfl, checkSteps_add, List.drop_drop]
    simpa [chk2] using chk1
  have h4 : checkSteps 300 (L602.drop 301) = true := by
    rw [show (300 : ℕ) = 100 + 200 by rfl, checkSteps_add, List.drop_drop]
    simpa [chk3] using h5
  have h3 : checkSteps 400 (L602.drop 201) = true := by
    rw [show (400 : ℕ) = 100 + 300 by rfl, checkSteps_add, List.drop_drop]
    simpa [chk4] using h4
  have h2 : checkSteps 500 (L602.drop 101) = true := by
    rw [show (500 : ℕ) = 100 + 400 by rfl, checkSteps_add, List.drop_drop]
    simpa [chk5] using h3
  rw [show (601 : ℕ) = 101 + 500 by rfl, checkSteps_add]
  simpa [chk6] using h2

private lemma L602_props :
    L602.getD (602 - 39) 0 = 3 ∧ (L602.take 301).all (fun x => decide (x ≤ 4)) = true := by
  decide +kernel

end SolverH_a330005_H1

theorem OMA.solution : OMA.R_oeis_a330005_R1_H3_R1_H2_R1.H1 := by
  have hprops := SolverH_a330005_H1.L602_props
  rw [SolverH_a330005_H1.L602_eq_revTerms] at hprops
  simp only [List.all_eq_true, decide_eq_true_eq] at hprops
  have ha39 : OMA.S_oeis_a330005.a 39 = 3 := by
    rw [SolverH_a330005_H1.a_eq_revTerms_getD 602 39 (by omega) (by omega)]
    exact hprops.1
  intro n hlo hhi
  refine ⟨39, by omega, by omega, ?_⟩
  rw [ha39]
  rw [SolverH_a330005_H1.a_eq_revTerms_getD 602 n (by omega) hhi]
  have hidx : 602 - n < ((SolverH_a330005_H1.revTerms 602).take 301).length := by
    rw [List.length_take, SolverH_a330005_H1.revTerms_length]
    omega
  have hlen : 602 - n < (SolverH_a330005_H1.revTerms 602).length := by
    rw [SolverH_a330005_H1.revTerms_length]
    omega
  have hget : (SolverH_a330005_H1.revTerms 602).getD (602 - n) 0 =
      ((SolverH_a330005_H1.revTerms 602).take 301)[602 - n]'hidx := by
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_take]
  rw [hget]
  exact hprops.2 _ (List.getElem_mem hidx)
