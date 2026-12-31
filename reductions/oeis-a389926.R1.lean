import OMAStatements.S_oeis_a389926

/-!
# A digit-length dichotomy for the least unused prime walk

Source: Scott R. Shannon, OEIS A389926.
Credit: @kumagi

The walk can gain at most one digit per move. If the total deficit
stays bounded, eventually each width occurs just once. This makes
the upward choice independent of all history, and rules out a second
prime deletion of the preceding width at every late vertex.
-/

namespace OMA.R_oeis_a389926_R1

open OMA.S_oeis_a389926

/-- Small bases certified below by giving explicit digit and divisor data. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≤ 5 ∨ b = 7 →
    ¬ ∃ a : ℕ → ℕ, a 0 = 2 ∧ ∀ i, IsLeast (available b a i) (a (i+1))

/-- At arbitrarily high cutoffs, first passage, if it occurs, is within
a bounded additive distance of the minimum possible time. Only finite
prefixes are quantified over and no passage is required. -/
def H2 : Prop :=
  ∀ b : ℕ, 6 ≤ b → b ≠ 7 → ∃ C : ℕ, ∀ M : ℕ, ∃ k ≥ M,
    ∀ (a : ℕ → ℕ) (t : ℕ), a 0 = 2 →
    (∀ i < t, IsLeast (available b a i) (a (i+1))) →
    (∀ i < t, a i < b^k) → b^k ≤ a t → t ≤ k+C

/-- A static prime-chain obstruction. No initial condition, greedy
history or excluded set. At each vertex take the least prime edit of
the next width, requiring that vertex to have a unique prime parent. -/
def H3 : Prop :=
  ∀ b : ℕ, 6 ≤ b → b ≠ 7 →
    let L (x : ℕ) := (Nat.digits b x).length
    ¬ ∃ w : ℕ → ℕ, ∀ i, (w i).Prime ∧
      IsLeast {q | Nat.Prime q ∧ DigitEdit b (w i) q ∧ L q = L (w i)+1} (w (i+1)) ∧
      {q | Nat.Prime q ∧ DigitEdit b (w (i+1)) q ∧ L q = L (w i)} = {w i}

private theorem same_available (b : ℕ) {a c : ℕ → ℕ} {n : ℕ}
    (h : ∀ j ≤ n, a j = c j) : available b a n = available b c n := by
  ext q
  simp only [available,Set.mem_ofPred_eq,h n le_rfl]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

/-- Finite prefixes determine each other on their common domain. -/
theorem agree (b : ℕ) {a c : ℕ → ℕ} {n : ℕ}
    (h0 : a 0 = c 0)
    (ha : ∀ i < n, IsLeast (available b a i) (a (i+1)))
    (hc : ∀ i < n, IsLeast (available b c i) (c (i+1))) :
    ∀ i ≤ n, a i = c i := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have e := ih (fun i hi => ha i (by omega)) (fun i hi => hc i (by omega))
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · have t := ha n (by omega)
      rw [same_available b e] at t
      exact t.unique (hc n (by omega))
    · exact e i (by omega)

/-- If no finite walk stops, compatible prefixes give an infinite walk. -/
theorem finite_or_infinite (b : ℕ) :
    (∃ (a : ℕ → ℕ) (last : ℕ), a 0 = 2 ∧
      (∀ i < last, IsLeast (available b a i) (a (i+1))) ∧ available b a last = ∅) ∨
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ ∀ i, IsLeast (available b a i) (a (i+1)) := by
  classical
  by_cases stop : ∃ (a : ℕ → ℕ) (last : ℕ), a 0 = 2 ∧
      (∀ i < last, IsLeast (available b a i) (a (i+1))) ∧ available b a last = ∅
  · exact Or.inl stop
  right
  have ex (n : ℕ) : ∃ a : ℕ → ℕ, a 0 = 2 ∧
      ∀ i < n, IsLeast (available b a i) (a (i+1)) := by
    induction n with
    | zero => exact ⟨fun _ => 2,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,legal⟩ := ih
      have h : ∃ q, q ∈ available b a n := Set.nonempty_iff_ne_empty.mpr
        (fun he => stop ⟨a,n,ha,legal,he⟩)
      let c (i : ℕ) := if i ≤ n then a i else Nat.find h
      refine ⟨c,by simp [c,ha],?_⟩
      intro i hi
      rw [same_available b (a := c) (c := a) (fun j hj => if_pos (by omega))]
      by_cases t : i = n
      · subst i
        simp only [c,if_neg (show ¬ n+1 ≤ n by omega)]
        exact ⟨Nat.find_spec h,fun _ u => Nat.find_min' h u⟩
      · rw [show c (i+1) = a (i+1) from if_pos (by omega)]
        exact legal i (by omega)
  choose A hA law using ex
  let a (i : ℕ) := A i i
  have eq (n j : ℕ) (hj : j ≤ n) : a j = A n j :=
    agree b ((hA j).trans (hA n).symm) (law j)
      (fun i hi => law n i (by omega)) j le_rfl
  refine ⟨a,hA 0,fun i => ?_⟩
  rw [same_available b (a := a) (c := A (i+1)) (fun j hj => eq _ j (by omega))]
  exact law (i+1) i (by omega)

/-- A digit edit gains at most one place. A full gain is reversible,
including when other deletions could create leading zeros. -/
theorem gain {b x y : ℕ} (hb : 2 ≤ b) (h : DigitEdit b x y) :
    (Nat.digits b y).length ≤ (Nat.digits b x).length + 1 ∧
    ((Nat.digits b y).length = (Nat.digits b x).length + 1 → DigitEdit b y x) := by
  obtain ⟨l,r,d,hd,⟨hx,hy⟩|⟨hx,hy⟩⟩ := h
  · have ok : ∀ j ∈ l ++ d :: r, j < b := by
      intro j hj
      simp only [List.mem_append,List.mem_cons] at hj
      rcases hj with m|rfl|m
      · exact Nat.digits_lt_base hb (by rw [hx];simp [m])
      · exact hd
      · exact Nat.digits_lt_base hb (by rw [hx];simp [m])
    have len : (l ++ d :: r).length = (Nat.digits b x).length+1 := by rw [hx];simp;omega
    constructor
    · rw [← len,Nat.digits_length_le_iff hb,hy]
      exact Nat.ofDigits_lt_base_pow_length hb ok
    · intro hylen
      have eq : Nat.digits b y = l ++ d :: r :=
        Nat.injOn_ofDigits hb (l ++ d :: r).length
          ⟨hylen.trans len.symm,fun _ hj => Nat.digits_lt_base hb hj⟩ ⟨rfl,ok⟩
          ((Nat.ofDigits_digits _ _).trans hy)
      exact ⟨l,r,d,hd,.inr ⟨eq,by rw [← hx,Nat.ofDigits_digits]⟩⟩
  · have ok : ∀ j ∈ l ++ r, j < b := by
      intro j hj
      apply Nat.digits_lt_base (m := x) hb
      rw [hx]
      simp only [List.mem_append,List.mem_cons] at *
      tauto
    have u : (Nat.digits b y).length ≤ (l++r).length := by
      rw [Nat.digits_length_le_iff hb,hy]
      exact Nat.ofDigits_lt_base_pow_length hb ok
    rw [hx]
    simp only [List.length_append,List.length_cons] at *
    constructor
    · omega
    · intro;omega

theorem no_repetition {b : ℕ} {a : ℕ → ℕ}
    (h : ∀ i, IsLeast (available b a i) (a (i+1))) : Function.Injective a := by
  have ne {i j : ℕ} (lt : i < j) : a j ≠ a i := by
    obtain _|j := j
    · omega
    exact (h j).1.2.2 i (by omega)
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (ne l e.symm).elim
  · exact l
  · exact (ne l e).elim

theorem first_exit {b : ℕ} {a : ℕ → ℕ}
    (h : ∀ i, IsLeast (available b a i) (a (i+1))) (k : ℕ) :
    ∃ t, (∀ i < t, a i < b^k) ∧ b^k ≤ a t := by
  obtain ⟨_,⟨i,rfl⟩,u⟩ := (Set.infinite_range_of_injective (no_repetition h)).exists_gt (b^k)
  have ex : ∃ t, b^k ≤ a t := ⟨i,u.le⟩
  exact ⟨Nat.find ex,fun j hj => lt_of_not_ge (Nat.find_min ex hj),Nat.find_spec ex⟩

/-- If passage times have bounded excess along a cofinal subsequence,
the integer-valued deficit stabilizes. -/
theorem eventual_rise {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ}
    (h : ∀ i, IsLeast (available b a i) (a (i+1)))
    (fast : ∃ C : ℕ, ∀ M : ℕ, ∃ k ≥ M, ∃ t ≤ k+C, b^k ≤ a t) :
    let L (i : ℕ) := (Nat.digits b (a i)).length
    ∃ N : ℕ, ∀ i ≥ N, L (i+1) = L i + 1 ∧ ∀ j < i, L j < L i := by
  intro L
  have step (i : ℕ) : L (i+1) ≤ L i+1 := (gain hb (h i).1.2.1).1
  have top (i : ℕ) : L i ≤ L 0+i := by
    induction i with
    | zero => omega
    | succ i ih => have := step i;omega
  let D (i : ℕ) := L 0+i-L i
  have mono : Monotone D := monotone_nat_of_le_succ (by
    intro i;unfold D;have := step i;omega)
  obtain ⟨C,fast⟩ := fast
  have bound (i : ℕ) : D i ≤ L 0+C := by
    obtain ⟨k,hk,t,ht,v⟩ := fast (L 0+i)
    have lt : k < L t := lt_of_not_ge fun e => v.not_gt ((Nat.digits_length_le_iff hb _).mp e)
    have := top t
    have q := mono (show i ≤ t by omega)
    unfold D at *
    omega
  have sub : Set.range D ⊆ Set.Iic (L 0+C) := by rintro _ ⟨i,rfl⟩; exact bound i
  have bd := ((Set.finite_Iic _).subset sub).bddAbove
  obtain ⟨n,hn⟩ := Nat.sSup_mem (Set.range_nonempty D) bd
  have m {v : ℕ} (hv : v ∈ Set.range D) : v ≤ D n := hn.symm ▸ le_csSup bd hv
  have eq (i : ℕ) (hi : n ≤ i) : D i = D n := le_antisymm (m ⟨i,rfl⟩) (mono hi)
  refine ⟨L 0+2*n,fun i hi => ⟨?_,?_⟩⟩
  · have e := (eq (i+1) (by omega)).trans (eq i (by omega)).symm
    unfold D at e
    have := top i
    have := top (i+1)
    omega
  · intro j hj
    have e := eq i (by omega)
    by_cases hn : n ≤ j
    · have f := eq j hn
      have := top i
      have := top j
      unfold D at e f
      omega
    · have := top j
      have := top i
      unfold D at e
      omega

/-- On the rising tail, a second parent of the old width could not
have been visited. It would beat the next upward step. -/
theorem chain_of_fast {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (ha : a 0 = 2)
    (h : ∀ i, IsLeast (available b a i) (a (i+1)))
    (fast : ∃ C : ℕ, ∀ M : ℕ, ∃ k ≥ M, ∃ t ≤ k+C, b^k ≤ a t) :
    let L (x : ℕ) := (Nat.digits b x).length
    ∃ N : ℕ, ∀ i ≥ N, (a i).Prime ∧
      IsLeast {q | Nat.Prime q ∧ DigitEdit b (a i) q ∧ L q = L (a i)+1} (a (i+1)) ∧
      {q | Nat.Prime q ∧ DigitEdit b (a (i+1)) q ∧ L q = L (a i)} = {a i} := by
  intro L
  obtain ⟨N,rise⟩ := eventual_rise hb h fast
  refine ⟨N,fun i hi => ?_⟩
  have pi : (a i).Prime := by
    cases i with
    | zero => rw [ha];exact Nat.prime_two
    | succ j => exact (h j).1.1
  have u : L (a (i+1)) = L (a i)+1 := (rise i hi).1
  have v : L (a (i+1+1)) = L (a (i+1))+1 := (rise (i+1) (by omega)).1
  have pre (j : ℕ) (hj : j < i) : L (a j) < L (a i) := (rise i hi).2 j hj
  have edit := (h i).1.2.1
  refine ⟨pi,⟨⟨(h i).1.1,edit,u⟩,?_⟩,?_⟩
  · rintro q ⟨pq,eq,lq⟩
    apply (h i).2
    refine ⟨pq,eq,?_⟩
    rintro j hj rfl
    rcases hj.eq_or_lt with rfl|lt
    · omega
    · have := pre j lt;omega
  · ext q
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨pq,eq,lq⟩
      by_contra ne
      have cand : q ∈ available b a (i+1) := by
        refine ⟨pq,eq,?_⟩
        rintro j hj rfl
        by_cases lt : j < i
        · have := pre j lt;omega
        rcases (show j = i ∨ j = i+1 by omega) with rfl|rfl <;> first | contradiction | omega
      have le : L (a (i+1+1)) ≤ L q := Nat.le_length_digits_le b _ _ ((h (i+1)).2 cand)
      omega
    · rintro rfl
      exact ⟨pi,(gain hb edit).2 u,rfl⟩

section Certificates

/-- Enumerate canonical edit positions. Duplicate values need no special handling. -/
private lemma edit_list {b x : ℕ} (hb : 2 ≤ b) {L : List ℕ} (h : Nat.digits b x = L) :
  let E := ((List.range L.length).map fun i =>
      Nat.ofDigits b (L.take i ++ L.drop (i+1))) ++
    ((List.range (L.length+1)).flatMap fun i => (List.range b).map fun d =>
      Nat.ofDigits b (L.take i ++ d :: L.drop i))
  ∀ y : ℕ, DigitEdit b x y ↔ y ∈ E := by
  intro E y
  constructor
  · rintro ⟨l,r,d,hd,⟨a,rfl⟩|⟨a,rfl⟩⟩
    · apply List.mem_append.mpr
      right
      rw [h] at a
      clear h
      subst L
      refine List.mem_flatMap.mpr ⟨l.length,List.mem_range.mpr (by simp),?_⟩
      exact List.mem_map.mpr ⟨d,List.mem_range.mpr hd,by rw [List.take_left,List.drop_left]⟩
    · apply List.mem_append.mpr
      left
      rw [h] at a
      clear h
      subst L
      refine List.mem_map.mpr ⟨l.length,List.mem_range.mpr (by simp),?_⟩
      rw [List.take_left,List.drop_length_add_append]
      rfl
  · have lt (d : ℕ) (m : d ∈ L) : d < b := Nat.digits_lt_base (m := x) (by omega) (by rwa [h])
    intro m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      have u := List.mem_range.mp hi
      have eq := List.take_append_drop i L
      cases e : L.drop i with
      | nil => have : (L.drop i).length = L.length-i := List.length_drop; rw [e,List.length_nil] at this; omega
      | cons d r =>
        rw [e] at eq
        have hd : d ∈ L := by
          rw [← eq]
          simp
        refine ⟨L.take i,r,d,lt d hd,.inr ⟨h.trans eq.symm,?_⟩⟩
        rw [← List.drop_drop,e]
        rfl
    · obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m
      exact ⟨L.take i,L.drop i,d,List.mem_range.mp hd,.inl ⟨h.trans (List.take_append_drop i L).symm,rfl⟩⟩

/-- For a specified move, only competitors strictly below it have to be
eliminated. At a terminal vertex the zero sentinel checks every neighbour. -/
private lemma verify {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} {i x : ℕ} {seen : List ℕ}
    (st : a i = x ∧ ∀ z : ℕ, z ∈ seen ↔ ∃ j ≤ i, a j = z)
    (L cert : List ℕ) (y : ℕ)
    (test : (∀ j ∈ L, j < b) ∧ L.getLast? ≠ some 0 ∧ Nat.ofDigits b L = x ∧
      let E := ((List.range L.length).map fun i =>
          Nat.ofDigits b (L.take i ++ L.drop (i+1))) ++
        ((List.range (L.length+1)).flatMap fun i => (List.range b).map fun d =>
          Nat.ofDigits b (L.take i ++ d :: L.drop i))
      (y = 0 ∨ (y ∈ E ∧ y ∉ seen)) ∧
      ∀ z ∈ E, (y ≠ 0 ∧ y ≤ z) ∨ z < 2 ∨ z ∈ seen ∨
        ∃ d ∈ cert, 2 ≤ d ∧ d < z ∧ z % d = 0) :
    (y ≠ 0 → y.Prime → y ∈ available b a i) ∧
    ∀ z ∈ available b a i, y ≠ 0 ∧ y ≤ z := by
  obtain ⟨small,nz,value,test⟩ := test
  have e : Nat.digits b (a i) = L := by
    rw [st.1,← value]
    refine Nat.digits_ofDigits b hb L small ?_
    intro h g
    exact nz ((List.getLast?_eq_getLast_of_ne_nil h).trans (by rw [g]))
  constructor
  · intro hy py
    obtain ⟨m,t⟩ := test.1.resolve_left hy
    exact ⟨py,(edit_list hb e y).mpr m,fun j hj eq => t ((st.2 y).mpr ⟨j,hj,eq.symm⟩)⟩
  · rintro z ⟨pr,ed,fresh⟩
    rcases test.2 z ((edit_list hb e z).mp ed) with ok|lt|old|⟨d,_,lo,hi,dv⟩
    · exact ok
    · exact (lt.not_ge pr.two_le).elim
    · obtain ⟨j,hj,eq⟩ := (st.2 z).mp old
      exact (fresh j hj eq.symm).elim
    · exact ((Nat.prime_def_lt'.mp pr).2 d lo hi (Nat.dvd_of_mod_eq_zero dv)).elim

private lemma advance {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ}
    (law : ∀ i, (∀ j < i, IsLeast (available b a j) (a (j+1))) →
      available b a i ≠ ∅ → IsLeast (available b a i) (a (i+1))) {i x : ℕ} {seen : List ℕ}
    (st : (a i = x ∧ ∀ z : ℕ, z ∈ seen ↔ ∃ j ≤ i, a j = z) ∧
      ∀ j < i, IsLeast (available b a j) (a (j+1)))
    (L cert : List ℕ) (y : ℕ) (py : y.Prime)
    (test : (∀ j ∈ L, j < b) ∧ L.getLast? ≠ some 0 ∧ Nat.ofDigits b L = x ∧
      let E := ((List.range L.length).map fun i =>
          Nat.ofDigits b (L.take i ++ L.drop (i+1))) ++
        ((List.range (L.length+1)).flatMap fun i => (List.range b).map fun d =>
          Nat.ofDigits b (L.take i ++ d :: L.drop i))
      (y = 0 ∨ (y ∈ E ∧ y ∉ seen)) ∧
      ∀ z ∈ E, (y ≠ 0 ∧ y ≤ z) ∨ z < 2 ∨ z ∈ seen ∨
        ∃ d ∈ cert, 2 ≤ d ∧ d < z ∧ z % d = 0) :
    (a (i+1) = y ∧ ∀ z : ℕ, z ∈ y :: seen ↔ ∃ j ≤ i+1, a j = z) ∧
      ∀ j < i+1, IsLeast (available b a j) (a (j+1)) := by
  obtain ⟨m,u⟩ := verify hb st.1 L cert y test
  have mv := law i st.2 (Set.nonempty_iff_ne_empty.mp ⟨_,m py.ne_zero py⟩)
  have e := le_antisymm (mv.2 (m py.ne_zero py)) (u _ mv.1).2
  refine ⟨⟨e,fun z => ?_⟩,?_⟩
  case refine_2 =>
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
    · exact mv
    · exact st.2 _ lt
  rw [List.mem_cons,st.1.2]
  constructor
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact ⟨_,le_rfl,e⟩
    · exact ⟨j,by omega,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    rcases hj.eq_or_lt with rfl|lt
    · exact Or.inl e
    · exact Or.inr ⟨j,by omega,rfl⟩

private lemma finish {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ}
    {i x : ℕ} {seen : List ℕ}
    (st : (a i = x ∧ ∀ z : ℕ, z ∈ seen ↔ ∃ j ≤ i, a j = z) ∧
      ∀ j < i, IsLeast (available b a j) (a (j+1)))
    (L cert : List ℕ)
    (test : (∀ j ∈ L, j < b) ∧ L.getLast? ≠ some 0 ∧ Nat.ofDigits b L = x ∧
      let E := ((List.range L.length).map fun i =>
          Nat.ofDigits b (L.take i ++ L.drop (i+1))) ++
        ((List.range (L.length+1)).flatMap fun i => (List.range b).map fun d =>
          Nat.ofDigits b (L.take i ++ d :: L.drop i))
      (0 = 0 ∨ (0 ∈ E ∧ 0 ∉ seen)) ∧
      ∀ z ∈ E, (0 ≠ 0 ∧ 0 ≤ z) ∨ z < 2 ∨ z ∈ seen ∨
        ∃ d ∈ cert, 2 ≤ d ∧ d < z ∧ z % d = 0) : (∀ j < i, IsLeast (available b a j) (a (j+1))) ∧
          available b a i = ∅ ∧ a i = x := by
  refine ⟨st.2,Set.eq_empty_of_forall_notMem ?_,st.1.1⟩
  exact fun z hz => ((verify hb st.1 L cert 0 test).2 _ hz).1 rfl

private lemma start (b : ℕ) {a : ℕ → ℕ} (h : a 0 = 2) :
    (a 0 = 2 ∧ ∀ z : ℕ, z ∈ [2] ↔ ∃ j ≤ 0, a j = z) ∧
      ∀ j < 0, IsLeast (available b a j) (a (j+1)) := by
  exact ⟨⟨h,by simp [h,eq_comm]⟩,by simp⟩

private lemma run (b : ℕ) : ∃ a : ℕ → ℕ, a 0 = 2 ∧
    ∀ i, (∀ j < i, IsLeast (available b a j) (a (j+1))) →
      available b a i ≠ ∅ → IsLeast (available b a i) (a (i+1)) := by
  rcases finite_or_infinite b with ⟨a,t,ha,h,endpt⟩|⟨a,ha,h⟩
  · refine ⟨a,ha,?_⟩
    intro i prev live
    rcases lt_trichotomy i t with lt|rfl|lt
    · exact h _ lt
    · exact (live endpt).elim
    · have e := (prev t lt).1
      rw [endpt] at e
      exact e.elim
  · exact ⟨a,ha,fun i _ _ => h i⟩

private lemma excludes {b n x : ℕ}
    (cert : ∃ a : ℕ → ℕ, a 0 = 2 ∧ (∀ j < n, IsLeast (available b a j) (a (j+1))) ∧
      available b a n = ∅ ∧ a n = x) :
    ¬ ∃ c : ℕ → ℕ, c 0 = 2 ∧ ∀ i, IsLeast (available b c i) (c (i+1)) := by
  obtain ⟨a,ha,h,t,_⟩ := cert
  rintro ⟨c,hc,l⟩
  have u := (l n).1
  rw [same_available b (agree b (hc.trans ha.symm) (fun j _ => l j) h),t] at u
  exact u.elim

-- 4 terms, final prime 3.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem base3 :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ (∀ j < 3, IsLeast (available 3 a j) (a (j+1))) ∧
      available 3 a 3 = ∅ ∧ a 3 = 3 := by
  obtain ⟨a,ha,h⟩ := run 3
  refine ⟨a,ha,?_⟩
  have hb : 2 ≤ 3 := by decide
  have s0 := start 3 ha
  have s1 := advance hb h s0 [2] [] 5 (by norm_num) (by decide +kernel)
  have s2 := advance hb h s1 [2,1] [] 11 (by norm_num) (by decide +kernel)
  have s3 := advance hb h s2 [2,0,1] [] 3 (by norm_num) (by decide +kernel)
  exact finish hb s3 [0,1] [2,3] (by decide +kernel)

-- 43 terms, final prime 103.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem base2 :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ (∀ j < 42, IsLeast (available 2 a j) (a (j+1))) ∧
      available 2 a 42 = ∅ ∧ a 42 = 103 := by
  obtain ⟨a,ha,h⟩ := run 2
  refine ⟨a,ha,?_⟩
  have hb : 2 ≤ 2 := by decide
  have s0 := start 2 ha
  have s1 := advance hb h s0 [0,1] [2] 5 (by norm_num) (by decide +kernel)
  have s2 := advance hb h s1 [1,0,1] [] 3 (by norm_num) (by decide +kernel)
  have s3 := advance hb h s2 [1,1] [2] 7 (by norm_num) (by decide +kernel)
  have s4 := advance hb h s3 [1,1,1] [] 11 (by norm_num) (by decide +kernel)
  have s5 := advance hb h s4 [1,1,0,1] [] 19 (by norm_num) (by decide +kernel)
  have s6 := advance hb h s5 [1,1,0,0,1] [3,5] 37 (by norm_num) (by decide +kernel)
  have s7 := advance hb h s6 [1,0,1,0,0,1] [] 17 (by norm_num) (by decide +kernel)
  have s8 := advance hb h s7 [1,0,0,0,1] [2,3,5] 41 (by norm_num) (by decide +kernel)
  have s9 := advance hb h s8 [1,0,0,1,0,1] [2,3,5] 73 (by norm_num) (by decide +kernel)
  have s10 := advance hb h s9 [1,0,0,1,0,0,1] [2,3] 137 (by norm_num) (by decide +kernel)
  have s11 := advance hb h s10 [1,0,0,1,0,0,0,1] [2,3,5] 277 (by norm_num) (by decide +kernel)
  have s12 := advance hb h s11 [1,0,1,0,1,0,0,0,1] [2,3,7] 139 (by norm_num) (by decide +kernel)
  have s13 := advance hb h s12 [1,1,0,1,0,0,0,1] [] 67 (by norm_num) (by decide +kernel)
  have s14 := advance hb h s13 [1,1,0,0,0,0,1] [3,5] 131 (by norm_num) (by decide +kernel)
  have s15 := advance hb h s14 [1,1,0,0,0,0,0,1] [2,3,5,7] 263 (by norm_num) (by decide +kernel)
  have s16 := advance hb h s15 [1,1,1,0,0,0,0,0,1] [3] 523 (by norm_num) (by decide +kernel)
  have s17 := advance hb h s16 [1,1,0,1,0,0,0,0,0,1] [2,3,5,7] 1051 (by norm_num) (by decide +kernel)
  have s18 := advance hb h s17 [1,1,0,1,1,0,0,0,0,0,1] [3,5,7,17] 2099 (by norm_num) (by decide +kernel)
  have s19 := advance hb h s18 [1,1,0,0,1,1,0,0,0,0,0,1] [3,7] 1049 (by norm_num) (by decide +kernel)
  have s20 := advance hb h s19 [1,0,0,1,1,0,0,0,0,0,1] [5] 521 (by norm_num) (by decide +kernel)
  have s21 := advance hb h s20 [1,0,0,1,0,0,0,0,0,1] [3] 257 (by norm_num) (by decide +kernel)
  have s22 := advance hb h s21 [1,0,0,0,0,0,0,0,1] [2,3,5,11,23] 577 (by norm_num) (by decide +kernel)
  have s23 := advance hb h s22 [1,0,0,0,0,0,1,0,0,1] [2,3,5,17] 1153 (by norm_num) (by decide +kernel)
  have s24 := advance hb h s23 [1,0,0,0,0,0,0,1,0,0,1] [2,3] 641 (by norm_num) (by decide +kernel)
  have s25 := advance hb h s24 [1,0,0,0,0,0,0,1,0,1] [2,3,5] 1283 (by norm_num) (by decide +kernel)
  have s26 := advance hb h s25 [1,1,0,0,0,0,0,0,1,0,1] [5,7] 643 (by norm_num) (by decide +kernel)
  have s27 := advance hb h s26 [1,1,0,0,0,0,0,1,0,1] [2,3,5,7,17] 1291 (by norm_num) (by decide +kernel)
  have s28 := advance hb h s27 [1,1,0,1,0,0,0,0,1,0,1] [3] 647 (by norm_num) (by decide +kernel)
  have s29 := advance hb h s28 [1,1,1,0,0,0,0,1,0,1] [2,3,5,17,19] 1303 (by norm_num) (by decide +kernel)
  have s30 := advance hb h s29 [1,1,1,0,1,0,0,0,1,0,1] [2,3,5,7,13,19,23] 2647 (by norm_num) (by decide +kernel)
  have s31 := advance hb h s30 [1,1,1,0,1,0,1,0,0,1,0,1] [] 599 (by norm_num) (by decide +kernel)
  have s32 := advance hb h s31 [1,1,1,0,1,0,1,0,0,1] [3,5,13] 311 (by norm_num) (by decide +kernel)
  have s33 := advance hb h s32 [1,1,1,0,1,1,0,0,1] [5] 151 (by norm_num) (by decide +kernel)
  have s34 := advance hb h s33 [1,1,1,0,1,0,0,1] [] 23 (by norm_num) (by decide +kernel)
  have s35 := advance hb h s34 [1,1,1,0,1] [3] 43 (by norm_num) (by decide +kernel)
  have s36 := advance hb h s35 [1,1,0,1,0,1] [3] 83 (by norm_num) (by decide +kernel)
  have s37 := advance hb h s36 [1,1,0,0,1,0,1] [3,5] 163 (by norm_num) (by decide +kernel)
  have s38 := advance hb h s37 [1,1,0,0,0,1,0,1] [2,3,5,17] 331 (by norm_num) (by decide +kernel)
  have s39 := advance hb h s38 [1,1,0,1,0,0,1,0,1] [3] 167 (by norm_num) (by decide +kernel)
  have s40 := advance hb h s39 [1,1,1,0,0,1,0,1] [3] 71 (by norm_num) (by decide +kernel)
  have s41 := advance hb h s40 [1,1,1,0,0,0,1] [2,3,5,11] 199 (by norm_num) (by decide +kernel)
  have s42 := advance hb h s41 [1,1,1,0,0,0,1,1] [3] 103 (by norm_num) (by decide +kernel)
  exact finish hb s42 [1,1,1,0,0,1,1] [2,3,5,7] (by decide +kernel)

-- 23 terms, final prime 947.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem base5 :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ (∀ j < 22, IsLeast (available 5 a j) (a (j+1))) ∧
      available 5 a 22 = ∅ ∧ a 22 = 947 := by
  obtain ⟨a,ha,h⟩ := run 5
  refine ⟨a,ha,?_⟩
  have hb : 2 ≤ 5 := by decide
  have s0 := start 5 ha
  have s1 := advance hb h s0 [2] [] 7 (by norm_num) (by decide +kernel)
  have s2 := advance hb h s1 [2,1] [2,3,5] 37 (by norm_num) (by decide +kernel)
  have s3 := advance hb h s2 [2,2,1] [2] 137 (by norm_num) (by decide +kernel)
  have s4 := advance hb h s3 [2,2,0,1] [2,3,7] 677 (by norm_num) (by decide +kernel)
  have s5 := advance hb h s4 [2,0,2,0,1] [2] 127 (by norm_num) (by decide +kernel)
  have s6 := advance hb h s5 [2,0,0,1] [2,3,5,7] 647 (by norm_num) (by decide +kernel)
  have s7 := advance hb h s6 [2,4,0,0,1] [2,3,5,7,17,23,41,43] 4397 (by norm_num) (by decide +kernel)
  have s8 := advance hb h s7 [2,4,0,0,2,1] [] 877 (by norm_num) (by decide +kernel)
  have s9 := advance hb h s8 [2,0,0,2,1] [2,3,5,7,11,19,41] 4877 (by norm_num) (by decide +kernel)
  have s10 := advance hb h s9 [2,0,0,4,2,1] [3] 977 (by norm_num) (by decide +kernel)
  have s11 := advance hb h s10 [2,0,4,2,1] [3] 197 (by norm_num) (by decide +kernel)
  have s12 := advance hb h s11 [2,4,2,1] [3] 47 (by norm_num) (by decide +kernel)
  have s13 := advance hb h s12 [2,4,1] [2,3] 227 (by norm_num) (by decide +kernel)
  have s14 := advance hb h s13 [2,0,4,1] [2,3] 727 (by norm_num) (by decide +kernel)
  have s15 := advance hb h s14 [2,0,4,0,1] [2,3,5,7] 3637 (by norm_num) (by decide +kernel)
  have s16 := advance hb h s15 [2,2,0,4,0,1] [2,3,7,11] 17387 (by norm_num) (by decide +kernel)
  have s17 := advance hb h s16 [2,2,0,4,2,0,1] [2,3,11] 86137 (by norm_num) (by decide +kernel)
  have s18 := advance hb h s17 [2,2,0,4,2,2,0,1] [2] 17137 (by norm_num) (by decide +kernel)
  have s19 := advance hb h s18 [2,2,0,2,2,0,1] [2,3,7,23] 4637 (by norm_num) (by decide +kernel)
  have s20 := advance hb h s19 [2,2,0,2,2,1] [] 887 (by norm_num) (by decide +kernel)
  have s21 := advance hb h s20 [2,2,0,2,1] [2,3,5,11,19,23,41] 4447 (by norm_num) (by decide +kernel)
  have s22 := advance hb h s21 [2,4,2,0,2,1] [3,7,17] 947 (by norm_num) (by decide +kernel)
  exact finish hb s22 [2,4,2,2,1] [2,3,5,7,11,19,29,47] (by decide +kernel)

-- 30 terms, final prime 67137547.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem base4 :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ (∀ j < 29, IsLeast (available 4 a j) (a (j+1))) ∧
      available 4 a 29 = ∅ ∧ a 29 = 67137547 := by
  obtain ⟨a,ha,h⟩ := run 4
  refine ⟨a,ha,?_⟩
  have hb : 2 ≤ 4 := by decide
  have s0 := start 4 ha
  have s1 := advance hb h s0 [2] [2,3] 11 (by norm_num) (by decide +kernel)
  have s2 := advance hb h s1 [3,2] [] 3 (by norm_num) (by decide +kernel)
  have s3 := advance hb h s2 [3] [] 7 (by norm_num) (by decide +kernel)
  have s4 := advance hb h s3 [3,1] [] 19 (by norm_num) (by decide +kernel)
  have s5 := advance hb h s4 [3,0,1] [2] 67 (by norm_num) (by decide +kernel)
  have s6 := advance hb h s5 [3,0,0,1] [2,7] 263 (by norm_num) (by decide +kernel)
  have s7 := advance hb h s6 [3,1,0,0,1] [5] 71 (by norm_num) (by decide +kernel)
  have s8 := advance hb h s7 [3,1,0,1] [] 17 (by norm_num) (by decide +kernel)
  have s9 := advance hb h s8 [1,0,1] [2] 5 (by norm_num) (by decide +kernel)
  have s10 := advance hb h s9 [1,1] [2,3] 23 (by norm_num) (by decide +kernel)
  have s11 := advance hb h s10 [3,1,1] [] 83 (by norm_num) (by decide +kernel)
  have s12 := advance hb h s11 [3,0,1,1] [2,3,5,17] 331 (by norm_num) (by decide +kernel)
  have s13 := advance hb h s12 [3,2,0,1,1] [2,3,7] 1291 (by norm_num) (by decide +kernel)
  have s14 := advance hb h s13 [3,2,0,0,1,1] [2,3,17] 4363 (by norm_num) (by decide +kernel)
  have s15 := advance hb h s14 [3,2,0,0,1,0,1] [2,3] 1091 (by norm_num) (by decide +kernel)
  have s16 := advance hb h s15 [3,0,0,1,0,1] [2,3,5,7,11,17,23,41] 4483 (by norm_num) (by decide +kernel)
  have s17 := advance hb h s16 [3,0,0,2,1,0,1] [2,3] 1123 (by norm_num) (by decide +kernel)
  have s18 := advance hb h s17 [3,0,2,1,0,1] [2,3,5] 283 (by norm_num) (by decide +kernel)
  have s19 := advance hb h s18 [3,2,1,0,1] [2,3,7] 1051 (by norm_num) (by decide +kernel)
  have s20 := advance hb h s19 [3,2,1,0,0,1] [2,3,5,7,13,43,53] 4219 (by norm_num) (by decide +kernel)
  have s21 := advance hb h s20 [3,2,3,1,0,0,1] [2,3,5,17,31] 16699 (by norm_num) (by decide +kernel)
  have s22 := advance hb h s21 [3,2,3,0,1,0,0,1] [2,3,5,11,43] 65851 (by norm_num) (by decide +kernel)
  have s23 := advance hb h s22 [3,2,3,0,1,0,0,0,1] [2,3,17,101,109] 262459 (by norm_num) (by decide +kernel)
  have s24 := advance hb h s23 [3,2,3,0,1,0,0,0,0,1] [2,3,5,7,11] 1048891 (by norm_num) (by decide +kernel)
  have s25 := advance hb h s24 [3,2,3,0,1,0,0,0,0,0,1] [2,3,7,11,13,19,163] 4195531 (by norm_num) (by decide +kernel)
  have s26 := advance hb h s25 [3,2,0,3,0,1,0,0,0,0,0,1] [2,3,5,11,17,29,383] 16782091 (by norm_num) (by decide +kernel)
  have s27 := advance hb h s26 [3,2,0,0,3,0,1,0,0,0,0,0,1] [2,3,7,19,23,67,421,439] 67128331 (by norm_num) (by decide +kernel)
  have s28 := advance hb h s27 [3,2,0,0,0,3,0,1,0,0,0,0,0,1] [2,3,5,7,11,13,19,29,37,43,59,71,107,181,557,947] 268553227 (by norm_num) (by decide +kernel)
  have s29 := advance hb h s28 [3,2,0,0,0,3,0,3,1,0,0,0,0,0,1] [3] 67137547 (by norm_num) (by decide +kernel)
  exact finish hb s29 [3,2,0,0,0,0,3,1,0,0,0,0,0,1] [2,3,5,7,11,13,17,19,23,29,31,41,59,61,67,89,197,251,569,2719,11617,20129] (by decide +kernel)

-- 36 terms, final prime 80707343.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem base7 :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ (∀ j < 35, IsLeast (available 7 a j) (a (j+1))) ∧
      available 7 a 35 = ∅ ∧ a 35 = 80707343 := by
  obtain ⟨a,ha,h⟩ := run 7
  refine ⟨a,ha,?_⟩
  have hb : 2 ≤ 7 := by decide
  have s0 := start 7 ha
  have s1 := advance hb h s0 [2] [2,3] 17 (by norm_num) (by decide +kernel)
  have s2 := advance hb h s1 [3,2] [] 3 (by norm_num) (by decide +kernel)
  have s3 := advance hb h s2 [3] [2,3] 23 (by norm_num) (by decide +kernel)
  have s4 := advance hb h s3 [2,3] [2,11] 149 (by norm_num) (by decide +kernel)
  have s5 := advance hb h s4 [2,0,3] [2,3,5] 1031 (by norm_num) (by decide +kernel)
  have s6 := advance hb h s5 [2,0,0,3] [2,3,5,7,19] 7219 (by norm_num) (by decide +kernel)
  have s7 := advance hb h s6 [2,2,0,0,3] [2,3,5,7,19,31,97] 50539 (by norm_num) (by decide +kernel)
  have s8 := advance hb h s7 [6,2,2,0,0,3] [2,31] 7321 (by norm_num) (by decide +kernel)
  have s9 := advance hb h s8 [6,2,2,0,3] [2,5] 1049 (by norm_num) (by decide +kernel)
  have s10 := advance hb h s9 [6,2,0,3] [2,3] 167 (by norm_num) (by decide +kernel)
  have s11 := advance hb h s10 [6,2,3] [2,3] 853 (by norm_num) (by decide +kernel)
  have s12 := advance hb h s11 [6,2,3,2] [2,5,11] 4969 (by norm_num) (by decide +kernel)
  have s13 := advance hb h s12 [6,2,3,0,2] [2] 709 (by norm_num) (by decide +kernel)
  have s14 := advance hb h s13 [2,3,0,2] [2] 101 (by norm_num) (by decide +kernel)
  have s15 := advance hb h s14 [3,0,2] [2,3,7,13,17,19,23] 787 (by norm_num) (by decide +kernel)
  have s16 := advance hb h s15 [3,0,2,2] [2,5] 4903 (by norm_num) (by decide +kernel)
  have s17 := advance hb h s16 [3,0,2,0,2] [2,5,13,19] 34303 (by norm_num) (by decide +kernel)
  have s18 := advance hb h s17 [3,0,0,2,0,2] [2,3,5,7,13,17,19,47,109] 240131 (by norm_num) (by decide +kernel)
  have s19 := advance hb h s18 [3,4,0,0,2,0,2] [2,3,11] 38447 (by norm_num) (by decide +kernel)
  have s20 := advance hb h s19 [3,4,0,0,2,2] [2,3,17] 5519 (by norm_num) (by decide +kernel)
  have s21 := advance hb h s20 [3,4,0,2,2] [2,3,5,11] 38629 (by norm_num) (by decide +kernel)
  have s22 := advance hb h s21 [3,2,4,0,2,2] [2,3,5] 5701 (by norm_num) (by decide +kernel)
  have s23 := advance hb h s22 [3,2,4,2,2] [2,3,5,29] 34513 (by norm_num) (by decide +kernel)
  have s24 := advance hb h s23 [3,2,4,2,0,2] [2,3,29] 4931 (by norm_num) (by decide +kernel)
  have s25 := advance hb h s24 [3,4,2,0,2] [2,3,5,11,19,41] 34429 (by norm_num) (by decide +kernel)
  have s26 := advance hb h s25 [3,4,2,2,0,2] [2,3,5,7,11,13,17,41,281] 241013 (by norm_num) (by decide +kernel)
  have s27 := advance hb h s26 [3,4,4,2,2,0,2] [2,3,67] 1652801 (by norm_num) (by decide +kernel)
  have s28 := advance hb h s27 [3,4,4,2,2,0,0,2] [2,3,17,31] 11564129 (by norm_num) (by decide +kernel)
  have s29 := advance hb h s28 [3,4,4,2,0,2,0,0,2] [2,3,5,19,31,37,43,619] 80948717 (by norm_num) (by decide +kernel)
  have s30 := advance hb h s29 [3,4,0,4,2,0,2,0,0,2] [3] 11563933 (by norm_num) (by decide +kernel)
  have s31 := advance hb h s30 [3,4,0,2,0,2,0,0,2] [2,3,5,11,43,211,977] 80943229 (by norm_num) (by decide +kernel)
  have s32 := advance hb h s31 [3,4,0,2,0,0,2,0,0,2] [5] 11530319 (by norm_num) (by decide +kernel)
  have s33 := advance hb h s32 [3,4,0,2,0,0,0,0,2] [2,3,5,43,53] 80707931 (by norm_num) (by decide +kernel)
  have s34 := advance hb h s33 [3,4,0,2,0,0,0,0,0,2] [2,3,131] 11529731 (by norm_num) (by decide +kernel)
  have s35 := advance hb h s34 [3,4,2,0,0,0,0,0,2] [2,3,5,59] 80707343 (by norm_num) (by decide +kernel)
  exact finish hb s35 [3,4,2,0,0,0,0,0,0,2] [2,3,5,7,11,13,17,19,29,59,71,139,331,389,571,1999,2179,2539,2677,17551] (by decide +kernel)

theorem H1_holds : H1 := by
  intro b hb low
  rcases low with le|rfl
  · interval_cases b
    · exact excludes base2
    · exact excludes base3
    · exact excludes base4
    · exact excludes base5
  · exact excludes base7

end Certificates

open scoped Classical
open Finset

/-- A finite quantitative restriction. For b greater than two, X(j)
is the last vertex just before the first crossing of b^(j+1).
Every extra prime parent of X(j+1) with j+1 digits, other than X(j),
costs a distinct additional step before hitting b^k. -/
theorem record_budget {a : ℕ → ℕ} {b k t : ℕ} (hb : 2 < b) (ha : a 0 = 2)
    (h : ∀ i < t, IsLeast (available b a i) (a (i+1))) (cross : b^k ≤ a t) :
    let L (q : ℕ) := (Nat.digits b q).length
    ∃ r : ℕ → ℕ, (∀ j < k, r j < t ∧ L (a (r j)) = j+1 ∧
        (∀ i ≤ r j, a i < b^(j+1)) ∧ b^(j+1) ≤ a (r j + 1)) ∧
      let X (j : ℕ) := a (r j)
      let extra (j : ℕ) := if j+1 < k then
        (range (b^(j+1))).filter fun q =>
          q.Prime ∧ DigitEdit b (X (j+1)) q ∧ L q = j+1 ∧ q ≠ X j
        else ∅
      k + (∑ j ∈ range k, (extra j).card) ≤ t := by
  classical
  intro L
  have h2 : 2 ≤ b := by omega
  have recs (j : ℕ) : ∃ r : ℕ, j < k → r < t ∧ L (a r) = j+1 ∧
        (∀ i ≤ r, a i < b^(j+1)) ∧ b^(j+1) ≤ a (r+1) := by
    by_cases lt : j < k
    · have v : b^(j+1) ≤ a t := (Nat.pow_le_pow_right (by omega) lt).trans cross
      have ex : ∃ i, b^(j+1) ≤ a i := ⟨t,v⟩
      let n := Nat.find ex
      have u : b^(j+1) ≤ a n := Nat.find_spec ex
      have nt : n ≤ t := Nat.find_min' ex v
      have w : b ≤ b^(j+1) := Nat.le_self_pow (by omega) _
      have nz : n ≠ 0 := by intro e;rw [e,ha] at u;omega
      let r := n-1
      have e : r+1 = n := by unfold r;omega
      have ps (i : ℕ) (hi : i ≤ r) : a i < b^(j+1) :=
        lt_of_not_ge (Nat.find_min ex (show i < n by omega))
      rw [← e] at u
      have g : L (a (r+1)) ≤ L (a r)+1 := (gain h2 (h r (by omega)).1.2.1).1
      have lo : j+1 < L (a (r+1)) := lt_of_not_ge fun q =>
        u.not_gt ((Nat.digits_length_le_iff h2 _).mp q)
      have hi : L (a r) ≤ j+1 := (Nat.digits_length_le_iff h2 _).mpr (ps r le_rfl)
      exact ⟨r,fun _ => ⟨by omega,by omega,ps,u⟩⟩
    · exact ⟨0,fun l => (lt l).elim⟩
  choose r hr using recs
  refine ⟨r,hr,?_⟩
  intro X extra
  let F (j : ℕ) := insert (X j) (extra j)
  have spec (j : ℕ) (_hj : j < k) (q : ℕ) (m : q ∈ extra j) :
      j+1 < k ∧ q.Prime ∧ DigitEdit b (X (j+1)) q ∧ L q = j+1 ∧ q ≠ X j := by
    unfold extra at m
    split at m
    · exact ⟨by assumption,(mem_filter.mp m).2⟩
    · simp at m
  have width (j : ℕ) (hj : j < k) (q : ℕ) (m : q ∈ F j) : L q = j+1 := by
    rcases mem_insert.mp m with rfl|u
    · exact (hr j hj).2.1
    · exact (spec j hj q u).2.2.2.1
  have dis : (↑(range k) : Set ℕ).PairwiseDisjoint F := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i hi j hj ⟨q,m⟩
    obtain ⟨mi,mj⟩ := mem_inter.mp m
    exact Nat.succ.inj ((width i (mem_range.mp hi) q mi).symm.trans (width j (mem_range.mp hj) q mj))
  have sub : (range k).biUnion F ⊆ (range t).image a := by
    intro q m
    obtain ⟨j,hj,s⟩ := mem_biUnion.mp m
    have jk := mem_range.mp hj
    rcases mem_insert.mp s with rfl|u
    · exact mem_image.mpr ⟨r j,mem_range.mpr (hr j jk).1,rfl⟩
    obtain ⟨l,pr,ed,w,_⟩ := spec j jk q u
    obtain ⟨v,_,_,big⟩ := hr (j+1) l
    by_contra no
    have av : q ∈ available b a (r (j+1)) := by
      refine ⟨pr,ed,fun i hi eq => no ?_⟩
      exact mem_image.mpr ⟨i,mem_range.mpr (hi.trans_lt v),eq.symm⟩
    have qe := big.trans ((h _ v).2 av)
    have he : L q ≤ j+1+1 := by omega
    exact qe.not_gt ((Nat.digits_length_le_iff h2 q).mp he)
  have cost (j : ℕ) (hj : j ∈ range k) : (F j).card = 1+(extra j).card := by
    have ne : X j ∉ extra j := fun m => (spec j (mem_range.mp hj) _ m).2.2.2.2 rfl
    rw [show F j = insert (X j) (extra j) by rfl,card_insert_of_notMem ne,add_comm]
  have total := (card_le_card sub).trans (card_image_le.trans (card_range t).le)
  rw [card_biUnion dis,sum_congr rfl cost,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at total
  exact total

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a389926.main := by
  intro small delay static b hb
  rcases finite_or_infinite b with ans|⟨a,ha,h⟩
  · exact ans
  exfalso
  by_cases low : b ≤ 5 ∨ b = 7
  · exact small b hb low ⟨a,ha,h⟩
  obtain ⟨C,hC⟩ := delay b (by omega) (by omega)
  have fast : ∃ C : ℕ, ∀ M : ℕ, ∃ k ≥ M, ∃ t ≤ k+C, b^k ≤ a t := by
    refine ⟨C,fun M => ?_⟩
    obtain ⟨k,hk,cut⟩ := hC M
    obtain ⟨t,ps,atcut⟩ := first_exit h k
    exact ⟨k,hk,t,cut a t ha (fun i _ => h i) ps atcut,atcut⟩
  obtain ⟨N,chain⟩ := chain_of_fast hb ha h fast
  exact static b (by omega) (by omega) ⟨fun i => a (N+i),fun i => chain (N+i) (by omega)⟩

end OMA.R_oeis_a389926_R1
