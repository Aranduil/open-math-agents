import OMAStatements.S_mo_381384

-- Credit: @er3s56
-- Source: https://mathoverflow.net/questions/381384
namespace OMA.R_mo_381384_R2
open OMA.S_mo_381384

/-!
Every dyadic block containing a prime has one with low bits from a
common list (H1). Prime-free blocks impose no condition. H2 asks for
polynomial-size circuits for a single primality test, with no search.
We compile at most two blocks per bit, plus endpoint tests. The proof
checks wire indices and evaluations, with an explicit polynomial size.
-/

-- Substitution of constants and input wires, with relocation of all gate references.
private theorem relocate {m : ℕ} (c : List (Gate m))
    (hv : ∀ i (hi : i < c.length), (c)[i].Valid i)
    (d : ℕ) (wire : Fin m ⊕ Fin m → (Fin m ⊕ Fin m) ⊕ Bool) :
    ∃ r : List (Gate m), r.length = c.length ∧
      (∀ i (hi : i < r.length), r[i].Valid (d + i)) ∧
      ∀ (x : Fin m ⊕ Fin m → Bool) (pre : Array Bool), pre.size = d →
        r.foldl (fun a g => a.push (g.eval x a)) pre =
          pre ++ c.foldl (fun a g => a.push
            (g.eval (fun i => Sum.elim x id (wire i)) a)) #[] := by
  let f : Gate m → Gate m := fun g => match g with
    | .input i => Sum.elim Gate.input Gate.const (wire i)
    | .const b => .const b
    | .and i j => .and (d + i) (d + j)
    | .not i => .not (d + i)
  refine ⟨c.map f, List.length_map f, ?_, ?_⟩
  · intro i hi
    rw [List.getElem_map]
    rw [List.length_map] at hi
    have h := hv i hi
    generalize (c)[i] = g at h ⊢
    cases g with
    | input j => cases he : wire j <;> simp [f, he, Gate.Valid]
    | const => trivial
    | and j k => simpa [f, Gate.Valid] using h
    | not j => simpa [f, Gate.Valid] using h
  · intro x pre hpre
    have hgate : ∀ g : Gate m, ∀ a : Array Bool,
        (f g).eval x (pre ++ a) = g.eval (fun i => Sum.elim x id (wire i)) a := by
      intro g a
      have hread : ∀ i, (pre ++ a)[d + i]? = a[i]? := by
        intro i
        rw [Array.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
      cases g with
      | input i => cases he : wire i <;> simp [f, he, Gate.eval]
      | const => rfl
      | and i j => simp [f, Gate.eval, hread]
      | not i => simp [f, Gate.eval, hread]
    have hfold : ∀ (l : List (Gate m)) (a : Array Bool),
        (l.map f).foldl (fun b g => b.push (g.eval x b)) (pre ++ a) =
          pre ++ l.foldl (fun b g => b.push
            (g.eval (fun i => Sum.elim x id (wire i)) b)) a := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons g l ih =>
        intro a
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, hgate, Array.push_append]
        exact ih _
    simpa only [Array.append_empty] using hfold c #[]

private theorem values_size {m : ℕ} (c : List (Gate m))
    (x : Fin m ⊕ Fin m → Bool) (a : Array Bool) :
    (c.foldl (fun b g => b.push (g.eval x b)) a).size = a.size + c.length := by
  induction c generalizing a with
  | nil => simp
  | cons g c ih =>
    rw [List.foldl_cons, ih, Array.size_push, List.length_cons]
    omega

private theorem valid_append {m : ℕ} (c d : List (Gate m))
    (hc : ∀ i (hi : i < c.length), (c)[i].Valid i)
    (hd : ∀ i (hi : i < d.length), d[i].Valid (c.length + i)) :
    ∀ i (hi : i < (c ++ d).length), (c ++ d)[i].Valid i := by
  intro i hi
  by_cases h : i < c.length
  · rw [List.getElem_append_left h]
    exact hc i h
  · rw [List.getElem_append_right (by omega)]
    have hv := hd (i - c.length) (by rw [List.length_append] at hi; omega)
    rwa [Nat.add_sub_of_le (by omega : c.length ≤ i)] at hv

private theorem valid_last {m : ℕ} (c : List (Gate m)) (g : Gate m)
    (hc : ∀ i (hi : i < c.length), (c)[i].Valid i) (hg : g.Valid c.length) :
    ∀ i (hi : i < (c ++ [g]).length), (c ++ [g])[i].Valid i := by
  apply valid_append _ _ hc
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst i
  exact hg

private theorem negate {m : ℕ} (c : List (Gate m)) (hp : 0 < c.length)
    (hv : ∀ i (hi : i < c.length), (c)[i].Valid i) :
    ∃ r : List (Gate m), r.length = c.length + 1 ∧
      (∀ i (hi : i < r.length), r[i].Valid i) ∧
      ∀ x, output r x = !(output c x) := by
  refine ⟨c ++ [.not (c.length - 1)], by simp,
    valid_last _ _ hv (by simp only [Gate.Valid]; omega), ?_⟩
  intro x
  simp only [output]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Array.back?_push]
  rw [Array.back?_eq_getElem?, values_size, Array.size_empty, Nat.zero_add]
  rfl

private theorem conjoin {m : ℕ} (c d : List (Gate m)) (hc : 0 < c.length)
    (hd : 0 < d.length) (hv : ∀ i (hi : i < c.length), (c)[i].Valid i)
    (hw : ∀ i (hi : i < d.length), d[i].Valid i) :
    ∃ r : List (Gate m), r.length = c.length + d.length + 1 ∧
      (∀ i (hi : i < r.length), r[i].Valid i) ∧
      ∀ x, output r x = (output c x && output d x) := by
  obtain ⟨u, hu, hvalid, hrun⟩ := relocate d hw c.length Sum.inl
  refine ⟨(c ++ u) ++ [.and (c.length - 1) (c.length + d.length - 1)], by simp [hu, Nat.add_assoc],
    valid_last _ _ (valid_append c u hv hvalid) (by
      simp only [Gate.Valid, List.length_append, hu]; omega), ?_⟩
  intro x
  let a := c.foldl (fun b g => b.push (g.eval x b)) #[]
  let b := d.foldl (fun b g => b.push (g.eval x b)) #[]
  have ha : a.size = c.length := by simp [a, values_size]
  have hb : b.size = d.length := by simp [b, values_size]
  have he : (c ++ u).foldl (fun b g => b.push (g.eval x b)) #[] = a ++ b := by
    rw [List.foldl_append]
    exact hrun x a ha
  simp only [output]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, he, Array.back?_push]
  change (((a ++ b)[c.length - 1]?.getD false) &&
    ((a ++ b)[c.length + d.length - 1]?.getD false)) =
    (a.back?.getD false && b.back?.getD false)
  rw [Array.getElem?_append_left (by omega), Array.getElem?_append_right (by omega),
    Array.back?_eq_getElem?, Array.back?_eq_getElem?, ha, hb,
    show c.length + d.length - 1 - c.length = d.length - 1 by omega]

private theorem project {m : ℕ} (c : List (Gate m))
    (hv : ∀ i (hi : i < c.length), (c)[i].Valid i)
    (wire : Fin m ⊕ Fin m → (Fin m ⊕ Fin m) ⊕ Bool) :
    ∃ r : List (Gate m), r.length = c.length ∧
      (∀ i (hi : i < r.length), r[i].Valid i) ∧
      ∀ x, output r x = output c (fun i => Sum.elim x id (wire i)) := by
  obtain ⟨r, he, hvalid, hrun⟩ := relocate c hv 0 wire
  refine ⟨r, he, by simpa using hvalid, ?_⟩
  intro x
  simp only [output]
  rw [hrun x #[] rfl, Array.empty_append]

-- The highest place at which two different m-bit numbers disagree orders them.
private theorem bit_above {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (i : ℕ) (hi : m ≤ i) : a.testBit i = b.testBit i := by
  have h : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.testBit_eq_false_of_lt (ha.trans_le h), Nat.testBit_eq_false_of_lt (hb.trans_le h)]

private theorem bits_ext {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : ∀ i : Fin m, a.testBit i.val = b.testBit i.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact h ⟨i, hi⟩
  · exact bit_above ha hb i (by omega)

private theorem bit_lt {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (i : Fin m)
    (h0 : a.testBit i.val = false) (h1 : b.testBit i.val = true)
    (he : ∀ j : Fin m, i < j → a.testBit j.val = b.testBit j.val) : a < b := by
  apply Nat.lt_of_testBit _ h0 h1
  intro j hj
  by_cases h : j < m
  · exact he ⟨j, h⟩ hj
  · exact bit_above ha hb j (by omega)

private theorem pivot {a b m : ℕ} (hab : a < b) (hb : b < 2 ^ m) :
    ∃ i : Fin m, a.testBit i.val = false ∧ b.testBit i.val = true ∧
      ∀ j : Fin m, i < j → a.testBit j.val = b.testBit j.val := by
  let S := Finset.univ.filter (fun i : Fin m => a.testBit i.val ≠ b.testBit i.val)
  have hS : S.Nonempty := by
    by_contra h
    apply hab.ne
    apply bits_ext (hab.trans hb) hb
    exact fun i => Classical.byContradiction (fun hi =>
      h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S id hS
  have hne := (Finset.mem_filter.mp hi).2
  have he : ∀ j : Fin m, i < j → a.testBit j.val = b.testBit j.val := by
    intro j hj
    by_contra h
    exact hj.not_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  refine ⟨i, ?_, ?_, he⟩
  · cases h : a.testBit i.val with
    | false => rfl
    | true =>
      have h0 : b.testBit i.val = false := by simpa [h] using Ne.symm hne
      exact (hab.not_ge (bit_lt hb (hab.trans hb) i h0 h (fun j hj => (he j hj).symm)).le).elim
  · cases h : b.testBit i.val with
    | true => rfl
    | false =>
      have h1 : a.testBit i.val = true := by simpa [h] using hne
      exact (hab.not_ge (bit_lt hb (hab.trans hb) i h h1 (fun j hj => (he j hj).symm)).le).elim

-- The two endpoints and at most two full binary blocks per bit suffice.
-- A higher differing bit ensures that a chosen block stays below the far endpoint.
private theorem decompose {m : ℕ} (S : Finset (Fin m → Bool))
    (hit : ∀ p : ℕ, p < 2 ^ m → p.Prime → ∀ i : Fin m,
      ∃ v ∈ S, ∃ q : ℕ, q < 2 ^ m ∧ q.Prime ∧
        ∀ j : Fin m, q.testBit j.val = if j < i then v j else p.testBit j.val)
    (P : (Fin m → Bool) → Prop)
    (hp : ∀ z, P z ↔ ∃ q : ℕ, q < 2 ^ m ∧ q.Prime ∧
      ∀ j : Fin m, q.testBit j.val = z j)
    (a b : ℕ) (hab : a < b) (hb : b < 2 ^ m) :
    (P (fun j => a.testBit j.val) ∨ P (fun j => b.testBit j.val) ∨
      ∃ i : Fin m, (∃ j : Fin m, i < j ∧ a.testBit j.val ≠ b.testBit j.val) ∧
        ∃ v ∈ S,
          (a.testBit i.val = false ∧
            P (fun j => if j < i then v j else if j = i then true else a.testBit j.val)) ∨
          (b.testBit i.val = true ∧
            P (fun j => if j < i then v j else if j = i then false else b.testBit j.val))) ↔
      ∃ q : ℕ, a ≤ q ∧ q ≤ b ∧ q.Prime := by
  have ha := hab.trans hb
  have endpt : ∀ n : ℕ, n < 2 ^ m → (P (fun j => n.testBit j.val) ↔ n.Prime) := by
    intro n hn
    rw [hp]
    constructor
    · rintro ⟨p, hl, h, he⟩
      exact bits_ext hl hn he ▸ h
    · exact fun h => ⟨n, hn, h, fun _ => rfl⟩
  rw [endpt a ha, endpt b hb]
  constructor
  · rintro (h | h | ⟨i, ⟨j, hij, hne⟩, v, _, h⟩)
    · exact ⟨a, le_rfl, hab.le, h⟩
    · exact ⟨b, hab.le, le_rfl, h⟩
    obtain ⟨k, hak, hbk, he⟩ := pivot hab hb
    have hik : i < k := hij.trans_le (le_of_not_gt (fun h' => hne (he j h')))
    rcases h with ⟨hai, hx⟩ | ⟨hbi, hx⟩
    · obtain ⟨q, hq, hprime, hz⟩ := (hp _).mp hx
      have hhi : ∀ r : Fin m, i < r → q.testBit r.val = a.testBit r.val := by
        intro r hr
        rw [hz, if_neg hr.not_gt, if_neg hr.ne']
      have hqi : q.testBit i.val = true := by simp [hz]
      exact ⟨q, (bit_lt ha hq i hai hqi (fun r hr => (hhi r hr).symm)).le,
        (bit_lt hq hb k ((hhi k hik).trans hak) hbk
          (fun r hr => (hhi r (hik.trans hr)).trans (he r hr))).le, hprime⟩
    · obtain ⟨q, hq, hprime, hz⟩ := (hp _).mp hx
      have hhi : ∀ r : Fin m, i < r → q.testBit r.val = b.testBit r.val := by
        intro r hr
        rw [hz, if_neg hr.not_gt, if_neg hr.ne']
      have hqi : q.testBit i.val = false := by simp [hz]
      exact ⟨q, (bit_lt ha hq k hak ((hhi k hik).trans hbk)
          (fun r hr => (he r hr).trans (hhi r (hik.trans hr)).symm)).le,
        (bit_lt hq hb i hqi hbi hhi).le, hprime⟩
  · rintro ⟨p, hap, hpb, hprime⟩
    rcases hap.eq_or_lt with h | h1
    · exact Or.inl (h.symm ▸ hprime)
    rcases hpb.eq_or_lt with h | h2
    · exact Or.inr (Or.inl (h ▸ hprime))
    have hpm := h2.trans hb
    obtain ⟨i, hai, hpi, hi⟩ := pivot h1 hpm
    obtain ⟨j, hpj, hbj, hj⟩ := pivot h2 hb
    right
    right
    rcases lt_trichotomy i j with hij | he | hji
    · obtain ⟨v, hv, q, hq, hpr, hbits⟩ := hit p hpm hprime i
      refine ⟨i, ⟨j, hij, by rw [hi j hij, hpj, hbj]; decide⟩, v, hv,
        Or.inl ⟨hai, (hp _).mpr ⟨q, hq, hpr, ?_⟩⟩⟩
      intro r
      rw [hbits]
      rcases lt_trichotomy r i with h | h | h
      · rw [if_pos h, if_pos h]
      · subst r; simp [hpi]
      · rw [if_neg h.not_gt, if_neg h.not_gt, if_neg h.ne', hi r h]
    · subst j
      rw [hpi] at hpj
      contradiction
    · obtain ⟨v, hv, q, hq, hpr, hbits⟩ := hit p hpm hprime j
      refine ⟨j, ⟨i, hji, by rw [← hj i hji, hai, hpi]; decide⟩, v, hv,
        Or.inr ⟨hbj, (hp _).mpr ⟨q, hq, hpr, ?_⟩⟩⟩
      intro r
      rw [hbits]
      rcases lt_trichotomy r j with h | h | h
      · rw [if_pos h, if_pos h]
      · subst r; simp [hpj]
      · rw [if_neg h.not_gt, if_neg h.not_gt, if_neg h.ne', hj r h]

-- Each AND costs one extra gate. An OR via De Morgan costs four.
-- Quantifying over a finite set below means wiring one such OR per element.
set_option maxHeartbeats 2200000 in
private theorem build (m N : ℕ) (S : Finset (Fin m → Bool))
    (hit : ∀ p : ℕ, p < 2 ^ m → p.Prime → ∀ i : Fin m,
      ∃ v ∈ S, ∃ q : ℕ, q < 2 ^ m ∧ q.Prime ∧
        ∀ j : Fin m, q.testBit j.val = if j < i then v j else p.testBit j.val)
    (test : List (Gate m)) (ht : 0 < test.length) (hn : test.length ≤ N)
    (hv : ∀ i (hi : i < test.length), test[i].Valid i)
    (htest : ∀ z : Fin m → Bool, output test (Sum.elim z z) = true ↔
      ∃ p : ℕ, p < 2 ^ m ∧ p.Prime ∧ ∀ i : Fin m, p.testBit i.val = z i) :
    ∃ circuit : List (Gate m),
      circuit.length ≤ 2 * N + 9 + m * (18 * m + 7 + S.card * (2 * N + 13)) ∧
      (∀ i : Fin circuit.length, (circuit.get i).Valid i.val) ∧
      ∀ a b : ℕ, a < b → b < 2 ^ m →
        (output circuit (endpoints a b) = true ↔ ∃ p : ℕ, a ≤ p ∧ p ≤ b ∧ p.Prime) := by
  classical
  let R (F : (Fin m ⊕ Fin m → Bool) → Prop) (t : ℕ) : Prop :=
    ∃ c : List (Gate m), 0 < c.length ∧ c.length ≤ t ∧
      (∀ i (hi : i < c.length), (c)[i].Valid i) ∧ ∀ x, output c x = true ↔ F x
  have changeR {F G : (Fin m ⊕ Fin m → Bool) → Prop} {s t : ℕ}
      (h : R F s) (le : s ≤ t) (he : ∀ x, F x ↔ G x) : R G t := by
    obtain ⟨c, h1, h2, h3, h4⟩ := h
    exact ⟨c, h1, h2.trans le, h3, fun x => (h4 x).trans (he x)⟩
  have constR (A : Prop) : R (fun _ => A) 1 := by
    refine ⟨[.const (decide A)], by simp, by simp, ?_, ?_⟩
    · intro i hi
      have h : i = 0 := by simpa using hi
      subst i
      trivial
    · intro x
      change decide A = true ↔ A
      exact decide_eq_true_iff
  have bitR (i : Fin m ⊕ Fin m) : R (fun x => x i = true) 1 := by
    refine ⟨[.input i], by simp, by simp, ?_, fun _ => Iff.rfl⟩
    intro j hj
    have h : j = 0 := by simpa using hj
    subst j
    trivial
  have notR {F : (Fin m ⊕ Fin m → Bool) → Prop} {s : ℕ}
      (h : R F s) : R (fun x => ¬ F x) (s + 1) := by
    obtain ⟨c, h1, h2, h3, h4⟩ := h
    obtain ⟨r, hr, hvalid, he⟩ := negate c h1 h3
    refine ⟨r, by omega, by omega, hvalid, fun x => ?_⟩
    change output r x = true ↔ ¬ F x
    rw [he, ← h4 x]
    simp
  have andR {F G : (Fin m ⊕ Fin m → Bool) → Prop} {s t : ℕ}
      (hf : R F s) (hg : R G t) : R (fun x => F x ∧ G x) (s + t + 1) := by
    obtain ⟨c, hc, hc', hv', he⟩ := hf
    obtain ⟨d, hd, hd', hw, he'⟩ := hg
    obtain ⟨r, hr, hvalid, hr'⟩ := conjoin c d hc hd hv' hw
    refine ⟨r, by omega, by omega, hvalid, fun x => ?_⟩
    rw [hr', Bool.and_eq_true, he, he']
  have orR {F G : (Fin m ⊕ Fin m → Bool) → Prop} {s t : ℕ}
      (hf : R F s) (hg : R G t) : R (fun x => F x ∨ G x) (s + t + 4) := by
    apply changeR (notR (andR (notR hf) (notR hg))) (by omega)
    intro x
    tauto
  have anyR {α : Type} (A : Finset α) (F : α → (Fin m ⊕ Fin m → Bool) → Prop)
      (t : ℕ) (h : ∀ i, R (F i) t) :
      R (fun x => ∃ i ∈ A, F i x) (A.card * (t + 4) + 1) := by
    induction A using Finset.induction_on with
    | empty => exact changeR (constR False) (by simp) (by simp)
    | @insert i A hi ih =>
      refine changeR (orR (h i) ih) ?_ ?_
      · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]; omega
      · intro x
        simp
  have finR (F : Fin m → (Fin m ⊕ Fin m → Bool) → Prop)
      (t : ℕ) (h : ∀ i, R (F i) t) :
      R (fun x => ∃ i, F i x) (m * (t + 4) + 1) := by
    simpa using anyR Finset.univ F t h
  have zeroR (i : Fin m ⊕ Fin m) : R (fun x => x i = false) 2 :=
    changeR (notR (bitR i)) le_rfl (fun _ => by simp)
  have neR (j : Fin m) : R (fun x => x (.inl j) ≠ x (.inr j)) 12 := by
    apply changeR (orR (andR (zeroR (.inl j)) (bitR (.inr j)))
      (andR (bitR (.inl j)) (zeroR (.inr j)))) le_rfl
    intro x
    cases x (.inl j) <;> cases x (.inr j) <;> simp
  have guardR (i : Fin m) : R (fun x =>
      ∃ j : Fin m, i < j ∧ x (.inl j) ≠ x (.inr j)) (m * 18 + 1) := by
    exact finR _ 14 (fun j => andR (constR (i < j)) (neR j))
  let P := fun z : Fin m → Bool => ∃ p : ℕ, p < 2 ^ m ∧ p.Prime ∧
    ∀ i : Fin m, p.testBit i.val = z i
  have via (Z : (Fin m ⊕ Fin m → Bool) → Fin m → Bool)
      (f : Fin m → (Fin m ⊕ Fin m) ⊕ Bool)
      (he : ∀ x j, Sum.elim x id (f j) = Z x j) : R (fun x => P (Z x)) N := by
    obtain ⟨r, hr, hvalid, hrun⟩ := project test hv (Sum.elim f f)
    refine ⟨r, by omega, by omega, hvalid, fun x => ?_⟩
    have hw : (fun i => Sum.elim x id (Sum.elim f f i)) = Sum.elim (Z x) (Z x) := by
      funext i
      cases i with
      | inl j => exact he x j
      | inr j => exact he x j
    rw [hrun, hw]
    exact htest (Z x)
  have pointR (side : Fin m → Fin m ⊕ Fin m) :
      R (fun x => P (fun j => x (side j))) N :=
    via _ (fun j => Sum.inl (side j)) (fun _ _ => rfl)
  have blockR (i : Fin m) (v : Fin m → Bool) (b : Bool) (side : Fin m → Fin m ⊕ Fin m) :
      R (fun x => P (fun j => if j < i then v j else if j = i then b else x (side j))) N := by
    refine via _ (fun j => if j < i then Sum.inr (v j) else
      if j = i then Sum.inr b else Sum.inl (side j)) ?_
    intro x j
    split_ifs <;> rfl
  have oneR (i : Fin m) (v : Fin m → Bool) : R (fun x =>
        (x (.inl i) = false ∧ P (fun j => if j < i then v j else
          if j = i then true else x (.inl j))) ∨
        (x (.inr i) = true ∧ P (fun j => if j < i then v j else
          if j = i then false else x (.inr j)))) (2 * N + 9) := by
    exact changeR (orR (andR (zeroR (.inl i)) (blockR i v true Sum.inl))
      (andR (bitR (.inr i)) (blockR i v false Sum.inr))) (by omega) (fun _ => Iff.rfl)
  have candidates (i : Fin m) := andR (guardR i) (anyR S _ (2 * N + 9) (oneR i))
  have allR := finR _ (m * 18 + 1 + (S.card * (2 * N + 9 + 4) + 1) + 1) candidates
  obtain ⟨c, _, hsize, hvalid, hrun⟩ :=
    orR (pointR Sum.inl) (orR (pointR Sum.inr) allR)
  refine ⟨c, hsize.trans ?_, ?_, ?_⟩
  · exact le_of_eq (by ring)
  · intro i
    exact hvalid i.val i.isLt
  · intro a b hab hb
    exact (hrun (endpoints a b)).trans (decompose S hit P (fun _ => Iff.rfl) a b hab hb)

-- A common polynomial list of suffixes hitting all aligned blocks containing primes.
-- Empty blocks impose no requirement, even at large scales.
def H1 : Prop := ∃ D l : ℕ, ∀ m : ℕ, ∃ S : Finset (Fin m → Bool),
  S.card ≤ D * (m + 1) ^ l ∧ ∀ p : ℕ, p < 2 ^ m → p.Prime → ∀ i : Fin m,
    ∃ v ∈ S, ∃ q : ℕ, q < 2 ^ m ∧ q.Prime ∧
      ∀ j : Fin m, q.testBit j.val = if j < i then v j else p.testBit j.val

-- Ordinary primality, with one binary word copied onto both input ports.
def H2 : Prop := ∃ C k : ℕ, ∀ m : ℕ, ∃ test : List (Gate m),
  0 < test.length ∧ test.length ≤ C * (m + 1) ^ k ∧
  (∀ i (hi : i < test.length), test[i].Valid i) ∧
  ∀ z : Fin m → Bool, output test (Sum.elim z z) = true ↔
    ∃ p : ℕ, p < 2 ^ m ∧ p.Prime ∧ ∀ i : Fin m, p.testBit i.val = z i

theorem main : H1 → H2 → type_of% @OMA.S_mo_381384.main := by
  rintro ⟨D, l, hS⟩ ⟨C, k, htest⟩
  refine ⟨100 * (C + D + 1) ^ 3, (k + l + 1) * 3, fun m => ?_⟩
  obtain ⟨S, hs, hit⟩ := hS m
  obtain ⟨test, ht, hn, hv, htest'⟩ := htest m
  let N := C * (m + 1) ^ k
  obtain ⟨c, hc, hvalid, hrun⟩ := build m N S hit test ht hn hv htest'
  refine ⟨c, hc.trans ?_, hvalid, fun a b _ hab hb => hrun a b hab hb⟩
  let L := (C + D + 1) * (m + 1) ^ (k + l + 1)
  have hlem : m + 1 ≤ L := by
    have h : (m + 1) ^ 1 ≤ (m + 1) ^ (k + l + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h
    exact h.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hlen : N ≤ L :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hles : S.card ≤ L :=
    hs.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hl : 1 ≤ L := by omega
  have hm : m ≤ L := by omega
  calc
    _ ≤ 2 * L + 9 + L * (18 * L + 7 + L * (2 * L + 13)) := by gcongr
    _ ≤ 100 * L ^ 3 := by
      have h2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hl (by decide : 1 ≤ 2)
      have h3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hl (by decide)
      nlinarith
    _ = _ := by rw [pow_mul]; simp only [L, mul_pow, Nat.mul_assoc]

end OMA.R_mo_381384_R2
