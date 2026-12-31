import OMAStatements.S_oeis_a398129_c2

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A398129
/-!
Adjacent-prime coalescence criterion.

Test a prime p by going up at most p times. We keep it if this encounters
a child of 3 that is 5 mod 6. This excludes every orphan and does not
assume a Goldbach pair exists around every prime. Neither hypothesis
quantifies over infinite paths, nor assumes a bound on the number of
children of any vertex.

H1 asks for unboundedly many retained primes.
H2 compares only *consecutive* retained primes. Above any fixed cutoff
their decreasing parent chains must eventually meet strictly above it.

For a fixed vertex x, a cut edge from c down to x found on one such
chain propagates to the next chain as long as they meet above x.
Therefore every vertex eventually visited has an eventually visited
child. Iterating this selection constructs a branch. Every branch
necessarily follows the selected edges, by testing sufficiently large
vertices of that very branch.
-/

namespace OMA.R_oeis_a398129_c2_R1
open OMA.S_oeis_a398129_c2

def H1 : Prop :=
  ∀ M : ℕ, ∃ p > M, p.Prime ∧ ∃ j ≤ p,
    parent^[j] p % 6 = 5 ∧ parent (parent^[j] p) = 3

def H2 : Prop :=
  let keep := fun p : ℕ => p.Prime ∧ ∃ j ≤ p,
    parent^[j] p % 6 = 5 ∧ parent (parent^[j] p) = 3
  ∀ x : ℕ, ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → p < q → keep p → keep q →
    (∀ z : ℕ, p < z → z < q → ¬keep z) →
    ∃ i ≤ p, ∃ j ≤ q, x < parent^[i] p ∧ parent^[i] p = parent^[j] q

section

private lemma down (p : ℕ) : parent p ≤ p := Nat.sub_le _ _

private lemma along (p : ℕ) {i j : ℕ} (h : i ≤ j) :
    parent^[j] p ≤ parent^[i] p := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact (down _).trans ih

private lemma prime_up {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (parent^[i] p).Prime := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let q := parent^[i] p
    let D : Set ℕ := {d | 0 < d ∧ d < q ∧ (q-d).Prime ∧ (q+d).Prime}
    change (q - sInf D).Prime
    by_cases h : D.Nonempty
    · exact (Nat.sInf_mem h).2.2.1
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty, Nat.sub_zero]
    exact ih

private lemma cut_unique {p x c d : ℕ} (cx : x < c) (dx : x < d)
    (pc : parent c = x) (pd : parent d = x)
    (hc : ∃ t, parent^[t] p = c) (hd : ∃ t, parent^[t] p = d) : c = d := by
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hj⟩ := hd
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have a := along p (show i+1 ≤ j from hij)
    rw [hj,Function.iterate_succ_apply',hi,pc] at a
    exact (dx.not_ge a).elim
  · rw [← hi,← hj,hij]
  · have a := along p (show j+1 ≤ i from hij)
    rw [hi,Function.iterate_succ_apply',hj,pd] at a
    exact (cx.not_ge a).elim

private lemma carry {p q x c : ℕ} (pc : parent c = x)
    (hc : ∃ t, parent^[t] p = c)
    (meet : ∃ i ≤ p, ∃ j ≤ q, x < parent^[i] p ∧ parent^[i] p = parent^[j] q) :
    ∃ t, parent^[t] q = c := by
  obtain ⟨t,ht⟩ := hc
  obtain ⟨i,_,j,_,big,eq⟩ := meet
  have le : i ≤ t := by
    by_contra! h
    have a := along p (show t+1 ≤ i from h)
    rw [Function.iterate_succ_apply',ht,pc] at a
    exact big.not_ge a
  refine ⟨t-i+j,?_⟩
  rw [Function.iterate_add_apply,← eq,← Function.iterate_add_apply,Nat.sub_add_cancel le,ht]

private lemma propagate (keep : ℕ → Prop) (x c N p : ℕ)
    (pc : parent c = x) (hp : keep p) (np : N ≤ p) (hc : ∃ t, parent^[t] p = c)
    (co : ∀ a b : ℕ, N ≤ a → a < b → keep a → keep b →
      (∀ z : ℕ, a < z → z < b → ¬keep z) →
      ∃ i ≤ a, ∃ j ≤ b, x < parent^[i] a ∧ parent^[i] a = parent^[j] b) :
    ∀ q ≥ p, keep q → ∃ t, parent^[t] q = c := by
  classical
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro pq hq
    rcases pq.eq_or_lt with e|lt
    · exact e ▸ hc
    let a := Nat.findGreatest keep (q-1)
    have pa : p ≤ a := Nat.le_findGreatest (by omega : p ≤ q-1) hp
    have ka : keep a := Nat.findGreatest_spec (by omega : p ≤ q-1) hp
    have aq : a < q := by
      have u : a ≤ q-1 := Nat.findGreatest_le _
      omega
    apply carry pc (ih a aq pa ka)
    apply co a q (np.trans pa) aq ka hq
    intro z az zq kz
    exact az.not_ge (Nat.le_findGreatest (by omega : z ≤ q-1) kz)

private lemma get_child (p x : ℕ) (xp : x < p) (hit : ∃ t, parent^[t] p = x) :
    ∃ c, x < c ∧ parent c = x ∧ ∃ t, parent^[t] p = c := by
  classical
  have he := Nat.find_spec hit
  cases h : Nat.find hit with
  | zero =>
    rw [h, Function.iterate_zero_apply] at he
    omega
  | succ t =>
    rw [h,Function.iterate_succ_apply'] at he
    have ne : parent^[t] p ≠ x := Nat.find_min hit (by omega : t < Nat.find hit)
    exact ⟨parent^[t] p,lt_of_le_of_ne (he ▸ down (parent^[t] p)) (Ne.symm ne),he,t,rfl⟩

private lemma tail_step (b : ℕ → ℕ) (hb : IsBranch b) (n i : ℕ) :
    parent^[i] (b (n+i)) = b n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,← Nat.add_assoc,(hb.2.2 (n+i)).2.2,ih]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398129_c2.main := by
  intro huge meets
  let keep := fun p : ℕ => p.Prime ∧ ∃ j ≤ p,
    parent^[j] p % 6 = 5 ∧ parent (parent^[j] p) = 3
  let frequent := fun x : ℕ =>
    ∃ bound : ℕ, ∀ p ≥ bound, keep p → ∃ t : ℕ, parent^[t] p = x
  have root : frequent 3 := by
    refine ⟨0,?_⟩
    rintro p _ ⟨_,j,_,_,hp⟩
    exact ⟨j+1,by rw [Function.iterate_succ_apply',hp]⟩
  have nextOne (x : ℕ) (h : frequent x) :
      ∃ c, frequent c ∧ x < c ∧ parent c = x ∧ c.Prime ∧ (x = 3 → c%6 = 5) := by
    obtain ⟨B,hB⟩ := h
    obtain ⟨N,co⟩ := meets x
    obtain ⟨p,hp,kp⟩ := huge (x+B+N)
    obtain ⟨c,xc,pc,hc⟩ := get_child p x (by omega) (hB p (by omega) kp)
    refine ⟨c,⟨p,propagate keep x c N p pc kp (by omega) hc co⟩,xc,pc,?_,?_⟩
    · obtain ⟨i,hi⟩ := hc
      rw [← hi]
      exact prime_up kp.1 i
    · intro ex
      obtain ⟨j,_,res,hj⟩ := kp.2
      have e := cut_unique xc (show x < parent^[j] p by omega)
        pc (hj.trans ex.symm) hc ⟨j,rfl⟩
      exact e.symm ▸ res
  let child : {x // frequent x} → {x // frequent x} := fun x =>
    ⟨(nextOne x.val x.property).choose,(nextOne x.val x.property).choose_spec.1⟩
  let v : ℕ → {x // frequent x} := fun n => child^[n] ⟨3,root⟩
  let b := fun i => (v i).val
  have jump (i : ℕ) :
      b i < b (i+1) ∧ parent (b (i+1)) = b i ∧ (b (i+1)).Prime ∧
        (b i = 3 → b (i+1)%6 = 5) := by
    have e : v (i+1) = child (v i) := Function.iterate_succ_apply' _ _ _
    unfold b
    rw [e]
    exact (nextOne (v i).val (v i).property).choose_spec.2
  have hb : IsBranch b :=
    ⟨rfl,(jump 0).2.2.2 rfl,fun i => ⟨(jump i).2.2.1,(jump i).1,(jump i).2.1⟩⟩
  refine ⟨b,hb,?_⟩
  intro a ha
  have grow (n : ℕ) : n+3 ≤ a n := by
    induction n with
    | zero => exact ha.1.ge
    | succ n ih =>
      have := (ha.2.2 n).2.1
      omega
  have ka (n : ℕ) : keep (a (1+n)) := by
    refine ⟨by rw [Nat.add_comm];exact (ha.2.2 n).1,n,by have := grow (1+n);omega,?_⟩
    rw [tail_step a ha]
    exact ⟨ha.2.1, (ha.2.2 0).2.2.trans ha.1⟩
  funext n
  induction n with
  | zero => exact ha.1
  | succ n ih =>
    obtain ⟨B,hB⟩ := (show frequent (b (n+1)) from (v (n+1)).property)
    have k : keep (a (n+1+B)) := by
      rw [show n+1+B = 1+(n+B) by omega]
      exact ka (n+B)
    have h := hB _ (by have := grow (n+1+B);omega) k
    exact cut_unique (p:=a (n+1+B)) (x:=b n)
      (by rw [← ih]; exact (ha.2.2 n).2.1) (jump n).1
      ((ha.2.2 n).2.2.trans ih) (jump n).2.1 ⟨B,tail_step a ha (n+1) B⟩ h

end
end OMA.R_oeis_a398129_c2_R1
