import OMAStatements.S_oeis_a094822

/-!
Proof. For f : ℕ → ℤ let S f n = ∑_{i+j=n} C(n,i) 3^j f(i), so a n = S q n. Pascal's rule gives
S f (n+1) = 3 S f n + S (f(·+1)) n (`h1`), absorption gives S (i f(i)) (m+1) = (m+1) S (f(·+1)) m
(`h3`), and q(i+1) = (3 i + 1) q(i). Together: a(m+2) = (3 m + 7) a(m+1) - 9 (m+1) a(m) (`r`).
Periodicity mod k: the triples (n, a n, a (n+1)) mod k take finitely many values, and by `r`
each triple determines the next one.
-/

open OMA.S_oeis_a094822 Finset

private lemma step (m : ℕ) :
    a (m+1+1) = (3*m+7)*a (m+1)-9*(m+1)*a m := by
  let b (n : ℕ) := ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℤ)*(3^ij.2*q (ij.1+1))
  have e (n : ℕ) : a (n+1) = 3*a n + b n := by
    unfold a weight b
    rw [sum_antidiagonal_choose_succ_mul (fun i j => (3:ℤ)^j*q i),mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun ij h => by
        rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp h).symm]
  have f : b (m+1)-a (m+1) = 3*(m+1)*b m := by
    unfold b a weight
    rw [← sum_sub_distrib,Nat.sum_antidiagonal_succ,mul_sum]
    simp only [q,prod_range_succ,Nat.cast_zero,mul_zero,zero_add,mul_one,sub_self]
    refine sum_congr rfl fun ij _ => ?_
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m ij.1)
    push_cast at h ⊢
    grind
  linear_combination e (m+1) + f - 3*(m+1)*e m

theorem OMA.solution : type_of% @OMA.S_oeis_a094822.main := by
  constructor
  · rintro (_|_|m) h <;> try omega
    simp only [Nat.add_sub_cancel,step]
    push_cast
    ring
  intro k hk
  have : NeZero k := ⟨hk.ne'⟩
  let t (i : ℕ) : ZMod k × ZMod k × ZMod k := (i,a i,a (i+1))
  obtain ⟨x,y,h,e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := t)
    (fun _ => Set.mem_univ _)
  refine ⟨x,y-x,by omega,fun n hn => ?_⟩
  suffices t (n+(y-x)) = t n from (ZMod.intCast_eq_intCast_iff ..).mp
    (congrArg (fun v => v.2.1) this)
  induction n, hn using Nat.le_induction with
  | base => rwa [Nat.add_sub_of_le h.le,eq_comm]
  | succ n hn ih =>
    rw [Nat.succ_add]
    simp only [t,Prod.mk.injEq] at ih
    simp only [t,Nat.succ_eq_add_one,step]
    push_cast at ih ⊢
    rw [ih.1,ih.2.1,ih.2.2]
