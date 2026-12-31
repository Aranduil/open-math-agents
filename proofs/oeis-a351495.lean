import OMAStatements.S_oeis_a351495
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- A prime selected infinitely often supplies every positive multiple.
-- First force 2, then use (q-1)! (qt+1) to force each odd prime q.
namespace Greedy351495Proof

open OMA.S_oeis_a351495

/-- The greedy rule with the primes `p n` made explicit. -/
def Spec (a p : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ (∀ n, IsLeast {q : ℕ | q.Prime ∧ ¬ q ∣ a n} (p n)) ∧
    (∀ n, IsLeast {m : ℕ | 0 < m ∧ p n ∣ m ∧ ∀ i ≤ n, a i ≠ m} (a (n + 1)))

theorem pos {a p : ℕ → ℕ} (h : Spec a p) (n : ℕ) : 0 < a n := by
  cases n with
  | zero =>
    rw [h.1]
    decide
  | succ n => exact (h.2.2 n).1.1

theorem ne_of_lt {a p : ℕ → ℕ} (h : Spec a p) {i j : ℕ} (hij : i < j) : a i ≠ a j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact (h.2.2 n).1.2.2 i (by omega)

theorem inj {a p : ℕ → ℕ} (h : Spec a p) : Function.Injective a := by
  intro i j e
  exact le_antisymm (le_of_not_gt fun k => ne_of_lt h k e.symm) (le_of_not_gt fun k => ne_of_lt h k e)

theorem p_prime {a p : ℕ → ℕ} (h : Spec a p) (n : ℕ) : (p n).Prime := (h.2.1 n).1.1

theorem p_not_dvd {a p : ℕ → ℕ} (h : Spec a p) (n : ℕ) : ¬ p n ∣ a n := (h.2.1 n).1.2

theorem p_dvd_succ {a p : ℕ → ℕ} (h : Spec a p) (n : ℕ) : p n ∣ a (n + 1) := (h.2.2 n).1.2.1

theorem succ_le {a p : ℕ → ℕ} (h : Spec a p) (n m : ℕ) (hm : 0 < m) (hd : p n ∣ m)
    (hu : ∀ i ≤ n, a i ≠ m) : a (n + 1) ≤ m :=
  (h.2.2 n).2 ⟨hm, hd, hu⟩

theorem p_eq {a p : ℕ → ℕ} (h : Spec a p) (n q : ℕ) (hq : q.Prime) (hnd : ¬ q ∣ a n)
    (hall : ∀ r : ℕ, r.Prime → r < q → r ∣ a n) : p n = q := by
  have h1 : p n ≤ q := (h.2.1 n).2 ⟨hq, hnd⟩
  rcases Nat.lt_or_eq_of_le h1 with h2 | h2
  · exact absurd (hall (p n) (p_prime h n) h2) (p_not_dvd h n)
  · exact h2

theorem finite_le {a p : ℕ → ℕ} (h : Spec a p) (B : ℕ) : {n : ℕ | a (n + 1) ≤ B}.Finite := by
  exact (Set.finite_Iic B).preimage ((inj h).comp Nat.succ_injective).injOn

theorem appears {a p : ℕ → ℕ} (h : Spec a p) (q : ℕ) (hinf : {n : ℕ | p n = q}.Infinite)
    (m : ℕ) (hm : 0 < m) (hd : q ∣ m) : ∃ j, a j = m := by
  by_contra hne
  apply hinf
  refine (finite_le h m).subset fun n hn => ?_
  exact succ_le h n m hm ((show p n = q from hn).symm ▸ hd) (fun i _ e => hne ⟨i,e⟩)

theorem two_infinite {a p : ℕ → ℕ} (h : Spec a p) : {n : ℕ | p n = 2}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  let B := (Finset.range (N+1)).sup a
  have miss (y : ℕ) (hy : B < y) (odd : ¬2 ∣ y) (i : ℕ) : a i ≠ y := by
    rintro rfl
    have e := p_eq h i 2 Nat.prime_two odd (fun r hr lt => (hr.two_le.not_gt lt).elim)
    exact hy.not_ge (Finset.le_sup (f:=a) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN e))))
  apply Set.Ioi_infinite N
  refine (finite_le h (B*(2*B+1))).subset fun n hn => ?_
  have hq := p_prime h n
  have odd : ¬2 ∣ p n := fun d => (show N<n from hn).not_ge (hN
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp d).symm)
  have small : p n ≤ B := by
    by_contra! big
    have m := miss (p n) big odd
    exact m (n+1) (le_antisymm (succ_le h n _ hq.pos dvd_rfl fun i _ => m i)
      (Nat.le_of_dvd (pos h _) (p_dvd_succ h n)))
  have hi : B < p n * (2*B+1) :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hq.pos)
  have odd' : ¬2 ∣ p n * (2*B+1) := fun d =>
    (Nat.prime_two.dvd_mul.mp d).elim odd (fun t => by omega)
  exact (succ_le h n _ (Nat.mul_pos hq.pos (by omega)) (dvd_mul_right _ _)
    (fun i _ => miss _ hi odd' i)).trans (Nat.mul_le_mul_right _ small)

theorem prime_infinite {a p : ℕ → ℕ} (h : Spec a p) (q : ℕ) (hq : q.Prime) :
    {n : ℕ | p n = q}.Infinite := by
  by_cases hq2 : q = 2
  · rw [hq2]
    exact two_infinite h
  · have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have hT : ∀ t : ℕ, ∃ j, a j = (q - 1).factorial * (q * t + 1) := by
      intro t
      apply appears h 2 (two_infinite h)
      · exact Nat.mul_pos (Nat.factorial_pos _) (by omega)
      · exact Dvd.dvd.mul_right (Nat.dvd_factorial (by decide) (by omega)) _
    choose j hj using hT
    apply Set.infinite_of_injective_forall_mem (f := j)
    · intro s t e
      have hst := (hj s).symm.trans ((congrArg a e).trans (hj t))
      exact Nat.eq_of_mul_eq_mul_left hq.pos
        (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hst))
    · intro t
      show p (j t) = q
      apply p_eq h (j t) q hq
      · rw [hj t]
        intro hd
        rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
        · have h2 := (Nat.Prime.dvd_factorial hq).1 h1
          omega
        · have h2 : q ∣ 1 := (Nat.dvd_add_right (Dvd.intro t rfl)).1 h1
          have h3 := Nat.le_of_dvd (by decide) h2
          omega
      · intro r hr hlt
        rw [hj t]
        exact Dvd.dvd.mul_right (Nat.dvd_factorial hr.pos (by omega)) _

theorem surj {a p : ℕ → ℕ} (h : Spec a p) (m : ℕ) (hm : 0 < m) : ∃ j, a j = m := by
  by_cases h1 : m = 1
  · exact ⟨0, by rw [h.1, h1]⟩
  · have hq := Nat.minFac_prime h1
    exact appears h m.minFac (prime_infinite h m.minFac hq) m hm (Nat.minFac_dvd m)

/-- The sequence, defined by recursion on its history. -/
noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | n + 1 => sInf {m : ℕ | 0 < m ∧ sInf {q : ℕ | q.Prime ∧ ¬ q ∣ seq n} ∣ m ∧
      ∀ i, i ≤ n → seq i ≠ m}
termination_by n => n
decreasing_by all_goals omega

theorem primes_nonempty (x : ℕ) (hx : 0 < x) : {q : ℕ | q.Prime ∧ ¬ q ∣ x}.Nonempty := by
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (x + 1)
  exact ⟨q, hq2, Nat.not_dvd_of_pos_of_lt hx (by omega)⟩

theorem mult_nonempty (f : ℕ → ℕ) (n q : ℕ) (hq : 0 < q) :
    {m : ℕ | 0 < m ∧ q ∣ m ∧ ∀ i, i ≤ n → f i ≠ m}.Nonempty := by
  let B := (Finset.range (n+1)).sup f
  refine ⟨q*(B+1),Nat.mul_pos hq (Nat.succ_pos _),dvd_mul_right _ _,fun i hi => ?_⟩
  have h : f i ≤ B := Finset.le_sup (f:=f) (Finset.mem_range.mpr (by omega))
  exact _root_.ne_of_lt ((Nat.lt_succ_of_le h).trans_le (Nat.le_mul_of_pos_left _ hq))

theorem seq_pos (n : ℕ) : 0 < seq n := by
  induction n with
  | zero =>
    rw [seq.eq_1]
    decide
  | succ n ih =>
    rw [seq.eq_2 n]
    have hp := Nat.sInf_mem (primes_nonempty (seq n) ih)
    exact (Nat.sInf_mem (mult_nonempty seq n _ hp.1.pos)).1

theorem seq_greedy : Greedy seq := by
  refine ⟨by rw [seq.eq_1], fun n => ?_⟩
  have hne := primes_nonempty (seq n) (seq_pos n)
  have hp := Nat.sInf_mem hne
  refine ⟨sInf {q : ℕ | q.Prime ∧ ¬ q ∣ seq n}, ⟨hp, fun q hq => Nat.sInf_le hq⟩, ?_⟩
  rw [seq.eq_2 n]
  exact ⟨Nat.sInf_mem (mult_nonempty seq n _ hp.1.pos), fun m hm => Nat.sInf_le hm⟩

end Greedy351495Proof
open Greedy351495Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a351495.main := by
  refine ⟨⟨seq, seq_greedy⟩, ?_⟩
  intro a hG
  choose p hp1 hp2 using hG.2
  have h : Spec a p := ⟨hG.1, hp1, hp2⟩
  refine ⟨inj h, ?_⟩
  ext m
  constructor
  · rintro ⟨j, rfl⟩
    exact pos h j
  · intro hm
    exact surj h m hm
