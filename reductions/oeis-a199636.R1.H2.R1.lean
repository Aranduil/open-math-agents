import OMAReductions.R_oeis_a199636_R1
import Mathlib

/-!
# A parity-count certificate against divergence
Credit: @Zihanbubu. Source: https://oeis.org/A199636.
Use the unaccelerated Collatz map of the statement and the four residue
classes from @kkvirani. The distinct odd state bound is proved here.
Existence of a qualifying finite parity prefix for every seed is open.
-/

namespace OMA.R_oeis_a199636_R1_H2_R1
open OMA.S_oeis_a199636
open Finset Filter

private lemma distinctOrbit (x : ℕ)
    (ht : Tendsto (fun n : ℕ => collatz^[n] x) atTop atTop) :
    Function.Injective (fun n : ℕ => collatz^[n] x) := by
  have no (i j : ℕ) (h : i < j) (e : collatz^[i] x = collatz^[j] x) : False := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (collatz^[i] x)))
    have rep (t : ℕ) : collatz^[i+t*(j-i)] x = collatz^[i] x := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, show i + (t*(j-i)+(j-i)) = (j-i)+(i+t*(j-i)) by omega,
          Function.iterate_add_apply, ih, ← Function.iterate_add_apply, Nat.sub_add_cancel h.le, e]
    have low : N ≤ i + N*(j-i) := by
      have := Nat.le_mul_of_pos_right N (by omega : 0 < j-i)
      omega
    exact (ne_of_gt (hN _ low)) (rep N)
  intro i j he
  rcases lt_trichotomy i j with hl | heq | hg
  · exact (no i j hl he).elim
  · exact heq
  · exact (no j i hg he.symm).elim

private lemma oneOdd (y : ℕ) (hy : 7 ≤ y) :
    (3*y+1)^5*y ≤ 3^5 * y^5 * (y+2) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : (3*(7+t)+1)^5 + (97355*t^0 + 70167*t^1 + 18054*t^2 + 1998*t^3 + 81*t^4) =
      3^5*(7+t)^4*(7+t+2) := by ring
  calc
    _ ≤ ((3*(7+t)+1)^5 + (97355*t^0 + 70167*t^1 + 18054*t^2 + 1998*t^3 + 81*t^4)) * (7+t) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ = _ := by rw [h]; ring

private lemma accumulate (v : ℕ → ℕ) (lo : ∀ j, 7 ≤ v j)
    (step : ∀ j, v (j+1) = collatz (v j)) (n : ℕ) :
    let s := (range n).filter fun j => v j % 2 = 1
    2^(5*(n-s.card)) * v n ^ 5 * (∏ j ∈ s, v j) ≤
      v 0 ^ 5 * 3^(5*s.card) * (∏ j ∈ s, (v j+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s := (range n).filter fun j => v j % 2 = 1
    let A := 2^(5*(n-s.card))
    let B := v 0 ^ 5 * 3^(5*s.card)
    let P := ∏ j ∈ s, v j
    let Q := ∏ j ∈ s, (v j+2)
    change A * v n ^ 5 * P ≤ B * Q at ih
    have ns : n ∉ s := by simp [s]
    have m : s.card ≤ n := (card_filter_le ..).trans (card_range _).le
    dsimp only
    rw [range_add_one, filter_insert]
    by_cases odd : v n % 2 = 1
    · rw [if_pos odd, card_insert_of_notMem ns, prod_insert ns, prod_insert ns,
        Nat.add_sub_add_right, Nat.mul_add, Nat.mul_one, pow_add,
        step,collatz,if_neg (by omega : ¬ v n % 2 = 0)]
      change A * (3*v n+1)^5 * (v n*P) ≤
        v 0^5 * (3^(5*s.card) * 3^5) * ((v n+2)*Q)
      calc
        _ = (A*P) * ((3*v n+1)^5*v n) := by ring
        _ ≤ (A*P) * (3^5 * v n^5 * (v n+2)) := Nat.mul_le_mul_left _ (oneOdd _ (lo n))
        _ = A * v n^5 * P * (3^5*(v n+2)) := by ring
        _ ≤ B * Q * (3^5*(v n+2)) := Nat.mul_le_mul_right _ ih
        _ = _ := by unfold B; ring
    · have e : 2 * v (n+1) = v n := by
        rw [step, collatz, if_pos (by omega : v n % 2 = 0)]
        omega
      rw [if_neg odd, show n+1-s.card = n-s.card+1 by omega, Nat.mul_add,
        Nat.mul_one, pow_add, mul_assoc _ (2^5) (v (n+1)^5), ← mul_pow, e]
      exact ih

/-- Distinct odd samples have a telescoping majorant, independent of their order. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ), (∀ z ∈ s, m ≤ z ∧ z % 2 = 1) →
    m * (∏ z ∈ s, (z+2)) ≤ (m + 2*s.card) * ∏ z ∈ s, z

/-- A finite parity certificate with a linear allowance for all additive corrections. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → x % 32 ∈ ({7,15,27,31} : Finset ℕ) → ∃ k : ℕ,
    let o := ((range k).filter (fun j => (collatz^[j] x) % 2 = 1)).card
    (7+2*o) * 3^(5*o) < 7 * 2^(5*(k-o))

theorem pack : H1 := by
  intro s
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert z s hz ih =>
    intro m hm
    obtain ⟨mz,oz⟩ := hm z (mem_insert_self ..)
    have h := ih (m+2) (by
      intro y hy
      have o := (hm y (mem_insert_of_mem hy)).2
      have lt := hz y hy
      omega)
    have nz : z ∉ s := fun q => (lt_irrefl z) (hz z q)
    rw [prod_insert nz,prod_insert nz,card_insert_of_notMem nz]
    calc
      _ = (m*(z+2)) * ∏ y ∈ s, (y+2) := by ring
      _ ≤ (z*(m+2)) * ∏ y ∈ s, (y+2) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = z * ((m+2) * ∏ y ∈ s, (y+2)) := by ring
      _ ≤ z * ((m+2+2*s.card) * ∏ y ∈ s, y) := Nat.mul_le_mul_left _ h
      _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a199636_R1.H2 := by
  intro bound find
  rintro ⟨x,hx,hr,hmin,ht⟩
  have hx7 : 7 ≤ x := by simp at hr; omega
  let v (j : ℕ) := collatz^[j] x
  have lo (j : ℕ) : 7 ≤ v j := hx7.trans (hmin j)
  have vi : Function.Injective v := distinctOrbit x ht
  obtain ⟨n,hn⟩ := find x hx hr
  let s := (range n).filter fun j => v j % 2 = 1
  let P := ∏ j ∈ s, v j
  let Q := ∏ j ∈ s, (v j+2)
  let A := 2^(5*(n-s.card))
  let B := 3^(5*s.card)
  have hb := bound (s.image v) 7 (by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨lo j, (mem_filter.mp hj).2⟩)
  rw [card_image_of_injective _ vi,prod_image vi.injOn,prod_image vi.injOn] at hb
  change 7*Q ≤ (7+2*s.card)*P at hb
  have ha := accumulate v lo (fun j => Function.iterate_succ_apply' collatz j x) n
  change A * v n^5 * P ≤ x^5 * B * Q at ha
  have hp : 0 < P := prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 7) (lo i)
  change (7+2*s.card)*B < 7*A at hn
  apply (not_le_of_gt hn)
  apply le_of_mul_le_mul_left _ (show 0 < x^5 * P by positivity)
  calc
    _ = 7*(A*x^5*P) := by ring
    _ ≤ 7*(A*v n^5*P) := by gcongr; exact hmin n
    _ ≤ 7*(x^5*B*Q) := Nat.mul_le_mul_left _ ha
    _ = (x^5*B)*(7*Q) := by ring
    _ ≤ (x^5*B)*((7+2*s.card)*P) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

end OMA.R_oeis_a199636_R1_H2_R1
