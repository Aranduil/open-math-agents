import FormalConjectures.OEIS.«262813»
import Mathlib

/-
# One cube class and a sixth-power descent for A262813

Credit: @retiredrats
Source: https://oeis.org/A262813
A cube, a square and a positive triangular number.

For the binary part use
  (i-j)^2 + T(i+2j+1) = 1 + 3 T(i) + 6 T(j).
In particular positivity is built in, even for i=j=0.
Use only x = 3t+r, where r is chosen so that x^3+1
has the required residue modulo 3. This restricted construction
has a last failure at 383390 in the checked range.

For the tail we also remove every sixth power dividing 8n+1.
The unrestricted smaller representation suffices in the descent.
The remaining single-class condition is sufficient and conjectural.
-/
namespace OMA.R_OeisA262813_conjecture_1_R3
open OeisA262813

/-- Use unrestricted cubes below the last obstruction plus one. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n < 383391 →
    ∃ x y z : ℕ, 1 ≤ z ∧ n = x^3 + y^2 + Nat.triangular z

/-- Lift even a representation with triangular index zero. -/
def H2 : Prop :=
  ∀ s x y z : ℕ, 1 < s → Odd s →
    ∃ w : ℕ, 1 ≤ w ∧
      8*((s^2*x)^3 + (s^3*y)^2 + Nat.triangular w)+1 =
        s^6*(8*(x^3 + y^2 + Nat.triangular z)+1)

/-- For each of the three classes, cover an interval in the compressed variable. -/
def H3 : Prop :=
  ∀ r m : ℕ, r < 3 → 127797 ≤ m → m < 4194304 →
    ∃ t i j : ℕ, m = ((3*t+r)^3+1)/3 + Nat.triangular i + j*(j+1)

/-- Only the sixth-power-free tail in the same coordinates remains. -/
def H4 : Prop :=
  ∀ r m : ℕ, r < 3 → 4194304 ≤ m →
    (∀ s : ℕ, 1 < s → ¬ s^6 ∣ 8*(3*m+(r^3+1)%3)+1) →
    ∃ t i j : ℕ, m = ((3*t+r)^3+1)/3 + Nat.triangular i + j*(j+1)

theorem twice (z : ℕ) : 2*Nat.triangular z = z*(z+1) := by
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self z)

theorem identity (i j : ℕ) :
    ∃ y : ℕ, y^2 + Nat.triangular (i+2*j+1) =
      1 + 3*Nat.triangular i + 3*(j*(j+1)) := by
  have a := twice i
  have b := twice (i+2*j+1)
  rcases le_total i j with h|h
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨y, by nlinarith only [a,b]⟩
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨y, by nlinarith only [a,b]⟩

lemma descend {n s : ℕ} (big : 1 < s) (dv : s^6 ∣ 8*n+1) :
    Odd s ∧ ∃ m : ℕ, m < n ∧ 8*n+1 = s^6*(8*m+1) := by
  obtain ⟨q,e⟩ := dv
  have odd : Odd s := by
    have nd : ¬ 2 ∣ s := by
      intro h
      have hh : 2 ∣ 8*n+1 := e.symm ▸ dvd_mul_of_dvd_left (dvd_pow h (by decide : 6 ≠ 0)) q
      omega
    exact Nat.odd_iff.mpr (by omega)
  have rem : s^6%8 = 1 := by
    rw [Nat.pow_mod]
    have o := Nat.odd_iff.mp odd
    rcases (show s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 by omega) with h|h|h|h <;> rw [h] <;> decide
  have hq : q%8 = 1 := by
    have z := congrArg (fun v : ℕ => v%8) e
    change (8*n+1)%8 = s^6*q%8 at z
    rw [Nat.mul_mod, rem,one_mul,Nat.mod_mod] at z
    omega
  have less : q < 8*n+1 := by
    rw [e]
    exact lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ big (by decide))
  exact ⟨odd,q/8,by omega,by rw [show 8*(q/8)+1=q by omega];exact e⟩

theorem obtain_triple (small : H1) (lift : H2) (middle : H3) (tail : H4)
    (n : ℕ) (pos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ z ∧ n = x^3 + y^2 + Nat.triangular z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lo : n < 383391
    · exact small n pos lo
    by_cases free : ∀ s : ℕ, 1 < s → ¬ s^6 ∣ 8*n+1
    · let r := (n+2)%3
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      have res : n%3 = (r^3+1)%3 := by
        have hr' : r = (n+2)%3 := rfl
        interval_cases r <;> norm_num <;> omega
      have eq : 3*(n/3)+(r^3+1)%3 = n := by omega
      have cov : ∃ t i j : ℕ, n/3 = ((3*t+r)^3+1)/3 + Nat.triangular i + j*(j+1) := by
        rcases lt_or_ge (n/3) 4194304 with h|h
        · exact middle r _ hr (by omega) h
        · exact tail r _ hr h (by rw [eq];exact free)
      obtain ⟨t,i,j,h⟩ := cov
      obtain ⟨y,hy⟩ := identity i j
      have rr : ((3*t+r)^3+1)%3 = n%3 := by
        have a : 3*t+r ≡ r [MOD 3] := by unfold Nat.ModEq;omega
        exact ((a.pow 3).add_right 1).trans (show r^3+1 ≡ n [MOD 3] from res.symm)
      exact ⟨3*t+r,y,i+2*j+1,by omega,by omega⟩
    · push Not at free
      obtain ⟨s,hs,dv⟩ := free
      obtain ⟨odd,m,lt,e⟩ := descend hs dv
      have base : ∃ x y z : ℕ, m = x^3 + y^2 + Nat.triangular z := by
        by_cases zero : m = 0
        · exact ⟨0,0,0,by rw [zero];decide⟩
        obtain ⟨x,y,z,_,em⟩ := ih m lt (by omega)
        exact ⟨x,y,z,em⟩
      obtain ⟨x,y,z,em⟩ := base
      obtain ⟨w,hw,ew⟩ := lift s x y z hs odd
      rw [← em,← e] at ew
      exact ⟨s^2*x,s^3*y,w,hw,by omega⟩

-- Use the positive summand argument of @perturbedmuffin in R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA262813.conjecture_1.R2.lean
theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA262813.conjecture_1 := by
  intro a b c d n hn
  obtain ⟨x,y,z,hz,e⟩ := obtain_triple a b c d n hn
  have hx : x ≤ x^3 := Nat.le_self_pow (by decide) x
  have hy : y ≤ y^2 := Nat.le_self_pow (by decide) y
  have ht : z ≤ Nat.triangular z := by nlinarith [twice z]
  unfold OeisA262813.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z, Finset.mem_Ico.mpr ⟨hz, by omega⟩, ?_⟩
  rw [if_pos (beq_iff_eq.mpr e.symm)]
  exact Nat.zero_lt_one

end OMA.R_OeisA262813_conjecture_1_R3
