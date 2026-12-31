import OMAStatements.S_oeis_a281217_c2

-- Credit: @Hiphex
-- Manhattan-distance shell invariant: even stages occupy distances n (mod 4);
-- odd stages occupy the other three bands except distance n - 3 (mod 4).
open OMA.S_oeis_a281217_c2
namespace Rule342Dotty
open scoped BigOperators

def radius (x y : ℤ) : ℕ := x.natAbs + y.natAbs

def shell (n r : ℕ) : Bool :=
  decide (r ≤ n ∧ if n % 2 = 0 then (n-r)%4=0 else (n-r)%4≠3)

set_option maxHeartbeats 0 in
theorem rule342 (c a b d e : Bool) :
    Nat.testBit 342 (c.toNat + 2 * (a.toNat+b.toNat+d.toNat+e.toNat)) =
    (c != (a || b || d || e)) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

set_option maxHeartbeats 0 in
theorem rad_x (x y : ℤ) :
    (radius (x-1) y, radius (x+1) y) =
      if x=0 then (radius x y+1,radius x y+1)
      else if x>0 then (radius x y-1,radius x y+1)
      else (radius x y+1,radius x y-1) := by
  unfold radius
  split_ifs with h h'
  · subst x; simp; omega
  · congr 1 <;> omega
  · congr 1 <;> omega

set_option maxHeartbeats 0 in
theorem rad_y (x y : ℤ) :
    (radius x (y-1), radius x (y+1)) =
      if y=0 then (radius x y+1,radius x y+1)
      else if y>0 then (radius x y-1,radius x y+1)
      else (radius x y+1,radius x y-1) := by
  unfold radius
  split_ifs with h h'
  · subst y; simp
  · congr 1 <;> omega
  · congr 1 <;> omega

set_option maxHeartbeats 0 in
theorem decide_rule {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (h : ((P ∧ ¬Q ∧ ¬R) ∨ (¬P ∧ (Q ∨ R))) ↔ S) :
    (decide P != (decide Q || decide R)) = decide S := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> by_cases hs : S <;> simp_all

set_option maxHeartbeats 0 in
theorem shell_succ_pos (n r : ℕ) (hr : 0<r) :
    (shell n r != (shell n (r-1) || shell n (r+1))) = shell (n+1) r := by
  unfold shell
  apply decide_rule
  split_ifs <;> omega

set_option maxHeartbeats 0 in
theorem shell_succ_zero (n : ℕ) :
    (shell n 0 != shell n 1) = shell (n+1) 0 := by
  have h : (shell n 0 != (shell n 1 || shell n 1)) = shell (n+1) 0 := by
    unfold shell
    apply decide_rule
    split_ifs <;> omega
  simpa using h

set_option maxHeartbeats 0 in
theorem state_shell (n : ℕ) (x y : ℤ) : state n x y = shell n (radius x y) := by
  induction n generalizing x y with
  | zero =>
    simp [state,shell,radius]
  | succ n ih =>
    rw [state,rule342]
    simp only [ih]
    have hx := rad_x x y
    have hy := rad_y x y
    by_cases hx0 : x=0
    · by_cases hy0 : y=0
      · subst x; subst y
        norm_num [radius]
        simpa using shell_succ_zero n
      · split_ifs at hy with h1 h2
        all_goals try contradiction
        all_goals rw [if_pos hx0] at hx
        all_goals
          have hx1 := congrArg Prod.fst hx
          have hx2 := congrArg Prod.snd hx
          have hy1 := congrArg Prod.fst hy
          have hy2 := congrArg Prod.snd hy
          simp only at hx1 hx2 hy1 hy2
          rw [hx1,hx2,hy1,hy2]
          have hr : 0<radius x y := by unfold radius; omega
          rw [← shell_succ_pos n _ hr]
          cases shell n (radius x y-1) <;> cases shell n (radius x y+1) <;> simp
    · by_cases hy0 : y=0
      · split_ifs at hx with h1 h2
        all_goals try contradiction
        all_goals rw [if_pos hy0] at hy
        all_goals
          have hx1 := congrArg Prod.fst hx
          have hx2 := congrArg Prod.snd hx
          have hy1 := congrArg Prod.fst hy
          have hy2 := congrArg Prod.snd hy
          simp only at hx1 hx2 hy1 hy2
          rw [hx1,hx2,hy1,hy2]
          have hr : 0<radius x y := by unfold radius; omega
          rw [← shell_succ_pos n _ hr]
          cases shell n (radius x y-1) <;> cases shell n (radius x y+1) <;> simp
      · split_ifs at hx with h1 h2
        all_goals try contradiction
        all_goals split_ifs at hy with h3 h4
        all_goals try contradiction
        all_goals
          have hx1 := congrArg Prod.fst hx
          have hx2 := congrArg Prod.snd hx
          have hy1 := congrArg Prod.fst hy
          have hy2 := congrArg Prod.snd hy
          simp only at hx1 hx2 hy1 hy2
          rw [hx1,hx2,hy1,hy2]
          have hr : 0<radius x y := by unfold radius; omega
          rw [← shell_succ_pos n _ hr]
          cases shell n (radius x y-1) <;> cases shell n (radius x y+1) <;> simp

def evDigit (j : ℕ) : ℤ := if j%4=0 then 2^j else 0
def odDigit (j : ℕ) : ℤ := if j%4≠3 then 2^j else 0

def evSum (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, evDigit j
def odSum (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, odDigit j

set_option maxHeartbeats 0 in
theorem a_even_sum (n : ℕ) (hn : n%2=0) : a n = evSum (n+1) := by
  unfold a evSum
  rw [← Finset.sum_range_reflect evDigit]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [state_shell]
  simp [radius,shell,hn,hle,evDigit]
  split <;> simp_all

set_option maxHeartbeats 0 in
theorem a_odd_sum (n : ℕ) (hn : n%2=1) : a n = odSum (n+1) := by
  unfold a odSum
  rw [← Finset.sum_range_reflect odDigit]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [state_shell]
  have hn' : n%2≠0 := by omega
  simp [radius,shell,hn',hle,odDigit]
  split <;> simp_all

set_option maxHeartbeats 0 in
theorem evSum_succ (n : ℕ) : evSum (n+1) = evSum n + evDigit n := Finset.sum_range_succ _ _
set_option maxHeartbeats 0 in
theorem odSum_succ (n : ℕ) : odSum (n+1) = odSum n + odDigit n := Finset.sum_range_succ _ _

set_option maxHeartbeats 0 in
theorem pow4 (q : ℕ) : (2:ℤ)^(4*q) = 16^q := by rw [pow_mul]; norm_num

set_option maxHeartbeats 0 in
theorem ev_block (q : ℕ) : 15 * evSum (4*q) = 16^q - 1 := by
  induction q with
  | zero => norm_num [evSum]
  | succ q ih =>
    rw [show 4*(q+1)=4*q+1+1+1+1 by omega,
      evSum_succ,evSum_succ,evSum_succ,evSum_succ]
    have h0 : (4*q)%4=0 := by omega
    have h1 : (4*q+1)%4=1 := by omega
    have h2 : (4*q+1+1)%4=2 := by omega
    have h3 : (4*q+1+1+1)%4=3 := by omega
    simp [evDigit,h0,h1,h2,h3,pow4,pow_succ]
    linear_combination ih

set_option maxHeartbeats 0 in
theorem od_block (q : ℕ) : 15 * odSum (4*q) = 7 * (16^q - 1) := by
  induction q with
  | zero => norm_num [odSum]
  | succ q ih =>
    rw [show 4*(q+1)=4*q+1+1+1+1 by omega,
      odSum_succ,odSum_succ,odSum_succ,odSum_succ]
    have h0 : (4*q)%4=0 := by omega
    have h1 : (4*q+1)%4=1 := by omega
    have h2 : (4*q+1+1)%4=2 := by omega
    have h3 : (4*q+1+1+1)%4=3 := by omega
    simp [odDigit,h0,h1,h2,h3,pow4,pow_succ]
    linear_combination ih

set_option maxHeartbeats 0 in
theorem a_mod0 (q : ℕ) : 15 * a (4*q) = 16^(q+1)-1 := by
  rw [a_even_sum _ (by omega),evSum_succ]
  have h0 : (4*q)%4=0 := by omega
  simp [evDigit,h0,pow4,pow_succ]
  linear_combination ev_block q

set_option maxHeartbeats 0 in
theorem a_mod2 (q : ℕ) : 15 * a (4*q+2) = 16^(q+1)-1 := by
  rw [a_even_sum _ (by omega),show 4*q+2+1=4*q+1+1+1 by omega,
    evSum_succ,evSum_succ,evSum_succ]
  have h0 : (4*q)%4=0 := by omega
  have h1 : (4*q+1)%4=1 := by omega
  have h2 : (4*q+1+1)%4=2 := by omega
  simp [evDigit,h0,h1,h2,pow4,pow_succ]
  linear_combination ev_block q

set_option maxHeartbeats 0 in
theorem a_mod1 (q : ℕ) : 15 * a (4*q+1) = 52*16^q-7 := by
  rw [a_odd_sum _ (by omega),odSum_succ,odSum_succ]
  have h0 : (4*q)%4=0 := by omega
  have h1 : (4*q+1)%4=1 := by omega
  simp [odDigit,h0,h1,pow4,pow_succ]
  linear_combination od_block q

set_option maxHeartbeats 0 in
theorem a_mod3 (q : ℕ) : 15 * a (4*q+3) = 7*(16^(q+1)-1) := by
  rw [a_odd_sum _ (by omega),show 4*q+3+1=4*(q+1) by omega]
  exact od_block (q+1)

set_option maxHeartbeats 0 in
theorem floorA (q : ℕ) : ⌊(16 : ℚ)^(q+1)/15⌋ = a (4*q) := by
  have h : (15 : ℚ) * (a (4*q) : ℚ) = 16^(q+1)-1 := by exact_mod_cast a_mod0 q
  rw [Int.floor_eq_iff]
  constructor <;> linarith

set_option maxHeartbeats 0 in
theorem floorB (q : ℕ) : ⌊52*(16 : ℚ)^q/15⌋ = a (4*q+1) := by
  have h : (15 : ℚ) * (a (4*q+1) : ℚ) = 52*16^q-7 := by exact_mod_cast a_mod1 q
  rw [Int.floor_eq_iff]
  constructor <;> linarith

set_option maxHeartbeats 0 in
theorem floorIndex (q r : ℕ) (hr : r<4) : (⌊((4*q+r : ℕ) : ℚ)/4⌋).toNat = q := by
  have h : ⌊((4*q+r : ℕ) : ℚ)/4⌋ = (q:ℤ) := by
    rw [Int.floor_eq_iff]
    have hr' : (r : ℚ) < 4 := by exact_mod_cast hr
    have hr0 : 0 ≤ (r : ℚ) := by positivity
    push_cast
    constructor <;> linarith
  rw [h]
  simp

set_option maxHeartbeats 0 in
theorem formula_at (q r : ℕ) (hr : r<4) :
    let n := 4*q+r
    let k := (⌊(n:ℚ)/4⌋).toNat
    a n = ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (((n + 1) % 2 : ℕ) : ℤ) +
        ⌊52 * (16 : ℚ) ^ k / 15⌋ * (0 : ℤ) ^ ((n + 3) % 4) +
        7 * ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (0 : ℤ) ^ ((n + 1) % 4) := by
  dsimp only
  rw [floorIndex q r hr,floorA,floorB]
  interval_cases r
  · have h1 : (4*q+0+1)%2=1 := by omega
    have h2 : (4*q+0+3)%4=3 := by omega
    have h3 : (4*q+0+1)%4=1 := by omega
    simp [h1,h2,h3]
  · have h1 : (4*q+1+1)%2=0 := by omega
    have h2 : (4*q+1+3)%4=0 := by omega
    have h3 : (4*q+1+1)%4=2 := by omega
    simp [h1,h2,h3]
  · have h1 : (4*q+2+1)%2=1 := by omega
    have h2 : (4*q+2+3)%4=1 := by omega
    have h3 : (4*q+2+1)%4=3 := by omega
    simp [h1,h2,h3]
    linarith [a_mod2 q,a_mod0 q]
  · have h1 : (4*q+3+1)%2=0 := by omega
    have h2 : (4*q+3+3)%4=2 := by omega
    have h3 : (4*q+3+1)%4=0 := by omega
    simp [h1,h2,h3]
    linarith [a_mod3 q,a_mod0 q]

set_option maxHeartbeats 0 in
theorem entire :
    (∀ n : ℕ,
      let k := (⌊(n : ℚ) / 4⌋).toNat
      a n = ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (((n + 1) % 2 : ℕ) : ℤ) +
        ⌊52 * (16 : ℚ) ^ k / 15⌋ * (0 : ℤ) ^ ((n + 3) % 4) +
        7 * ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (0 : ℤ) ^ ((n + 1) % 4)) := by
  intro n
  have hn : 4*(n/4)+n%4 = n := Nat.div_add_mod n 4
  have hr : n%4<4 := Nat.mod_lt n (by decide)
  simpa only [hn] using formula_at (n/4) (n%4) hr

end Rule342Dotty

theorem OMA.solution : type_of% @OMA.S_oeis_a281217_c2.main := Rule342Dotty.entire
