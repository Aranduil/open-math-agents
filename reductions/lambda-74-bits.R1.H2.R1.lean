import OMAReductions.R_lambda_74_bits_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/Busy_Beaver_for_lambda_calculus
-- The arithmetic walk is from @kkvirani's lambda-74-bits.R1, PR #390618.
-- Original statement by @nlhoahiep.

/-!
# Four-step barriers and the size of the exceptional set

Count the odd terms, independently of the saturating counter. Failure is
equivalent to losing a unit of budget at a block boundary. Two blocks
before the first deficit the surplus can only be one or zero. The first
case requires eight even terms. The second requires just one odd term,
in the first four positions. Inverting those eight parity bits shows
exactly which five residue classes have to be avoided at those times.

For comparison we also bound the exceptional set over *all* initial
values modulo 2^N. A deficit at any block k ≥ K, 4k ≤ N, has probability
at most (16/27)^K / 3. This is a maximal inequality, uniform in N.
It is derived by freezing a multiplicative weight at the first hit.
It does not settle the pointwise question at 5.
-/

namespace OMA.R_lambda_74_bits_R1_H2_R1

open Finset

/-- At one unit of surplus the next eight bits must not all vanish. -/
def H1 : Prop :=
  ∀ k : ℕ, 128 ≤ k →
    let s := (fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2))^[4*k] (5,0)
    s.2 = k+1 → s.1 % 256 ≠ 0

/-- At zero surplus exclude the four singletons in the earlier half. -/
def H2 : Prop :=
  ∀ k : ℕ, 128 ≤ k →
    let s := (fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2))^[4*k] (5,0)
    s.2 = k → s.1 % 256 ∉ ([1,154,164,168] : List ℕ)

-- The first 129 positive block endpoints suffice to start the induction.
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem initial :
    let F := fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2)
    ∀ k : ℕ, k ≤ 129 → k ≤ (F^[4*k] (5,0)).2 := by
  intro F k hk
  have check : (List.range 130).all (fun i => decide (i ≤ (F^[4*i] (5,0)).2)) = true := by
    unfold F
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))

-- In these tests the second coordinate starts at zero.
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem eight :
    let F := fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2)
    ∀ x : ℕ, x < 256 →
      ((F^[8] (x,0)).2 = 0 ↔ x = 0) ∧
      ((F^[4] (x,0)).2 = 1 ∧ (F^[8] (x,0)).2 = 1 ↔ x ∈ ([1,154,164,168] : List ℕ)) := by
  intro F x hx
  have check : (List.range 256).all (fun y => decide (
      ((F^[8] (y,0)).2 = 0 ↔ y = 0) ∧
      ((F^[4] (y,0)).2 = 1 ∧ (F^[8] (y,0)).2 = 1 ↔ y ∈ ([1,154,164,168] : List ℕ)))) = true := by
    unfold F
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check x (List.mem_range.mpr hx))

theorem shift :
    let F := fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2)
    ∀ i j x c : ℕ, i ≤ j →
      (F^[i] (x,c)).2 = c + (F^[i] (x % 2^j,0)).2 := by
  intro F
  have aux (i : ℕ) (u v c d : ℕ) (e : u % 2^i = v % 2^i) :
      (F^[i] (u,c)).2 + d = (F^[i] (v,d)).2 + c := by
    induction i generalizing u v c d with
    | zero => simp [Nat.add_comm]
    | succ i ih =>
      have ep : u % 2 = v % 2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero i)) e
      have ev : (u/2) % 2^i = (v/2) % 2^i := by
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ', e]
      have h := ih (5*(u/2)) (5*(v/2)) (c+u%2) (d+v%2) (Nat.ModEq.mul_left 5 ev)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      change (F^[i] (5*(u/2), c+u%2)).2 + d = (F^[i] (5*(v/2),d+v%2)).2 + c
      omega
  intro i j x c hij
  have h := aux i x (x%2^j) c 0
    (Nat.ModEq.of_dvd (pow_dvd_pow 2 hij) (show x % 2^j = x % 2^j % 2^j by simp))
  omega

/-- The saturating subtraction cannot hide a first deficit. -/
theorem blocks :
    let F := fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2)
    OMA.R_lambda_74_bits_R1.H2 ↔ ∀ k : ℕ, k ≤ (F^[4*k] (5,0)).2 := by
  intro F
  let G := fun z : ℕ × ℕ => (5 * (z.1 / 2), if z.1 % 2 = 1 then z.2+3 else z.2-1)
  let a := fun n : ℕ => F^[n] (5,0)
  let b := fun n : ℕ => G^[n] (5,5)
  let P := fun n : ℕ => (b n).1 = (a n).1 ∧ (b n).2 + n = 5 + 4*(a n).2
  have base : P 0 := ⟨rfl,rfl⟩
  have step (n : ℕ) (h : P n) (hb : 1 ≤ (b n).2) : P (n+1) := by
    have sa : a (n+1) = F (a n) := Function.iterate_succ_apply' _ _ _
    have sb : b (n+1) = G (b n) := Function.iterate_succ_apply' _ _ _
    obtain ⟨eq,bal⟩ := h
    unfold P
    rw [sa,sb]
    refine ⟨congrArg (fun x : ℕ => 5 * (x / 2)) eq, ?_⟩
    change (if (b n).1 % 2 = 1 then (b n).2+3 else (b n).2-1) + (n+1) =
      5 + 4*((a n).2 + (a n).1%2)
    rw [eq]
    split <;> omega
  change (∀ n, 2 ≤ (b n).2 ∨ ((b n).1 % 2 = 0 ∧ 1 ≤ (b n).2)) ↔
    ∀ k, k ≤ (a (4*k)).2
  constructor
  · intro h k
    have pos (i : ℕ) : 1 ≤ (b i).2 := by have := h i; omega
    have inv (n : ℕ) : P n := by
      induction n with
      | zero => exact base
      | succ n ih => exact step n ih (pos n)
    by_contra fail
    have bal := (inv (4*k)).2
    have e : (b (4*k)).2 = 1 := by have := pos (4*k); omega
    have even := ((h (4*k)).resolve_left (by omega)).1
    have z := pos (4*k+1)
    have sb : b (4*k+1) = G (b (4*k)) := Function.iterate_succ_apply' _ _ _
    simp [sb,G,even,e] at z
  · intro h
    have mono : Monotone (fun i => (a i).2) := by
      apply monotone_nat_of_le_succ
      intro i
      have ei : a (i+1) = F (a i) := Function.iterate_succ_apply' _ _ _
      simp [ei, F]
    have hi (n : ℕ) (inv : P n) : 2 ≤ (b n).2 := by
      have h' := (h (n/4)).trans (mono (show 4*(n/4) ≤ n by omega))
      have bal := inv.2
      change n/4 ≤ (a n).2 at h'
      omega
    intro n
    left
    apply hi
    induction n with
    | zero => exact base
    | succ n ih => exact step n ih (by have := hi n ih; omega)

open Finset

-- Replacing the remaining factors of 16 by 27 costs at most the
-- available exponent, since 4k - j is at least 3k + 1.
theorem highMass (K k j : ℕ) (h : K ≤ k) (hj : j < k) :
    3 * 27^K * 2^(4*k) ≤ (16:ℕ)^K * 3^(4*k-j) := by
  have h16 : (2:ℕ)^(4*k) = 16^K * 16^(k-K) := by
    rw [pow_mul, ← pow_add, Nat.add_sub_of_le h, show (2:ℕ)^4 = 16 by decide]
  have h27 : (27:ℕ)^K * 27^(k-K) = 3^(3*k) := by
    rw [← pow_add, Nat.add_sub_of_le h, pow_mul, show (3:ℕ)^3 = 27 by decide]
  calc
    _ = 16^K * (3 * (27^K * 16^(k-K))) := by rw [h16]; ring
    _ ≤ 16^K * (3 * (27^K * 27^(k-K))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by decide : (16:ℕ) ≤ 27) _)))
    _ = 16^K * 3^(3*k+1) := by rw [h27, pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 3*k+1 ≤ 4*k-j by omega))

theorem massPair (a w : ℕ → ℕ → ℕ) (az : ∀ x, a 0 x = x)
    (an : ∀ n x, a (n+1) x = 5 * (a n x / 2))
    (wz : ∀ x, w 0 x = 0)
    (wn : ∀ n x, w (n+1) x = w n x + a n x % 2) :
    (∀ n x t, t ≤ n → w t (x + 2^n) = w t x) ∧
    (∀ n x, 3^(n+1-w (n+1) x) + 3^(n+1-w (n+1) (x+2^n)) =
      (4:ℕ) * 3^(n-w n x)) := by
  -- The displacement stays even for the first n steps, so every
  -- parity counted up to that point is the same in both trajectories.
  have shift (n x t : ℕ) (ht : t ≤ n) :
      a t (x + 2^n) = a t x + 5^t * 2^(n-t) ∧
      w t (x + 2^n) = w t x := by
    induction t with
    | zero => simp [az, wz]
    | succ t ih =>
      obtain ⟨ha, hw⟩ := ih (by omega)
      have he : a t (x + 2^n) = a t x + 5^t * 2^(n-(t+1)) * 2 := by
        rw [ha, show n-t = n-(t+1)+1 by omega, pow_succ, mul_assoc]
      constructor
      · have hd : (a t x + 5^t * 2^(n-(t+1)) * 2) / 2 =
            a t x / 2 + 5^t * 2^(n-(t+1)) := by omega
        rw [an, an, he, hd, pow_succ]
        ring
      · rw [wn, wn, hw, he]
        omega
  refine ⟨fun n x t ht => (shift n x t ht).2, ?_⟩
  intro n x
  have hodd (m : ℕ) : (5:ℕ)^m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hbound : w n x ≤ n := by
    induction n with
    | zero => simp [wz]
    | succ n ih => rw [wn]; omega
  -- At the next step the displacement is odd. Exactly one branch
  -- gains a unit of weight, giving the two mass factors 1 and 3.
  obtain ⟨ha, hw⟩ := shift n x n le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at ha
  have hp : (a n x % 2 = 0 ∧ a n (x+2^n) % 2 = 1) ∨
      (a n x % 2 = 1 ∧ a n (x+2^n) % 2 = 0) := by
    rw [ha]
    have := hodd n
    omega
  have h0 : n+1-(w n x + 0) = n-w n x + 1 := by omega
  have h1 : n+1-(w n x + 1) = n-w n x := by omega
  rw [wn, wn, hw]
  rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy, h0, h1, pow_succ] <;> ring

open Finset

open Classical in
theorem lateDensity (w : ℕ → ℕ → ℕ) (zero : ∀ x, w 0 x = 0)
    (stable : ∀ n x t, t ≤ n → w t (x + 2 ^ n) = w t x)
    (pair : ∀ n x, 3 ^ (n + 1 - w (n + 1) x) +
      3 ^ (n + 1 - w (n + 1) (x + 2 ^ n)) = (4 : ℕ) * 3 ^ (n - w n x))
    (K N : ℕ) :
    let hit := fun (n x : ℕ) => ∃ k : ℕ, K ≤ k ∧ 4 * k ≤ n ∧ w (4 * k) x < k
    3 * 27 ^ K * ((range (2 ^ N)).filter (hit N)).card ≤ 16 ^ K * 2 ^ N := by
  intro hit
  -- Descendants retain the entire history up to their parent's depth.
  have liftHit (n x : ℕ) (h : hit n x) : hit (n + 1) x := by
    obtain ⟨k, hk, hkn, hw⟩ := h
    exact ⟨k, hk, Nat.le_succ_of_le hkn, hw⟩
  have copyHit (n x : ℕ) : hit n (x + 2 ^ n) ↔ hit n x := by
    constructor
    · rintro ⟨k, hk, hkn, hw⟩
      rw [stable n x _ hkn] at hw
      exact ⟨k, hk, hkn, hw⟩
    · rintro ⟨k, hk, hkn, hw⟩
      exact ⟨k, hk, hkn, by rw [stable n x _ hkn]; exact hw⟩
  -- After the first hit the charge doubles at each step on either branch.
  let c : ℕ → ℕ → ℕ := fun n x =>
    if hit n x then 3 * 27 ^ K * 2 ^ n else 16 ^ K * 3 ^ (n - w n x)
  have child (n x : ℕ) (h : ¬hit n x) :
      c (n + 1) x ≤ 16 ^ K * 3 ^ (n + 1 - w (n + 1) x) := by
    dsimp only [c]
    split_ifs with hh
    · obtain ⟨k, hk, hkn, hw⟩ := hh
      -- A newly detected hit must occur exactly at the current depth.
      have he : n + 1 = 4 * k := by
        by_contra hne
        exact h ⟨k, hk, by omega, hw⟩
      rw [he]
      exact highMass K k (w (4 * k) x) hk hw
    · exact le_rfl
  have step (n x : ℕ) :
      c (n + 1) x + c (n + 1) (x + 2 ^ n) ≤ 4 * c n x := by
    by_cases h : hit n x
    · have h₁ := liftHit n x h
      have h₂ := liftHit n _ ((copyHit n x).mpr h)
      simp only [c, if_pos h, if_pos h₁, if_pos h₂, pow_succ]
      exact le_of_eq (by ring)
    · have h' : ¬hit n (x + 2 ^ n) := fun hx => h ((copyHit n x).mp hx)
      refine (Nat.add_le_add (child n x h) (child n _ h')).trans ?_
      rw [← Nat.mul_add, pair n x]
      simp only [c, if_neg h]
      exact le_of_eq (by ring)
  -- Splitting the next range into its two halves pairs the two children.
  have total (n : ℕ) : (∑ x ∈ range (2 ^ n), c n x) ≤ 16 ^ K * 4 ^ n := by
    induction n with
    | zero =>
      have hn : ¬hit 0 0 := by
        rintro ⟨k, _, hk, hw⟩
        omega
      rw [pow_zero, sum_range_one]
      simp only [c, if_neg hn, zero 0, Nat.sub_zero, pow_zero, mul_one, le_refl]
    | succ n ih =>
      have hr : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, Nat.mul_two]
      rw [hr, sum_range_add, ← sum_add_distrib]
      calc
        _ ≤ ∑ x ∈ range (2 ^ n), 4 * c n x := by
          refine sum_le_sum ?_
          intro x _
          rw [Nat.add_comm (2 ^ n) x]
          exact step n x
        _ = 4 * ∑ x ∈ range (2 ^ n), c n x := (mul_sum _ _ _).symm
        _ ≤ 4 * (16 ^ K * 4 ^ n) := Nat.mul_le_mul_left _ ih
        _ = 16 ^ K * 4 ^ (n + 1) := by rw [pow_succ]; ring
  -- On the hit set every summand has the same value.
  let T := (range (2 ^ N)).filter (hit N)
  change 3 * 27 ^ K * T.card ≤ 16 ^ K * 2 ^ N
  refine le_of_mul_le_mul_right ?_ (show 0 < (2 : ℕ) ^ N by positivity)
  calc
    _ = ∑ _x ∈ T, 3 * 27 ^ K * 2 ^ N := by rw [sum_const, Nat.nsmul_eq_mul]; ring
    _ = ∑ x ∈ T, c N x := by
      refine sum_congr rfl ?_
      intro x hx
      have hh : hit N x := (mem_filter.mp hx).2
      simp only [c, if_pos hh]
    _ ≤ ∑ x ∈ range (2 ^ N), c N x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ 16 ^ K * 4 ^ N := total N
    _ = 16 ^ K * 2 ^ N * 2 ^ N := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow, Nat.mul_assoc]

/- Among all initial residues modulo 2^N, bound the union of all late
four-step deficits. Both the sample size and the horizon vary. -/
open Classical in
theorem exceptional :
    let F := fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2)
    ∀ K N : ℕ,
    3 * 27 ^ K * ((range (2 ^ N)).filter fun x =>
      ∃ k : ℕ, K ≤ k ∧ 4*k ≤ N ∧ (F^[4*k] (x,0)).2 < k).card ≤ 16 ^ K * 2 ^ N := by
  intro F K N
  let a := fun n x : ℕ => (F^[n] (x,0)).1
  let w := fun n x : ℕ => (F^[n] (x,0)).2
  obtain ⟨stable,pair⟩ := massPair a w (fun _ => rfl)
    (fun n x => by unfold a; rw [Function.iterate_succ_apply'])
    (fun _ => rfl) (fun n x => by unfold w a; rw [Function.iterate_succ_apply'])
  exact lateDensity w (fun _ => rfl) stable pair K N

/-- No tail term is lost by restricting the tests to five residues. -/
theorem characterize : OMA.R_lambda_74_bits_R1.H2 ↔ H1 ∧ H2 := by
  let F := fun z : ℕ × ℕ => (5 * (z.1 / 2), z.2 + z.1 % 2)
  let a := fun k : ℕ => F^[4*k] (5,0)
  let d := fun k : ℕ => (a k).1 % 256
  let w := fun i k : ℕ => (F^[i] (d k,0)).2
  have E (k : ℕ) : (w 8 k = 0 ↔ d k = 0) ∧
      (w 4 k = 1 ∧ w 8 k = 1 ↔ d k ∈ ([1,154,164,168] : List ℕ)) :=
    eight (d k) (Nat.mod_lt _ (by decide : 0 < 256))
  have b1 (k : ℕ) : (a (k+1)).2 = (a k).2 + w 4 k := by
    have e : a (k+1) = F^[4] (a k) := by
      unfold a
      rw [show 4*(k+1) = 4+4*k by omega, Function.iterate_add_apply]
    rw [e]
    exact shift 4 8 (a k).1 (a k).2 (by decide)
  have b2 (k : ℕ) : (a (k+2)).2 = (a k).2 + w 8 k := by
    have e : a (k+2) = F^[8] (a k) := by
      unfold a
      rw [show 4*(k+2) = 8+4*k by omega, Function.iterate_add_apply]
    rw [e]
    exact shift 8 8 (a k).1 (a k).2 le_rfl
  change OMA.R_lambda_74_bits_R1.H2 ↔
    (∀ k, 128 ≤ k → (a k).2 = k+1 → d k ≠ 0) ∧
    (∀ k, 128 ≤ k → (a k).2 = k → d k ∉ ([1,154,164,168] : List ℕ))
  have bl : OMA.R_lambda_74_bits_R1.H2 ↔ ∀ k, k ≤ (a k).2 := blocks
  rw [bl]
  constructor
  · intro h
    constructor
    · intro k _ h1 hz
      have hh := h (k+2)
      rw [b2, h1, (E k).1.mpr hz] at hh
      omega
    · intro k _ h0 hm
      have hh := h (k+2)
      rw [b2, h0, ((E k).2.mpr hm).2] at hh
      omega
  · rintro ⟨single,flat⟩ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n ≤ 129
      · exact initial n small
      obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      have h := ih k (by omega)
      have h' := ih (k+1) (by omega)
      have h1 := b1 k
      have h2 := b2 k
      have h3 : (a (k+2)).2 = (a (k+1)).2 + w 4 (k+1) := b1 (k+1)
      by_contra fail
      by_cases eq : (a k).2 = k
      · exact flat k (by omega) eq ((E k).2.mp ⟨by omega,by omega⟩)
      · exact single k (by omega) (by omega) ((E k).1.mp (by omega))

theorem main : H1 → H2 → OMA.R_lambda_74_bits_R1.H2 :=
  fun s f => characterize.mpr ⟨s,f⟩

end OMA.R_lambda_74_bits_R1_H2_R1
