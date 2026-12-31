import OMAReductions.R_wpc_factoring_in_p_R2_H1_R1

-- Credit: @ordinarybob

/-!
Proof of `wpc-factoring-in-p.R2.H1.R1.H1`: polynomial-time `FinTM2` primality testing via the
zero-GCD, zero-sqrt-phi elementary AKS algorithm.
-/

namespace AKS

open Polynomial Finset

-- ### Section 1: Concrete polynomial arithmetic in `(ZMod n)[X] / (X^r - 1)` as `List ℕ`

/-- Add two lists of length `r` modulo `n` pointwise (assuming `0 < n`). -/
def listAddMod (n : ℕ) : List ℕ → List ℕ → List ℕ
  | [], [] => []
  | a :: as, b :: bs => ((a + b) % n) :: listAddMod n as bs
  | a :: as, [] => (a % n) :: listAddMod n as []
  | [], b :: bs => (b % n) :: listAddMod n [] bs

/-- Rotate a list right by 1 (`[c₀, ..., c_{r-1}] ↦ [c_{r-1}, c₀, ..., c_{r-2}]`),
which corresponds to multiplying by `X` modulo `X^r - 1`. -/
def listRotR (l : List ℕ) : List ℕ :=
  match l.reverse with
  | [] => []
  | last :: initRev => last :: initRev.reverse

/-- Scale every entry of a list by `c` modulo `n`. -/
def listScaleMod (n c : ℕ) (l : List ℕ) : List ℕ :=
  l.map (fun x => (c * x) % n)

/-- Multiply two coefficient lists of length `r` modulo `(n, X^r - 1)`:
`polyMulModAux n acc cur bs` computes `acc + ∑_j bs[j] * X^j * cur`. -/
def polyMulModAux (n : ℕ) (acc cur : List ℕ) : List ℕ → List ℕ
  | [] => acc
  | b :: bs =>
    polyMulModAux n (listAddMod n acc (listScaleMod n b cur)) (listRotR cur) bs

def polyMulMod (r n : ℕ) (p q : List ℕ) : List ℕ :=
  polyMulModAux n (List.replicate r 0) p q

/-- The constant polynomial `1` of length `r` modulo `n` (for `r ≥ 1`). -/
def polyOne (r n : ℕ) : List ℕ :=
  match r with
  | 0 => []
  | r' + 1 => (1 % n) :: List.replicate r' 0

/-- Binary exponentiation of `base` to power `e` modulo `(n, X^r - 1)` using `fuel` steps
(we pass `fuel = e.size` or recurse structurally on `Nat.bits e`). -/
def polyPowBits (r n : ℕ) (base : List ℕ) : List Bool → List ℕ
  | [] => polyOne r n
  | b :: bs =>
    let half := polyPowBits r n base bs
    let sq := polyMulMod r n half half
    if b then polyMulMod r n sq base else sq

def polyPowMod (r n : ℕ) (base : List ℕ) (e : ℕ) : List ℕ :=
  polyPowBits r n base (Nat.bits e)

/-- The polynomial `X + a` as a length-`r` list modulo `n` (valid for `r ≥ 2`). -/
def polyXAdd (r n a : ℕ) : List ℕ :=
  match r with
  | 0 => []
  | 1 => [((a + 1) % n)]
  | r' + 2 => (a % n) :: (1 % n) :: List.replicate r' 0

/-- The polynomial `X^(e % r) + a` as a length-`r` list modulo `n` (for `r ≥ 1`). -/
def polyXPowAdd (r n a e : ℕ) : List ℕ :=
  let k := e % r
  (List.range r).map (fun i =>
    ((if i = 0 then a else 0) + (if i = k then 1 else 0)) % n)

-- ### Section 2: Concrete AKS decision function `aksCheck`

/-- Capped integer exponentiation `min (a ^ b) cap`, keeping all intermediates bounded by `cap`. -/
def natPowCapped (cap a : ℕ) : ℕ → ℕ
  | 0 => min 1 cap
  | b + 1 => min (natPowCapped cap a b * a) cap

/-- Exact integer `b`-th root search by binary search on `[lo, hi]`, using capped powers. -/
def hasPowInRange (n b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi < lo then false
    else
      let mid := (lo + hi) / 2
      let v := natPowCapped (n + 1) mid b
      if v = n then true
      else if v < n then hasPowInRange n b fuel (mid + 1) hi
      else if mid = 0 then false
      else hasPowInRange n b fuel lo (mid - 1)

/-- Check if `n` is a perfect power `a^b` with `2 ≤ b ≤ n.size`. -/
def isPerfectPower (n : ℕ) : Bool :=
  (List.range (n.size + 1)).any (fun b =>
    decide (2 ≤ b) && hasPowInRange n b (n.size + 2) 1 n)

/-- Iterative order check: `orderGtLoop r m k cur` checks `cur*m, cur*m^2, ..., cur*m^k ≠ 1 (mod r)`. -/
def orderGtLoop (r m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, cur =>
    let nxt := (cur * m) % r
    decide (nxt ≠ 1) && orderGtLoop r m k nxt

/-- Order check: `∀ k ∈ [1, B], n^k % r ≠ 1`. -/
def orderGt (n B r : ℕ) : Bool :=
  orderGtLoop r (n % r) B (1 % r)

/-- Upper bound `R_max(s)` guaranteed by Nair's elementary LCM bound. -/
def aksB (s : ℕ) : ℕ := (2 * s + 1) ^ 2
def aksRMax (s : ℕ) : ℕ := s * aksB s * (aksB s + 1) / 2 + 3

/-- Find the least `r ∈ [2, R_max]` with `orderGt n B r = true` (0 if none). -/
def findR (n : ℕ) : ℕ :=
  let s := n.size
  let B := aksB s
  let R := aksRMax s
  ((List.range (R + 1)).filter (fun r => decide (2 ≤ r) && orderGt n B r)).headD 0

/-- Check if `n` has a divisor `d` with `2 ≤ d ≤ bound`. -/
def hasSmallDivisor (n bound : ℕ) : Bool :=
  (List.range (bound + 1)).any (fun d => decide (2 ≤ d ∧ d ∣ n))

/-- The polynomial congruence loop: for `a = 1, ..., r`, check
`(X + a)^n ≡ X^(n % r) + a (mod n, X^r - 1)`. -/
def aksPolyLoop (n r : ℕ) : Bool :=
  (List.range r).all (fun i =>
    let a := i + 1
    decide (polyPowMod r n (polyXAdd r n a) n = polyXPowAdd r n a n))

/-- Complete zero-GCD, zero-sqrt-phi AKS primality test. -/
def aksCheck (n : ℕ) : Bool :=
  if n < 2 then false
  else if isPerfectPower n then false
  else
    let r := findR n
    if r < 2 then false
    else if hasSmallDivisor n (min r (n - 1)) then false
    else if n ≤ r then true
    else aksPolyLoop n r

-- ### Section 3: Nair's elementary LCM lower bound (`4^k ≤ lcm(1..2k+1)`)

/-- Exact rational Beta/alternating-binomial identity:
`∑_{j=0}^k (-1)^j C(k, j) / (m + j + 1) = k! * m! / (m + k + 1)!`. -/
private lemma alt_choose_sum_rat (k : ℕ) :
    ∀ m : ℕ,
      (∑ j ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) / ((m + j + 1 : ℕ) : ℚ)) =
      ((k.factorial * m.factorial : ℕ) : ℚ) / ((m + k + 1).factorial : ℚ) := by
  induction k with
  | zero =>
    intro m
    simp [Nat.factorial_succ]
    field_simp
  | succ k ih =>
    intro m
    have hsplit :
        (∑ j ∈ Finset.range (k + 2),
          ((-1 : ℚ) ^ j * (Nat.choose (k + 1) j : ℚ)) / ((m + j + 1 : ℕ) : ℚ)) =
        (∑ j ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) / ((m + j + 1 : ℕ) : ℚ)) -
        (∑ j ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) / (((m + 1) + j + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_one, add_zero]
      have hterm :
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℚ)) /
              ((m + (j + 1) + 1 : ℕ) : ℚ)) =
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) /
              ((m + (j + 1) + 1 : ℕ) : ℚ)) +
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k j : ℚ)) /
              ((m + (j + 1) + 1 : ℕ) : ℚ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hterm]
      have h1 :
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) /
              ((m + (j + 1) + 1 : ℕ) : ℚ)) +
          (1 : ℚ) / ((m + 1 : ℕ) : ℚ) =
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) / ((m + j + 1 : ℕ) : ℚ)) := by
        have hdrop :
            (∑ j ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) /
                ((m + (j + 1) + 1 : ℕ) : ℚ)) =
            ∑ j ∈ Finset.range k,
              ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) /
                ((m + (j + 1) + 1 : ℕ) : ℚ) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
          simp
        rw [hdrop]
        conv_rhs => rw [Finset.sum_range_succ']
        simp
      have h2 :
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k j : ℚ)) /
              ((m + (j + 1) + 1 : ℕ) : ℚ)) =
          -(∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) / (((m + 1) + j + 1 : ℕ) : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm : m + (j + 1) + 1 = (m + 1) + j + 1 := by omega
        rw [hm, pow_succ]
        ring
      linarith
    rw [hsplit, ih m, ih (m + 1)]
    have hpos1 : ((m + k + 1).factorial : ℚ) ≠ 0 := by positivity
    have hpos2 : ((m + 1 + k + 1).factorial : ℚ) ≠ 0 := by positivity
    have hfac1 : (m + 1 + k + 1).factorial = (m + k + 2) * (m + k + 1).factorial := by
      have : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hfac2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have hfac3 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hfac4 : (m + (k + 1) + 1).factorial = (m + k + 2) * (m + k + 1).factorial := by
      have : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [hfac1, hfac2, hfac3, hfac4]
    push_cast
    field_simp
    ring

/-- `(2 * k + 1) * C(2k, k) ≥ 4^k` for all `k`. -/
private lemma four_pow_le_mul_centralBinom (k : ℕ) :
    4 ^ k ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hcb : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 := Nat.choose_succ_right_eq (2 * k + 1) k
      -- C(2k+2, k+1) = C(2k+1, k+1) + C(2k+1, k) = 2 * C(2k+1, k)
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
        congr 1; omega
      have h2 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
        ring
      have h3 : (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k := by
        have h4 : (2 * k + 1) * Nat.choose (2 * k) k =
            (k + 1) * Nat.choose (2 * k + 1) (k + 1) := by
          have := Nat.add_one_mul_choose_eq (2 * k) k
          linarith
        rw [hsym] at h4
        linarith
      calc
        (k + 1) * Nat.choose (2 * (k + 1)) (k + 1)
            = 2 * ((k + 1) * Nat.choose (2 * k + 1) k) := by rw [h2]; ring
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by rw [h3]; ring
    have hmul : (k + 1) * 4 ^ (k + 1) ≤ (k + 1) * ((2 * (k + 1) + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by
      calc
        (k + 1) * 4 ^ (k + 1) = 4 * (k + 1) * 4 ^ k := by rw [pow_succ]; ring
        _ ≤ 4 * (k + 1) * ((2 * k + 1) * Nat.choose (2 * k) k) := by
          exact Nat.mul_le_mul_left _ ih
        _ ≤ 2 * (2 * k + 3) * ((2 * k + 1) * Nat.choose (2 * k) k) := by
          exact Nat.mul_le_mul_right _ (by omega)
        _ = (2 * (k + 1) + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by ring
        _ = (2 * (k + 1) + 1) * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by rw [← hcb]
        _ = (k + 1) * ((2 * (k + 1) + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- Nair's elementary LCM bound: if every `j ∈ [1, 2k+1]` divides `L` (`0 < L`), then `4^k ≤ L`. -/
private lemma four_pow_le_of_forall_dvd (k L : ℕ) (hL : 0 < L)
    (hdvd : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * k + 1 → j ∣ L) : 4 ^ k ≤ L := by
  have hid := alt_choose_sum_rat k k
  have hden : (2 * k + 1) * Nat.choose (2 * k) k * (k.factorial * k.factorial) =
      (2 * k + 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at h1
    rw [show 2 * k + 1 = (2 * k) + 1 by omega, Nat.factorial_succ]
    calc
      (2 * k + 1) * Nat.choose (2 * k) k * (k.factorial * k.factorial)
          = (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by ring
      _ = (2 * k + 1) * (2 * k).factorial := by rw [h1]
  have hrat : (L : ℚ) / (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * ((L / (k + j + 1) : ℕ) : ℚ) := by
    have hmul := congrArg (fun x : ℚ => (L : ℚ) * x) hid
    rw [Finset.mul_sum] at hmul
    have hLHS :
        (∑ j ∈ Finset.range (k + 1),
          (L : ℚ) * (((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) / ((k + j + 1 : ℕ) : ℚ))) =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * ((L / (k + j + 1) : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j < k + 1 := Finset.mem_range.mp hj
      have hd : k + j + 1 ∣ L := hdvd (k + j + 1) (by omega) (by omega)
      have hdiv : ((L / (k + j + 1) : ℕ) : ℚ) * ((k + j + 1 : ℕ) : ℚ) = (L : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hd
      have hne : ((k + j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hne]
      nlinarith
    have hRHS :
        (L : ℚ) * (((k.factorial * k.factorial : ℕ) : ℚ) / ((k + k + 1).factorial : ℚ)) =
        (L : ℚ) / (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
      rw [show k + k + 1 = 2 * k + 1 by omega, ← hden]
      have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
      have hcbne : (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) ≠ 0 := by
        have hpos : 0 < (2 * k + 1) * Nat.choose (2 * k) k :=
          Nat.lt_of_lt_of_le (by positivity) (four_pow_le_mul_centralBinom k)
        exact_mod_cast hpos.ne'
      push_cast
      field_simp [hkf, hcbne]
    linarith
  -- The RHS is an integer!
  let z : ℤ := ∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) * ((L / (k + j + 1) : ℕ) : ℤ)
  have hz : (z : ℚ) = (L : ℚ) / (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
    rw [hrat]
    dsimp only [z]
    push_cast
    rfl
  have hpos_d : 0 < (2 * k + 1) * Nat.choose (2 * k) k :=
    Nat.lt_of_lt_of_le (by positivity) (four_pow_le_mul_centralBinom k)
  have hzd : (z : ℚ) * (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) = (L : ℚ) := by
    rw [hz]
    have hne : (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpos_d.ne'
    exact div_mul_cancel₀ _ hne
  have hzi : z * (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℤ) = (L : ℤ) := by
    exact_mod_cast hzd
  have hzpos : (0 : ℤ) < z := by
    by_contra hle
    push Not at hle
    have hprod : z * (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
    omega
  have hd_le_L : (2 * k + 1) * Nat.choose (2 * k) k ≤ L := by
    have h1 : (1 : ℤ) * (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℤ) ≤
        z * (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [hzi, one_mul] at h1
    exact_mod_cast h1
  exact (four_pow_le_mul_centralBinom k).trans hd_le_L

/-- Existence of a small modulus `r ∈ [2, aksRMax n.size]` with `∀ k ∈ [1, aksB n.size], n^k % r ≠ 1`. -/
lemma exists_good_r {n : ℕ} (hn : 2 ≤ n) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ aksRMax n.size ∧ ∀ k : ℕ, 1 ≤ k → k ≤ aksB n.size → n ^ k % r ≠ 1 := by
  let s := n.size
  let B := aksB s
  let P : ℕ := ∏ k ∈ Finset.Icc 1 B, (n ^ k - 1)
  have hPpos : 0 < P := by
    refine Finset.prod_pos fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnk : 2 ≤ n ^ k := by
      calc 2 ≤ n := hn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk1
    omega
  have hlt_pow : n < 2 ^ s := Nat.lt_size_self n
  have hP_lt : P < 2 ^ (s * B * (B + 1) / 2) := by
    have h1 : P < ∏ k ∈ Finset.Icc 1 B, n ^ k := by
      have hsub : ∀ k ∈ Finset.Icc 1 B, n ^ k - 1 ≤ n ^ k := fun k _ => Nat.sub_le _ _
      have h1mem : 1 ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨le_rfl, by
        simp [B, aksB, sq]⟩
      have h1lt : n ^ 1 - 1 < n ^ 1 := by rw [pow_one]; omega
      have hsplit1 : P = (n ^ 1 - 1) * ∏ k ∈ (Finset.Icc 1 B).erase 1, (n ^ k - 1) :=
        (Finset.mul_prod_erase _ _ h1mem).symm
      have hsplit2 : (∏ k ∈ Finset.Icc 1 B, n ^ k) = n ^ 1 * ∏ k ∈ (Finset.Icc 1 B).erase 1, n ^ k :=
        (Finset.mul_prod_erase _ _ h1mem).symm
      rw [hsplit1, hsplit2]
      have hprod_pos : 0 < ∏ k ∈ (Finset.Icc 1 B).erase 1, n ^ k :=
        Finset.prod_pos fun k _ => pow_pos (by omega) k
      have hprod_le : (∏ k ∈ (Finset.Icc 1 B).erase 1, (n ^ k - 1)) ≤
          ∏ k ∈ (Finset.Icc 1 B).erase 1, n ^ k :=
        Finset.prod_le_prod' fun k _ => Nat.sub_le _ _
      calc (n ^ 1 - 1) * ∏ k ∈ (Finset.Icc 1 B).erase 1, (n ^ k - 1)
          ≤ (n ^ 1 - 1) * ∏ k ∈ (Finset.Icc 1 B).erase 1, n ^ k := Nat.mul_le_mul_left _ hprod_le
        _ < n ^ 1 * ∏ k ∈ (Finset.Icc 1 B).erase 1, n ^ k := Nat.mul_lt_mul_of_pos_right h1lt hprod_pos
    have h2 : (∏ k ∈ Finset.Icc 1 B, n ^ k) ≤ ∏ k ∈ Finset.Icc 1 B, (2 ^ s) ^ k :=
      Finset.prod_le_prod' fun k _ => Nat.pow_le_pow_left hlt_pow.le k
    have h3 : (∏ k ∈ Finset.Icc 1 B, (2 ^ s) ^ k) = 2 ^ (s * ∑ k ∈ Finset.Icc 1 B, k) := by
      have hpow : (∏ k ∈ Finset.Icc 1 B, (2 ^ s) ^ k) = (2 ^ s) ^ (∑ k ∈ Finset.Icc 1 B, k) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      rw [hpow, ← pow_mul]
    have hsum : ∑ k ∈ Finset.Icc 1 B, k = B * (B + 1) / 2 := by
      have hIcc : ∑ k ∈ Finset.Icc 1 B, k = ∑ k ∈ Finset.range (B + 1), k := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        have : Finset.Icc 1 B = (Finset.range B).image (· + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
          · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩; omega
        rw [this, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
      rw [hIcc, Finset.sum_range_id]
      simp [mul_comm]
    have heven : 2 ∣ B * (B + 1) := by
      rcases Nat.even_or_odd B with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
    have hexp : s * (B * (B + 1) / 2) = s * B * (B + 1) / 2 := by
      rw [← Nat.mul_div_assoc s heven, mul_assoc]
    calc
      P < ∏ k ∈ Finset.Icc 1 B, n ^ k := h1
      _ ≤ ∏ k ∈ Finset.Icc 1 B, (2 ^ s) ^ k := h2
      _ = 2 ^ (s * ∑ k ∈ Finset.Icc 1 B, k) := h3
      _ = 2 ^ (s * B * (B + 1) / 2) := by rw [hsum, hexp]
  let K := s * B * (B + 1) / 4 + 1
  have h2K : s * B * (B + 1) / 2 < 2 * K := by omega
  have hP_lt_4K : P < 4 ^ K := by
    have h4 : 4 ^ K = 2 ^ (2 * K) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    rw [h4]
    exact hP_lt.trans (Nat.pow_lt_pow_right (by decide) h2K)
  have hnotall : ¬ ∀ j : ℕ, 1 ≤ j → j ≤ 2 * K + 1 → j ∣ P := fun hall =>
    not_lt_of_ge (four_pow_le_of_forall_dvd K P hPpos hall) hP_lt_4K
  push Not at hnotall
  obtain ⟨r, hr1, hrle, hrndvd⟩ := hnotall
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have : r = 1 := by omega
    subst this
    exact hrndvd (one_dvd P)
  have hrR : r ≤ aksRMax s := by
    change r ≤ s * B * (B + 1) / 2 + 3
    omega
  refine ⟨r, hr2, hrR, fun k hk1 hkB hmod => hrndvd ?_⟩
  have hdvdk : r ∣ n ^ k - 1 := by
    have h1 : 1 ≤ n ^ k := one_le_pow₀ (by omega)
    have h2 : n ^ k % r = 1 % r := by rw [hmod, Nat.mod_eq_of_lt (by omega)]
    exact (Nat.modEq_iff_dvd' h1).mp h2.symm
  exact hdvdk.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hkB⟩))

-- ### Section 4: Spec lemmas for `natPowMod`, `isPerfectPower`, `findR`, `hasSmallDivisor`

/-- Value of a little-endian bit list `bs : List Bool` as a natural number. -/
def ofBitsList : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBitsList bs)

lemma ofBitsList_bits (n : ℕ) : ofBitsList (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBitsList]
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [ofBitsList]
    · have hbits : Nat.bits (Nat.bit b m) = b :: Nat.bits m :=
        Nat.bits_append_bit m b (fun hm => by subst hm; cases b <;> simp_all)
      rw [hbits, ofBitsList, ih]

lemma orderGtLoop_iff (r n : ℕ) :
    ∀ k j : ℕ, orderGtLoop r (n % r) k (n ^ j % r) = true ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ k → n ^ (j + i) % r ≠ 1 := by
  intro k
  induction k with
  | zero =>
    intro j
    simp only [orderGtLoop, true_iff]
    intro i hi1 hi0
    omega
  | succ k ih =>
    intro j
    simp only [orderGtLoop, Bool.and_eq_true, decide_eq_true_eq]
    have hnxt : ((n ^ j % r) * (n % r)) % r = n ^ (j + 1) % r := by
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_succ]
    rw [hnxt, ih (j + 1)]
    constructor
    · rintro ⟨h1, hrest⟩ i hi1 hik
      by_cases hi : i = 1
      · subst hi; exact h1
      · have := hrest (i - 1) (by omega) (by omega)
        rwa [show j + 1 + (i - 1) = j + i by omega] at this
    · intro h
      refine ⟨h 1 (by omega) (by omega), fun i hi1 hik => ?_⟩
      have := h (i + 1) (by omega) (by omega)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this

lemma orderGt_iff {n B r : ℕ} :
    orderGt n B r = true ↔ ∀ k : ℕ, 1 ≤ k → k ≤ B → n ^ k % r ≠ 1 := by
  unfold orderGt
  have h0 := orderGtLoop_iff r n B 0
  simpa using h0

lemma findR_spec {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ findR n ∧ findR n ≤ aksRMax n.size ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ aksB n.size → n ^ k % findR n ≠ 1 := by
  obtain ⟨r₀, hr₀2, hr₀R, hr₀ord⟩ := exists_good_r hn
  unfold findR
  dsimp only
  set L := (List.range (aksRMax n.size + 1)).filter
    (fun r => decide (2 ≤ r) && orderGt n (aksB n.size) r)
  have hmem0 : r₀ ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, orderGt_iff]
    exact ⟨by omega, hr₀2, hr₀ord⟩
  cases hL : L with
  | nil => rw [hL] at hmem0; simp at hmem0
  | cons r rs =>
    simp only [List.headD_cons]
    have hmem : r ∈ L := by rw [hL]; exact List.mem_cons_self
    simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      orderGt_iff] at hmem
    exact ⟨hmem.2.1, Nat.le_of_lt_succ hmem.1, hmem.2.2⟩

lemma natPowCapped_eq (cap a b : ℕ) : natPowCapped cap a b = min (a ^ b) cap := by
  induction b with
  | zero => simp [natPowCapped]
  | succ b ih =>
    simp only [natPowCapped, ih, pow_succ]
    by_cases h : a ^ b ≤ cap
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      cases a with
      | zero => simp
      | succ a' =>
        have h1 : cap ≤ cap * (a' + 1) := Nat.le_mul_of_pos_right cap (Nat.succ_pos a')
        have h2 : cap ≤ (a' + 1) ^ b * (a' + 1) :=
          le_trans (le_of_not_ge h) (Nat.le_mul_of_pos_right _ (Nat.succ_pos a'))
        rw [min_eq_right h1, min_eq_right h2]

lemma hasPowInRange_sound {n b : ℕ} :
    ∀ fuel lo hi, hasPowInRange n b fuel lo hi = true →
      ∃ a : ℕ, lo ≤ a ∧ a ≤ hi ∧ a ^ b = n := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h; simp [hasPowInRange] at h
  | succ fuel ih =>
    intro lo hi h
    unfold hasPowInRange at h
    by_cases h1 : hi < lo
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    set mid := (lo + hi) / 2
    have hv_eq : natPowCapped (n + 1) mid b = n ↔ mid ^ b = n := by
      rw [natPowCapped_eq]; omega
    have hv_lt : natPowCapped (n + 1) mid b < n ↔ mid ^ b < n := by
      rw [natPowCapped_eq]; omega
    by_cases h2 : natPowCapped (n + 1) mid b = n
    · exact ⟨mid, by omega, by omega, hv_eq.mp h2⟩
    rw [if_neg h2] at h
    by_cases h3 : natPowCapped (n + 1) mid b < n
    · rw [if_pos h3] at h
      obtain ⟨a, ha1, ha2, ha3⟩ := ih _ _ h
      exact ⟨a, by omega, ha2, ha3⟩
    rw [if_neg h3] at h
    by_cases h4 : mid = 0
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    obtain ⟨a, ha1, ha2, ha3⟩ := ih _ _ h
    exact ⟨a, ha1, by omega, ha3⟩

/-- Completeness with `hi - lo + 1 < 2 ^ fuel` so base case `fuel = 0` is vacuous! -/
lemma hasPowInRange_complete' {n b : ℕ} :
    ∀ fuel lo hi a : ℕ, hi - lo + 1 < 2 ^ fuel → lo ≤ a → a ≤ hi → a ^ b = n →
      hasPowInRange n b fuel lo hi = true := by
  intro fuel
  induction fuel with
  | zero => intro lo hi a hgap; omega
  | succ fuel ih =>
    intro lo hi a hgap hlo hhi ha
    unfold hasPowInRange
    rw [if_neg (by omega : ¬ hi < lo)]
    set mid := (lo + hi) / 2
    have hv_eq : natPowCapped (n + 1) mid b = n ↔ mid ^ b = n := by
      rw [natPowCapped_eq]; omega
    have hv_lt : natPowCapped (n + 1) mid b < n ↔ mid ^ b < n := by
      rw [natPowCapped_eq]; omega
    by_cases heq : natPowCapped (n + 1) mid b = n
    · rw [if_pos heq]
    · rw [if_neg heq]
      have heq' : mid ^ b ≠ n := fun h => heq (hv_eq.mpr h)
      by_cases hlt : natPowCapped (n + 1) mid b < n
      · rw [if_pos hlt]
        have hlt' : mid ^ b < n := hv_lt.mp hlt
        have ham : mid < a := by
          by_contra hge; push Not at hge
          have : a ^ b ≤ mid ^ b := Nat.pow_le_pow_left hge b
          omega
        exact ih (mid + 1) hi a (by omega) (by omega) hhi ha
      · rw [if_neg hlt]
        have hlt' : ¬ mid ^ b < n := fun h => hlt (hv_lt.mpr h)
        have ham : a < mid := by
          by_contra hle; push Not at hle
          have : mid ^ b ≤ a ^ b := Nat.pow_le_pow_left hle b
          omega
        rw [if_neg (by omega : mid ≠ 0)]
        exact ih lo (mid - 1) a (by omega) hlo (by omega) ha

lemma isPerfectPower_iff {n : ℕ} (hn : 2 ≤ n) :
    isPerfectPower n = true ↔ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = n := by
  unfold isPerfectPower
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, _, hb2, hpow⟩
    obtain ⟨a, _, _, hab⟩ := hasPowInRange_sound _ _ _ hpow
    exact ⟨a, b, hb2, hab⟩
  · rintro ⟨a, b, hb2, hab⟩
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · rw [zero_pow (by omega)] at hab; omega
      · rw [one_pow] at hab; omega
    have hb_le : b ≤ n.size := by
      have h1 : 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
      rw [hab] at h1
      have h2 : n < 2 ^ n.size := Nat.lt_size_self n
      have h3 : 2 ^ b < 2 ^ n.size := h1.trans_lt h2
      have h4 : b < n.size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
      omega
    have ha_le : a ≤ n := by
      calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      _ = n := hab
    have hgap : n - 1 + 1 < 2 ^ (n.size + 2) := by
      have hlt : n < 2 ^ n.size := Nat.lt_size_self n
      have hle : 2 ^ n.size ≤ 2 ^ (n.size + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨b, by omega, hb2, hasPowInRange_complete' (n.size + 2) 1 n a hgap (by omega) ha_le hab⟩

lemma hasSmallDivisor_iff (n bound : ℕ) :
    hasSmallDivisor n bound = true ↔ ∃ d : ℕ, 2 ≤ d ∧ d ≤ bound ∧ d ∣ n := by
  unfold hasSmallDivisor
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨d, hd, h2, hdvd⟩; exact ⟨d, h2, by omega, hdvd⟩
  · rintro ⟨d, h2, hle, hdvd⟩; exact ⟨d, by omega, h2, hdvd⟩

-- ### Section 5: Bridge between `List ℕ` polynomial ops and `R[X] / (X^r - 1)`

section PolyBridge

variable {R : Type*} [CommRing R]

/-- Quotient ring `R[X] / (X^r - 1)` as `AdjoinRoot` or `Ideal.Quotient`. -/
abbrev CycRing (R : Type*) [CommRing R] (r : ℕ) :=
  R[X] ⧸ Ideal.span {(X : R[X]) ^ r - 1}

/-- Map a list of natural coefficients to `CycRing R r`. -/
noncomputable def evalList {R : Type*} [CommRing R] (r : ℕ) (l : List ℕ) : CycRing R r :=
  Ideal.Quotient.mk _ (∑ i ∈ Finset.range l.length, C ((l.getD i 0 : ℕ) : R) * X ^ i)

/-- The canonical image of `X` in `CycRing R r`. -/
noncomputable def Xq (R : Type*) [CommRing R] (r : ℕ) : CycRing R r :=
  Ideal.Quotient.mk _ X

lemma Xq_pow_r (R : Type*) [CommRing R] (r : ℕ) : (Xq R r) ^ r = 1 := by
  have hmem : (X : R[X]) ^ r - 1 ∈ Ideal.span {(X : R[X]) ^ r - 1} :=
    Ideal.subset_span (Set.mem_singleton _)
  have h0 : Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ r - 1}) ((X : R[X]) ^ r - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow, map_one, sub_eq_zero] at h0
  exact h0

lemma Xq_pow_mod (R : Type*) [CommRing R] {r : ℕ} (_hr : 0 < r) (e : ℕ) :
    (Xq R r) ^ e = (Xq R r) ^ (e % r) := by
  conv_lhs => rw [← Nat.div_add_mod e r]
  rw [pow_add, pow_mul, Xq_pow_r, one_pow, one_mul]

/-- Helper: ring homomorphism `CycRing (ZMod n) r →+* A` given `α : A` with `α ^ r = 1`
and `n` killing `A` (specifically `ZMod p` with `p ∣ n`). -/
lemma evalList_cast_mod {n : ℕ} (r : ℕ) (l : List ℕ) :
    evalList (R := ZMod n) r (l.map (· % n)) = evalList (R := ZMod n) r l := by
  unfold evalList
  congr 1
  rw [List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < l.length := Finset.mem_range.mp hi
  have hget : (l.map (· % n)).getD i 0 = l.getD i 0 % n := by
    simp [List.getD_eq_getElem?_getD, hi']
  rw [hget, ZMod.natCast_mod]

lemma evalList_eq_sum {R : Type*} [CommRing R] (r : ℕ) (l : List ℕ) :
    evalList (R := R) r l =
      ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℕ) : CycRing R r) * (Xq R r) ^ i := by
  unfold evalList Xq
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_natCast]
  rfl

private lemma cycRing_natCast_mod (r n a : ℕ) :
    ((a % n : ℕ) : CycRing (ZMod n) r) = (a : CycRing (ZMod n) r) := by
  have h1 : ((a % n : ℕ) : ZMod n) = (a : ZMod n) := ZMod.natCast_mod a n
  have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {(X : (ZMod n)[X]) ^ r - 1}) ∘ C) h1
  change (Ideal.Quotient.mk _ (C ((a % n : ℕ) : ZMod n))) =
    Ideal.Quotient.mk _ (C (a : ZMod n)) at h2
  have h3 : ∀ k : ℕ, Ideal.Quotient.mk (Ideal.span {(X : (ZMod n)[X]) ^ r - 1}) (C (k : ZMod n)) =
      (k : CycRing (ZMod n) r) := fun k => by rw [map_natCast, map_natCast]
  rw [h3, h3] at h2
  exact h2

lemma listAddMod_length (n : ℕ) : ∀ a b : List ℕ, a.length = b.length →
    (listAddMod n a b).length = a.length := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => simp [listAddMod]
    | cons _ _ => simp at h
  | cons _ as ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons _ bs =>
      simp only [listAddMod, List.length_cons] at h ⊢
      rw [ih bs (by omega)]

lemma listAddMod_getD (n : ℕ) : ∀ (a b : List ℕ) (i : ℕ), a.length = b.length → i < a.length →
    (listAddMod n a b).getD i 0 = (a.getD i 0 + b.getD i 0) % n
  | [], [], _, _, hi => by simp at hi
  | x :: xs, y :: ys, 0, _, _ => by simp [listAddMod]
  | x :: xs, y :: ys, i + 1, h, hi => by
    simp only [listAddMod, List.getD_cons_succ]
    exact listAddMod_getD n xs ys i (by simp at h; omega) (by simp at hi; omega)
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h

lemma evalList_listAddMod {n r : ℕ} (a b : List ℕ) (ha : a.length = r) (hb : b.length = r) :
    evalList (R := ZMod n) r (listAddMod n a b) =
      evalList (R := ZMod n) r a + evalList (R := ZMod n) r b := by
  rw [evalList_eq_sum, evalList_eq_sum, evalList_eq_sum,
    listAddMod_length n a b (ha.trans hb.symm), ha, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i < r := Finset.mem_range.mp hi
  rw [listAddMod_getD n a b i (ha.trans hb.symm) (by omega)]
  rw [cycRing_natCast_mod, Nat.cast_add, add_mul]

lemma evalList_listScaleMod {n r : ℕ} (c : ℕ) (l : List ℕ) :
    evalList (R := ZMod n) r (listScaleMod n c l) =
      (c : CycRing (ZMod n) r) * evalList (R := ZMod n) r l := by
  rw [evalList_eq_sum, evalList_eq_sum, Finset.mul_sum]
  unfold listScaleMod
  rw [List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil : i < l.length := Finset.mem_range.mp hi
  have hget : (l.map (fun x => c * x % n)).getD i 0 = c * l.getD i 0 % n := by
    simp [List.getD_eq_getElem?_getD, hil]
  rw [hget, cycRing_natCast_mod, Nat.cast_mul, mul_assoc]

lemma listRotR_length (l : List ℕ) : (listRotR l).length = l.length := by
  unfold listRotR
  cases h : l.reverse with
  | nil =>
    have := List.length_reverse (as := l)
    rw [h] at this; simp at this; omega
  | cons last initRev =>
    have := List.length_reverse (as := l)
    rw [h] at this; simp at this ⊢; omega

lemma evalList_listRotR {n r : ℕ} (l : List ℕ) (hl : l.length = r) :
    evalList (R := ZMod n) r (listRotR l) =
      Xq (ZMod n) r * evalList (R := ZMod n) r l := by
  cases hrev : l.reverse with
  | nil =>
    have hnil : l = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    simp [listRotR, evalList_eq_sum]
  | cons last initRev =>
    have hl_eq : l = initRev.reverse ++ [last] := by
      have h1 := congrArg List.reverse hrev
      rw [List.reverse_reverse, List.reverse_cons] at h1
      exact h1
    have hrot : listRotR l = last :: initRev.reverse := by
      simp [listRotR, hrev]
    have hlen_ir : initRev.reverse.length + 1 = r := by
      rw [← hl, hl_eq]; simp
    rw [evalList_eq_sum, evalList_eq_sum, hrot, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    have hrhs_len : (initRev.reverse ++ [last]).length = initRev.reverse.length + 1 := by simp
    conv_rhs => rw [hl_eq, hrhs_len, Finset.sum_range_succ, mul_add]
    have hlast_get : (initRev.reverse ++ [last]).getD initRev.reverse.length 0 = last := by
      simp [List.getD_eq_getElem?_getD]
    rw [hlast_get]
    have hterm_last :
        Xq (ZMod n) r * ((last : CycRing (ZMod n) r) * Xq (ZMod n) r ^ initRev.reverse.length) =
        (last : CycRing (ZMod n) r) := by
      calc
        Xq (ZMod n) r * ((last : CycRing (ZMod n) r) * Xq (ZMod n) r ^ initRev.reverse.length)
            = (last : CycRing (ZMod n) r) * (Xq (ZMod n) r ^ (initRev.reverse.length + 1)) := by
              rw [pow_succ']; ring
        _ = (last : CycRing (ZMod n) r) * (Xq (ZMod n) r ^ r) := by rw [hlen_ir]
        _ = (last : CycRing (ZMod n) r) := by rw [Xq_pow_r, mul_one]
    rw [hterm_last]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < initRev.reverse.length := Finset.mem_range.mp hi
    have hget : (initRev.reverse ++ [last]).getD i 0 = initRev.reverse.getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
    rw [hget]
    change ((initRev.reverse.getD i 0 : ℕ) : CycRing (ZMod n) r) * Xq (ZMod n) r ^ (i + 1) =
      Xq (ZMod n) r * (((initRev.reverse.getD i 0 : ℕ) : CycRing (ZMod n) r) * Xq (ZMod n) r ^ i)
    rw [pow_succ']
    ring

lemma polyMulModAux_length (n r : ℕ) :
    ∀ (bs acc cur : List ℕ), acc.length = r → cur.length = r →
      (polyMulModAux n acc cur bs).length = r
  | [], acc, _, hacc, _ => hacc
  | b :: bs, acc, cur, hacc, hcur => by
    simp only [polyMulModAux]
    refine polyMulModAux_length n r bs _ _ ?_ (by rw [listRotR_length, hcur])
    rw [listAddMod_length n acc (listScaleMod n b cur) (by simp [listScaleMod, hacc, hcur]), hacc]

lemma evalList_polyMulModAux {n r : ℕ} :
    ∀ (bs acc cur : List ℕ), acc.length = r → cur.length = r →
      evalList (R := ZMod n) r (polyMulModAux n acc cur bs) =
        evalList (R := ZMod n) r acc +
        evalList (R := ZMod n) r bs * evalList (R := ZMod n) r cur
  | [], acc, cur, _, _ => by
    simp [polyMulModAux, evalList_eq_sum]
  | b :: bs, acc, cur, hacc, hcur => by
    simp only [polyMulModAux]
    have hlen1 : (listAddMod n acc (listScaleMod n b cur)).length = r := by
      rw [listAddMod_length n acc (listScaleMod n b cur) (by simp [listScaleMod, hacc, hcur]), hacc]
    have hlen2 : (listRotR cur).length = r := by rw [listRotR_length, hcur]
    rw [evalList_polyMulModAux bs _ _ hlen1 hlen2,
      evalList_listAddMod _ _ hacc (by simp [listScaleMod, hcur]),
      evalList_listScaleMod, evalList_listRotR _ hcur]
    have hcons : evalList (R := ZMod n) r (b :: bs) =
        (b : CycRing (ZMod n) r) + Xq (ZMod n) r * evalList (R := ZMod n) r bs := by
      rw [evalList_eq_sum, evalList_eq_sum, List.length_cons, Finset.sum_range_succ',
        Finset.mul_sum, add_comm]
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [hcons]
    ring

lemma polyMulMod_length (r n : ℕ) (p q : List ℕ) (hp : p.length = r) :
    (polyMulMod r n p q).length = r :=
  polyMulModAux_length n r q (List.replicate r 0) p (List.length_replicate) hp

lemma evalList_polyMulMod {n r : ℕ} (p q : List ℕ) (hp : p.length = r) :
    evalList (R := ZMod n) r (polyMulMod r n p q) =
      evalList (R := ZMod n) r p * evalList (R := ZMod n) r q := by
  unfold polyMulMod
  rw [evalList_polyMulModAux q (List.replicate r 0) p List.length_replicate hp]
  have hzero : evalList (R := ZMod n) r (List.replicate r 0) = 0 := by
    rw [evalList_eq_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hir : i < r := by simpa using hi
    have : (List.replicate r 0).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hir]
    rw [this]; simp
  rw [hzero, zero_add, mul_comm]

lemma polyOne_length (r n : ℕ) : (polyOne r n).length = r := by
  cases r <;> simp [polyOne]

lemma evalList_polyOne {r n : ℕ} (hr : 1 ≤ r) :
    evalList (R := ZMod n) r (polyOne r n) = 1 := by
  cases r with
  | zero => omega
  | succ r' =>
    rw [evalList_eq_sum]
    simp only [polyOne, List.length_cons, List.length_replicate, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    have hrest : ∑ i ∈ Finset.range r',
        (((List.replicate r' 0).getD i 0 : ℕ) : CycRing (ZMod n) (r' + 1)) *
          Xq (ZMod n) (r' + 1) ^ (i + 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < r' := Finset.mem_range.mp hi
      have : (List.replicate r' 0).getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hi']
      rw [this]; simp
    rw [hrest, zero_add, cycRing_natCast_mod, Nat.cast_one]

lemma polyPowBits_length (r n : ℕ) (base : List ℕ) (hb : base.length = r) :
    ∀ bs : List Bool, (polyPowBits r n base bs).length = r
  | [] => polyOne_length r n
  | b :: bs => by
    simp only [polyPowBits]
    have ih := polyPowBits_length r n base hb bs
    have hsq : (polyMulMod r n (polyPowBits r n base bs) (polyPowBits r n base bs)).length = r :=
      polyMulMod_length r n _ _ ih
    cases b
    · simpa using hsq
    · simpa using polyMulMod_length r n _ _ hsq

lemma evalList_polyPowBits {r n : ℕ} (hr : 1 ≤ r) (base : List ℕ) (hb : base.length = r) :
    ∀ bs : List Bool,
      evalList (R := ZMod n) r (polyPowBits r n base bs) =
        (evalList (R := ZMod n) r base) ^ ofBitsList bs := by
  intro bs
  induction bs with
  | nil => simp [polyPowBits, ofBitsList, evalList_polyOne hr]
  | cons b bs ih =>
    have hlen := polyPowBits_length r n base hb bs
    have hsq_len : (polyMulMod r n (polyPowBits r n base bs) (polyPowBits r n base bs)).length = r :=
      polyMulMod_length r n _ _ hlen
    simp only [polyPowBits, ofBitsList]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbit : Nat.bit false (ofBitsList bs) = ofBitsList bs + ofBitsList bs := by
        simp [Nat.bit]; omega
      rw [hbit, evalList_polyMulMod _ _ hlen, ih, ← pow_add]
    · simp only [↓reduceIte]
      have hbit : Nat.bit true (ofBitsList bs) = ofBitsList bs + ofBitsList bs + 1 := by
        simp [Nat.bit]; omega
      rw [hbit, evalList_polyMulMod _ _ hsq_len, evalList_polyMulMod _ _ hlen, ih,
        ← pow_add, pow_succ]

lemma polyPowMod_length (r n : ℕ) (base : List ℕ) (hb : base.length = r) (e : ℕ) :
    (polyPowMod r n base e).length = r :=
  polyPowBits_length r n base hb (Nat.bits e)

lemma evalList_polyPowMod {r n : ℕ} (hr : 1 ≤ r) (base : List ℕ) (hb : base.length = r) (e : ℕ) :
    evalList (R := ZMod n) r (polyPowMod r n base e) =
      (evalList (R := ZMod n) r base) ^ e := by
  unfold polyPowMod
  rw [evalList_polyPowBits hr base hb, ofBitsList_bits]

lemma polyXAdd_length (r n a : ℕ) : (polyXAdd r n a).length = r := by
  rcases r with _ | _ | r' <;> simp [polyXAdd]

lemma evalList_polyXAdd {r n a : ℕ} (hr : 2 ≤ r) :
    evalList (R := ZMod n) r (polyXAdd r n a) = Xq (ZMod n) r + (a : CycRing (ZMod n) r) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  rw [evalList_eq_sum]
  simp only [polyXAdd, List.length_cons, List.length_replicate,
    Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
  have hrest : ∑ i ∈ Finset.range r',
      (((List.replicate r' 0).getD i 0 : ℕ) : CycRing (ZMod n) (r' + 2)) *
        Xq (ZMod n) (r' + 2) ^ (i + 1 + 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < r' := Finset.mem_range.mp hi
    have : (List.replicate r' 0).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [this]; simp
  have h1_eq : ((1 % n : ℕ) : CycRing (ZMod n) (r' + 2)) = 1 := by
    rw [cycRing_natCast_mod, Nat.cast_one]
  have ha_eq : ((a % n : ℕ) : CycRing (ZMod n) (r' + 2)) = (a : CycRing (ZMod n) (r' + 2)) :=
    cycRing_natCast_mod (r' + 2) n a
  rw [hrest, zero_add, h1_eq, ha_eq, one_mul]
  simp

lemma evalList_polyXPowAdd {r n a e : ℕ} (hr : 1 ≤ r) :
    evalList (R := ZMod n) r (polyXPowAdd r n a e) =
      (Xq (ZMod n) r) ^ e + (a : CycRing (ZMod n) r) := by
  rw [Xq_pow_mod (ZMod n) (by omega) e, evalList_eq_sum]
  unfold polyXPowAdd
  rw [List.length_map, List.length_range]
  have hterm :
      (∑ i ∈ Finset.range r,
        ((((List.range r).map (fun i =>
          ((if i = 0 then a else 0) + (if i = e % r then 1 else 0)) % n)).getD i 0 : ℕ) :
            CycRing (ZMod n) r) * Xq (ZMod n) r ^ i) =
      (∑ i ∈ Finset.range r,
        ((if i = 0 then (a : CycRing (ZMod n) r) else 0) * Xq (ZMod n) r ^ i)) +
      (∑ i ∈ Finset.range r,
        ((if i = e % r then (1 : CycRing (ZMod n) r) else 0) * Xq (ZMod n) r ^ i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    have hget : ((List.range r).map (fun j =>
        ((if j = 0 then a else 0) + (if j = e % r then 1 else 0)) % n)).getD i 0 =
        ((if i = 0 then a else 0) + (if i = e % r then 1 else 0)) % n := by
      simp [List.getD_eq_getElem?_getD, hir]
    rw [hget, cycRing_natCast_mod, Nat.cast_add]
    have hmod :
        (((if i = 0 then a else 0 : ℕ) : CycRing (ZMod n) r) +
         ((if i = e % r then 1 else 0 : ℕ) : CycRing (ZMod n) r)) =
        (if i = 0 then (a : CycRing (ZMod n) r) else 0) +
        (if i = e % r then (1 : CycRing (ZMod n) r) else 0) := by
      split_ifs <;> simp
    rw [hmod, add_mul]
  rw [hterm]
  have h0 : ∑ i ∈ Finset.range r, (if i = 0 then (a : CycRing (ZMod n) r) else 0) *
      Xq (ZMod n) r ^ i = (a : CycRing (ZMod n) r) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hk : ∑ i ∈ Finset.range r, (if i = e % r then (1 : CycRing (ZMod n) r) else 0) *
      Xq (ZMod n) r ^ i = Xq (ZMod n) r ^ (e % r) := by
    rw [Finset.sum_eq_single (e % r)]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.mod_lt e (by omega))) h
  rw [h0, hk, add_comm]

/-- Canonical entrywise bound `< n` for all lists produced by `polyPowMod` and `polyXPowAdd`. -/
lemma listAddMod_lt {n : ℕ} (hn : 0 < n) :
    ∀ a b : List ℕ, ∀ x ∈ listAddMod n a b, x < n
  | [], [], _, hx => by simp [listAddMod] at hx
  | a :: as, b :: bs, x, hx => by
    simp only [listAddMod, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hn
    · exact listAddMod_lt hn as bs x hx
  | a :: as, [], x, hx => by
    simp only [listAddMod, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hn
    · exact listAddMod_lt hn as [] x hx
  | [], b :: bs, x, hx => by
    simp only [listAddMod, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hn
    · exact listAddMod_lt hn [] bs x hx

lemma polyMulModAux_lt {n : ℕ} (hn : 0 < n) :
    ∀ (bs acc cur : List ℕ), (∀ x ∈ acc, x < n) →
      ∀ x ∈ polyMulModAux n acc cur bs, x < n
  | [], _, _, hacc, x, hx => hacc x hx
  | _ :: bs, _, _, _, x, hx =>
    polyMulModAux_lt hn bs _ _ (listAddMod_lt hn _ _) x hx

lemma polyMulMod_lt {r n : ℕ} (hn : 0 < n) (p q : List ℕ) :
    ∀ x ∈ polyMulMod r n p q, x < n :=
  polyMulModAux_lt hn q (List.replicate r 0) p (fun x hx => by
    rw [List.mem_replicate] at hx; omega)

lemma polyOne_lt {r n : ℕ} (hn : 0 < n) : ∀ x ∈ polyOne r n, x < n := by
  cases r with
  | zero => intro x hx; simp [polyOne] at hx
  | succ r' =>
    intro x hx
    simp only [polyOne, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩
    · exact Nat.mod_lt _ hn
    · exact hn

lemma polyPowBits_lt {r n : ℕ} (hn : 0 < n) (base : List ℕ) :
    ∀ bs : List Bool, ∀ x ∈ polyPowBits r n base bs, x < n
  | [] => polyOne_lt hn
  | b :: bs => by
    simp only [polyPowBits]
    cases b
    · simpa using polyMulMod_lt hn _ _
    · simpa using polyMulMod_lt hn _ _

lemma polyXPowAdd_lt {r n a e : ℕ} (hn : 0 < n) :
    ∀ x ∈ polyXPowAdd r n a e, x < n := by
  intro x hx
  unfold polyXPowAdd at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨_, _, rfl⟩
  exact Nat.mod_lt _ hn

/-- Injectivity of `evalList` on length-`r` lists with entries `< n`:
if two polynomials of degree `< r` over `ZMod n` are equal in `CycRing (ZMod n) r`,
then they are equal as polynomials (since `X^r - 1` is monic of degree `r`),
hence their coefficient lists agree! -/
lemma evalList_eq_iff_list_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {p q : List ℕ} (hp : p.length = r) (hq : q.length = r)
    (hp_lt : ∀ x ∈ p, x < n) (hq_lt : ∀ x ∈ q, x < n) :
    evalList (R := ZMod n) r p = evalList (R := ZMod n) r q ↔ p = q := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  constructor
  · intro heq
    let P : (ZMod n)[X] := ∑ i ∈ Finset.range r, C ((p.getD i 0 : ℕ) : ZMod n) * X ^ i
    let Q : (ZMod n)[X] := ∑ i ∈ Finset.range r, C ((q.getD i 0 : ℕ) : ZMod n) * X ^ i
    have hmk : Ideal.Quotient.mk (Ideal.span {(X : (ZMod n)[X]) ^ r - 1}) (P - Q) = 0 := by
      rw [map_sub, sub_eq_zero]
      have hp' : Ideal.Quotient.mk (Ideal.span {(X : (ZMod n)[X]) ^ r - 1}) P =
          evalList (R := ZMod n) r p := by simp [P, evalList, hp]
      have hq' : Ideal.Quotient.mk (Ideal.span {(X : (ZMod n)[X]) ^ r - 1}) Q =
          evalList (R := ZMod n) r q := by simp [Q, evalList, hq]
      rw [hp', hq', heq]
    have hdvd : (X : (ZMod n)[X]) ^ r - 1 ∣ P - Q :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    have hmon : ((X : (ZMod n)[X]) ^ r - 1).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hdeg_Xr : ((X : (ZMod n)[X]) ^ r - 1).natDegree = r :=
      Polynomial.natDegree_X_pow_sub_C
    have hP_coeff : ∀ i, P.coeff i = if i < r then ((p.getD i 0 : ℕ) : ZMod n) else 0 := by
      intro i
      simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases hi : i < r
      · rw [if_pos hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        have : i ≠ j := by omega
        simp [this]
    have hQ_coeff : ∀ i, Q.coeff i = if i < r then ((q.getD i 0 : ℕ) : ZMod n) else 0 := by
      intro i
      simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases hi : i < r
      · rw [if_pos hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        have : i ≠ j := by omega
        simp [this]
    have hPQ0 : P - Q = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := hdvd
      have hkne : k ≠ 0 := by rintro rfl; simp at hk; exact hne hk
      have hdeg_le : r ≤ (P - Q).natDegree := by
        rw [hk, hmon.natDegree_mul' hkne, hdeg_Xr]
        omega
      have hdeg_lt : (P - Q).natDegree < r := by
        have hle : ∀ i, r ≤ i → (P - Q).coeff i = 0 := by
          intro i hi
          rw [coeff_sub, hP_coeff, hQ_coeff, if_neg (by omega), if_neg (by omega), sub_zero]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
        by_contra hge; push Not at hge
        exact hlc (hle _ hge)
      omega
    have hPQ : P = Q := sub_eq_zero.mp hPQ0
    refine List.ext_getElem (hp.trans hq.symm) fun i hi1 hi2 => ?_
    have hir : i < r := by omega
    have hc := congrArg (fun f : (ZMod n)[X] => f.coeff i) hPQ
    rw [hP_coeff, hQ_coeff, if_pos hir, if_pos hir] at hc
    have hgp : p.getD i 0 = p[i] := by simp [List.getD_eq_getElem?_getD, hi1]
    have hgq : q.getD i 0 = q[i] := by simp [List.getD_eq_getElem?_getD, hi2]
    rw [hgp, hgq] at hc
    have : NeZero n := ⟨by omega⟩
    have h1 : p[i] < n := hp_lt p[i] (List.getElem_mem hi1)
    have h2 : q[i] < n := hq_lt q[i] (List.getElem_mem hi2)
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact hval
  · intro h; subst h; rfl

end PolyBridge

-- ### Section 6: Soundness for primes (`n.Prime → aksCheck n = true`)

lemma aksCheck_of_prime {n : ℕ} (hp : n.Prime) : aksCheck n = true := by
  have : Fact n.Prime := ⟨hp⟩
  have hn2 : 2 ≤ n := hp.two_le
  unfold aksCheck
  rw [if_neg (by omega : ¬ n < 2)]
  have hnotpp : isPerfectPower n = false := by
    cases h : isPerfectPower n with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a, b, hb2, hab⟩ := (isPerfectPower_iff hn2).mp h
      have hba : a ∣ n := hab ▸ dvd_pow_self a (by omega)
      rcases hp.eq_one_or_self_of_dvd a hba with ha1 | han
      · rw [ha1, one_pow] at hab; omega
      · rw [han] at hab
        have : n ^ 1 < n ^ b := Nat.pow_lt_pow_right hp.one_lt (by omega)
        rw [pow_one, hab] at this; omega
  rw [hnotpp]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hr2, _, _⟩ := findR_spec hn2
  set r := findR n
  rw [if_neg (by omega : ¬ r < 2)]
  have hnodiv : hasSmallDivisor n (min r (n - 1)) = false := by
    cases h : hasSmallDivisor n (min r (n - 1)) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨d, hd2, hdle, hdn⟩ := (hasSmallDivisor_iff _ _).mp h
      rcases hp.eq_one_or_self_of_dvd d hdn with rfl | rfl <;> omega
  rw [hnodiv]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hnr : n ≤ r
  · rw [if_pos hnr]
  · rw [if_neg hnr]
    unfold aksPolyLoop
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro i _
    set a := i + 1
    rw [← evalList_eq_iff_list_eq (by omega : 1 ≤ r) hn2
      (polyPowMod_length r n _ (polyXAdd_length r n a) n)
      (by simp [polyXPowAdd])
      (polyPowBits_lt (by omega) _ _)
      (polyXPowAdd_lt (by omega))]
    rw [evalList_polyPowMod (by omega) _ (polyXAdd_length r n a),
      evalList_polyXAdd hr2, evalList_polyXPowAdd (by omega)]
    have hpoly : ((X : (ZMod n)[X]) + C (a : ZMod n)) ^ n = (X : (ZMod n)[X]) ^ n + C (a : ZMod n) := by
      rw [add_pow_char, ← map_pow, ZMod.pow_card]
    have hq := congrArg (Ideal.Quotient.mk (Ideal.span {(X : (ZMod n)[X]) ^ r - 1})) hpoly
    simpa [Xq, map_pow, map_add, map_natCast] using hq

-- ### Section 7: Completeness for composites (`aksCheck n = true → n.Prime`)

/-- If `n` is not a prime power and `p ∣ n` is prime, then `(i, j) ↦ p^i * n^j` is injective. -/
private lemma pow_mul_pow_inj {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hnotpp : ∀ a b : ℕ, 2 ≤ b → a ^ b ≠ n) (hne : p ≠ n) :
    Function.Injective (fun ij : ℕ × ℕ => p ^ ij.1 * n ^ ij.2) := by
  -- Since n is not a power of p, there exists a prime q ≠ p dividing n!
  have hq_ex : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ n := by
    by_contra hall
    push Not at hall
    have hpf : ∀ q ∈ n.primeFactors, q = p := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqn := Nat.dvd_of_mem_primeFactors hq
      by_contra hne'
      exact hall q hqp hne' hqn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hall 3 (by decide) (by rintro rfl; exact hall 2 (by decide) (by decide) (dvd_zero 2))
        (dvd_zero 3)
    have hn_eq : n = p ^ n.factorization p := by
      have hprod := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod] at hprod
      have hsupp : n.factorization.support = {p} := by
        ext q
        rw [Nat.support_factorization, Finset.mem_singleton]
        constructor
        · exact hpf q
        · rintro rfl; exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
      rw [hsupp, Finset.prod_singleton] at hprod
      exact hprod.symm
    have he0 : n.factorization p ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hn_eq
      have := Nat.le_of_dvd (by omega) hpn; have := hp.two_le; omega
    have he1 : n.factorization p ≠ 1 := by
      intro h1; rw [h1, pow_one] at hn_eq; exact hne hn_eq.symm
    exact hnotpp p (n.factorization p) (by omega) hn_eq.symm
  obtain ⟨q, hq, hqp, hqn⟩ := hq_ex
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hnotpp 0 2 (by decide) (by simp)
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  have hpf_q : p.factorization q = 0 := by
    rw [hp.factorization, Finsupp.single_eq_of_ne hqp]
  have hvp_q : (p ^ i₁ * n ^ j₁).factorization q = j₁ * n.factorization q := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hn0),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      hpf_q, mul_zero, zero_add]
  have hvp_q2 : (p ^ i₂ * n ^ j₂).factorization q = j₂ * n.factorization q := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hn0),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      hpf_q, mul_zero, zero_add]
  have hfq_pos : 0 < n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩))
  have hj : j₁ = j₂ := by
    have h := congrArg (fun x => x.factorization q) heq
    rw [hvp_q, hvp_q2] at h
    exact Nat.eq_of_mul_eq_mul_right hfq_pos h
  subst hj
  have hi_pow : p ^ i₁ = p ^ i₂ :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hn0) j₁) heq
  have hi : i₁ = i₂ := Nat.pow_right_injective hp.two_le hi_pow
  exact Prod.ext hi rfl

/-- Abstract AKS contradiction in a field `F` with a primitive `r`-th root of unity `ζ`.
Extracted into its own lemma so Lean's elaborator stays fast and clean! -/
private lemma aks_field_contradiction
    {n r p : ℕ} {F : Type*} [Field F] [NeZero r]
    (hr2 : 2 ≤ r) (hp : p.Prime) (hpn : p ∣ n) (hp_ne_n : p ≠ n) (hp_lt_n : p < n)
    (hr_lt_p : r < p) (hcop_pr : Nat.Coprime p r) (hcop_nr : Nat.Coprime n r)
    (hnotpp : ∀ a b : ℕ, 2 ≤ b → a ^ b ≠ n)
    (hrord : ∀ k : ℕ, 1 ≤ k → k ≤ aksB n.size → n ^ k % r ≠ 1)
    (ζ : F) (hζ_prim : IsPrimitiveRoot ζ r)
    (hfactor_pow : ∀ (a : ℕ), 1 ≤ a → a ≤ r → ∀ i j : ℕ,
      (ζ + (a : F)) ^ (p ^ i * n ^ j) = ζ ^ (p ^ i * n ^ j) + (a : F))
    (hinj_cast : ∀ a b : ℕ, a < p → b < p → (a : F) = (b : F) → a = b) : False := by
  classical
  -- Subgroup Gr ≤ (ZMod r)ˣ generated by {p, n} mod r!
  let np : (ZMod r)ˣ := ZMod.unitOfCoprime p hcop_pr
  let nn : (ZMod r)ˣ := ZMod.unitOfCoprime n hcop_nr
  let Gr : Subgroup (ZMod r)ˣ := Subgroup.closure {np, nn}
  let t : ℕ := Fintype.card Gr
  have ht_le_r : t < r := by
    have h1 : t ≤ Fintype.card (ZMod r)ˣ := Fintype.card_subtype_le _
    rw [ZMod.card_units_eq_totient] at h1
    exact lt_of_le_of_lt h1 (Nat.totient_lt r (by omega))
  have hB_lt_t : aksB n.size < t := by
    have hnn_mem : nn ∈ Gr := Subgroup.subset_closure (by simp)
    let nnG : Gr := ⟨nn, hnn_mem⟩
    have hord_dvd : orderOf nnG ∣ t := orderOf_dvd_card (x := nnG)
    have hord_eq : orderOf nnG = orderOf nn := by simp [nnG]
    have hord_pos : 0 < orderOf nn := orderOf_pos nn
    have ht_pos : 0 < t := Fintype.card_pos
    have hord_le_t : orderOf nn ≤ t := Nat.le_of_dvd ht_pos (hord_eq ▸ hord_dvd)
    by_contra hle; push Not at hle
    have hord_le_B : orderOf nn ≤ aksB n.size := hord_le_t.trans hle
    have hpow1 : nn ^ (orderOf nn) = 1 := pow_orderOf_eq_one nn
    have hval : ((n ^ orderOf nn : ℕ) : ZMod r) = 1 := by
      have h := congrArg Units.val hpow1
      simp only [Units.val_pow_eq_pow_val, Units.val_one, nn, ZMod.coe_unitOfCoprime] at h
      exact_mod_cast h
    have hmod1 : n ^ orderOf nn % r = 1 := by
      have hv := congrArg ZMod.val hval
      have : Fact (1 < r) := ⟨by omega⟩
      rw [ZMod.val_natCast, ZMod.val_one] at hv
      exact hv
    exact hrord (orderOf nn) hord_pos hord_le_B hmod1
  have hGr_gen : ∀ g ∈ Gr, ∃ i j : ℕ, np ^ i * nn ^ j = g := by
    intro g hg
    refine Subgroup.closure_induction (p := fun x _ => ∃ i j : ℕ, np ^ i * nn ^ j = x)
      ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro x y _ _ ⟨i₁, j₁, rfl⟩ ⟨i₂, j₂, rfl⟩
      exact ⟨i₁ + i₂, j₁ + j₂, by rw [pow_add, pow_add]; ac_rfl⟩
    · rintro x _ ⟨i, j, rfl⟩
      have hfin : 0 < orderOf np ∧ 0 < orderOf nn := ⟨orderOf_pos np, orderOf_pos nn⟩
      let a := (orderOf np - i % orderOf np) % orderOf np
      let b := (orderOf nn - j % orderOf nn) % orderOf nn
      refine ⟨a, b, ?_⟩
      have h1 : np ^ a * np ^ i = 1 := by
        rw [← pow_add]
        have hd : orderOf np ∣ a + i := by
          have hmod : (a + i) % orderOf np = 0 := by
            have hlt := Nat.mod_lt i hfin.1
            dsimp only [a]
            rw [Nat.add_mod, Nat.mod_mod]
            by_cases h0 : i % orderOf np = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : orderOf np - i % orderOf np < orderOf np),
                show orderOf np - i % orderOf np + i % orderOf np = orderOf np by omega,
                Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero hmod
        exact orderOf_dvd_iff_pow_eq_one.mp hd
      have h2 : nn ^ b * nn ^ j = 1 := by
        rw [← pow_add]
        have hd : orderOf nn ∣ b + j := by
          have hmod : (b + j) % orderOf nn = 0 := by
            have hlt := Nat.mod_lt j hfin.2
            dsimp only [b]
            rw [Nat.add_mod, Nat.mod_mod]
            by_cases h0 : j % orderOf nn = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : orderOf nn - j % orderOf nn < orderOf nn),
                show orderOf nn - j % orderOf nn + j % orderOf nn = orderOf nn by omega,
                Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero hmod
        exact orderOf_dvd_iff_pow_eq_one.mp hd
      apply eq_inv_of_mul_eq_one_left
      calc (np ^ a * nn ^ b) * (np ^ i * nn ^ j)
          = (np ^ a * np ^ i) * (nn ^ b * nn ^ j) := by ac_rfl
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := one_mul 1
  have hζ_pow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % r) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m r]
    rw [pow_add, pow_mul, hζ_prim.pow_eq_one, one_pow, one_mul]
  let S_idx : Finset ℕ := Finset.Icc 1 (t - 1)
  let evalSub : Finset ℕ → F := fun A => ∏ a ∈ A, (ζ + (a : F))
  let polySub : Finset ℕ → F[X] := fun A => ∏ a ∈ A, (X + Polynomial.C (a : F))
  have hinj : Set.InjOn evalSub (S_idx.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq
    have hAsub : A ⊆ S_idx := Finset.mem_powerset.mp hA
    have hBsub : B ⊆ S_idx := Finset.mem_powerset.mp hB
    have heval_I : ∀ i j : ℕ,
        (polySub A).eval (ζ ^ (p ^ i * n ^ j)) = (polySub B).eval (ζ ^ (p ^ i * n ^ j)) := by
      intro i j
      have h1 : ∀ D ⊆ S_idx, (polySub D).eval (ζ ^ (p ^ i * n ^ j)) = (evalSub D) ^ (p ^ i * n ^ j) := by
        intro D hD
        dsimp only [polySub, evalSub]
        rw [Polynomial.eval_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun a ha => ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        have haS := Finset.mem_Icc.mp (hD ha)
        exact (hfactor_pow a haS.1 (by omega) i j).symm
      rw [h1 A hAsub, h1 B hBsub, heq]
    let rootOf : Gr → F := fun g => ζ ^ (g.1.1.val)
    have hrootOf_inj : Function.Injective rootOf := by
      intro g₁ g₂ hg
      have hmod := hζ_prim.pow_inj (ZMod.val_lt g₁.1.1) (ZMod.val_lt g₂.1.1) hg
      exact Subtype.ext (Units.ext (ZMod.val_injective r hmod))
    have hroot_mem : ∀ g : Gr, (polySub A - polySub B).eval (rootOf g) = 0 := by
      intro g
      obtain ⟨i, j, hij⟩ := hGr_gen g.1 g.2
      have hmod_eq : (p ^ i * n ^ j) % r = g.1.1.val := by
        have hcast : ((p ^ i * n ^ j : ℕ) : ZMod r) = g.1.1 := by
          have h := congrArg Units.val hij
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, np, nn,
            ZMod.coe_unitOfCoprime] at h
          exact_mod_cast h
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast] at hv
      have hζeq : rootOf g = ζ ^ (p ^ i * n ^ j) := by
        dsimp only [rootOf]
        rw [hζ_pow_mod (p ^ i * n ^ j), hmod_eq]
      rw [Polynomial.eval_sub, hζeq, heval_I i j, sub_self]
    have hdeg_le : ∀ D ⊆ S_idx, (polySub D).natDegree ≤ t - 1 := by
      intro D hD
      have h1 : (polySub D).natDegree ≤ ∑ a ∈ D, (X + Polynomial.C (a : F)).natDegree :=
        Polynomial.natDegree_prod_le D _
      have h2 : ∀ a ∈ D, (X + Polynomial.C (a : F)).natDegree = 1 := fun a _ =>
        Polynomial.natDegree_X_add_C (a : F)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one] at h1
      have h3 : D.card ≤ S_idx.card := Finset.card_le_card hD
      have h4 : S_idx.card = t - 1 := by simp [S_idx]
      omega
    have hpoly_eq : polySub A = polySub B := by
      by_contra hne
      have hsub_ne : polySub A - polySub B ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_sub : (polySub A - polySub B).natDegree ≤ t - 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_le A hAsub) (hdeg_le B hBsub))
      let rootsFin : Finset F := Finset.univ.image rootOf
      have hcard_roots : rootsFin.card = t := by
        rw [Finset.card_image_of_injective _ hrootOf_inj, Finset.card_univ]
      have hsub_roots : rootsFin ⊆ (polySub A - polySub B).roots.toFinset := by
        intro x hx
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot]
        exact hroot_mem g
      have hle1 : t ≤ (polySub A - polySub B).roots.toFinset.card :=
        hcard_roots ▸ Finset.card_le_card hsub_roots
      have hle2 : (polySub A - polySub B).roots.toFinset.card ≤ (polySub A - polySub B).roots.card :=
        Multiset.toFinset_card_le _
      have hle3 : (polySub A - polySub B).roots.card ≤ (polySub A - polySub B).natDegree :=
        Polynomial.card_roots' _
      have ht_pos : 0 < t := Fintype.card_pos
      omega
    ext a
    constructor <;> intro ha
    · have h0 : (polySub B).eval (-(a : F)) = 0 := by
        rw [← hpoly_eq]; dsimp only [polySub]; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero ha (by simp)
      dsimp only [polySub] at h0
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨b, hb, hba⟩ := h0
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hba
      have hab_F : (a : F) = (b : F) := by linear_combination -hba
      have haS := Finset.mem_Icc.mp (hAsub ha)
      have hbS := Finset.mem_Icc.mp (hBsub hb)
      exact (hinj_cast a b (by omega) (by omega) hab_F) ▸ hb
    · have h0 : (polySub A).eval (-(a : F)) = 0 := by
        rw [hpoly_eq]; dsimp only [polySub]; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero ha (by simp)
      dsimp only [polySub] at h0
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨b, hb, hba⟩ := h0
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hba
      have hab_F : (a : F) = (b : F) := by linear_combination -hba
      have haS := Finset.mem_Icc.mp (hBsub ha)
      have hbS := Finset.mem_Icc.mp (hAsub hb)
      exact (hinj_cast a b (by omega) (by omega) hab_F) ▸ hb
  let Img : Finset F := S_idx.powerset.image evalSub
  have hImg_card : Img.card = 2 ^ (t - 1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset]
    simp [S_idx]
  -- Pigeonhole on `Fin (u + 1) × Fin (u + 1)` (`u = Nat.sqrt t`) using `Fintype.exists_ne_map_eq_of_card_lt`!
  let u : ℕ := Nat.sqrt t
  have hu_sq_gt : t < Fintype.card (Fin (u + 1) × Fin (u + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := Nat.lt_succ_sqrt t
    nlinarith
  let toGr : Fin (u + 1) × Fin (u + 1) → Gr := fun ij =>
    ⟨np ^ ij.1.val * nn ^ ij.2.val,
      Subgroup.mul_mem Gr
        (Subgroup.pow_mem Gr (Subgroup.subset_closure (by simp)) _)
        (Subgroup.pow_mem Gr (Subgroup.subset_closure (by simp)) _)⟩
  obtain ⟨ij₁, ij₂, hne_ij, heq_g⟩ := Fintype.exists_ne_map_eq_of_card_lt toGr hu_sq_gt
  have hne_nat : (ij₁.1.val, ij₁.2.val) ≠ (ij₂.1.val, ij₂.2.val) := by
    intro h
    apply hne_ij
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hm_ne : p ^ ij₁.1.val * n ^ ij₁.2.val ≠ p ^ ij₂.1.val * n ^ ij₂.2.val :=
    fun h => hne_nat (pow_mul_pow_inj hp hpn hnotpp hp_ne_n h)
  have hm_mod : (p ^ ij₁.1.val * n ^ ij₁.2.val) % r = (p ^ ij₂.1.val * n ^ ij₂.2.val) % r := by
    have hval := congrArg (fun g : Gr => g.1.1) heq_g
    simp only [toGr, Units.val_mul, Units.val_pow_eq_pow_val, np, nn,
      ZMod.coe_unitOfCoprime] at hval
    have hcast : ((p ^ ij₁.1.val * n ^ ij₁.2.val : ℕ) : ZMod r) =
        ((p ^ ij₂.1.val * n ^ ij₂.2.val : ℕ) : ZMod r) := by exact_mod_cast hval
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have hx_pow : ∀ x ∈ Img, x ^ (p ^ ij₁.1.val * n ^ ij₁.2.val) = x ^ (p ^ ij₂.1.val * n ^ ij₂.2.val) := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    have hAsub := Finset.mem_powerset.mp hA
    have h1 : (evalSub A) ^ (p ^ ij₁.1.val * n ^ ij₁.2.val) =
        (polySub A).eval (ζ ^ (p ^ ij₁.1.val * n ^ ij₁.2.val)) := by
      dsimp only [evalSub, polySub]
      rw [Polynomial.eval_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a ha => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have haS := Finset.mem_Icc.mp (hAsub ha)
      exact hfactor_pow a haS.1 (by omega) ij₁.1.val ij₁.2.val
    have h2 : (evalSub A) ^ (p ^ ij₂.1.val * n ^ ij₂.2.val) =
        (polySub A).eval (ζ ^ (p ^ ij₂.1.val * n ^ ij₂.2.val)) := by
      dsimp only [evalSub, polySub]
      rw [Polynomial.eval_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a ha => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have haS := Finset.mem_Icc.mp (hAsub ha)
      exact hfactor_pow a haS.1 (by omega) ij₂.1.val ij₂.2.val
    rw [h1, h2]
    have hζeq : ζ ^ (p ^ ij₁.1.val * n ^ ij₁.2.val) = ζ ^ (p ^ ij₂.1.val * n ^ ij₂.2.val) := by
      rw [hζ_pow_mod (p ^ ij₁.1.val * n ^ ij₁.2.val), hm_mod, ← hζ_pow_mod]
    rw [hζeq]
  have hle1 : p ^ ij₁.1.val * n ^ ij₁.2.val ≤ n ^ (2 * u) := by
    have h1a : ij₁.1.val ≤ u := Nat.lt_succ_iff.mp ij₁.1.isLt
    have h1b : ij₁.2.val ≤ u := Nat.lt_succ_iff.mp ij₁.2.isLt
    calc p ^ ij₁.1.val * n ^ ij₁.2.val
        ≤ n ^ ij₁.1.val * n ^ ij₁.2.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_lt_n.le _)
      _ = n ^ (ij₁.1.val + ij₁.2.val) := (pow_add n _ _).symm
      _ ≤ n ^ (2 * u) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : p ^ ij₂.1.val * n ^ ij₂.2.val ≤ n ^ (2 * u) := by
    have h2a : ij₂.1.val ≤ u := Nat.lt_succ_iff.mp ij₂.1.isLt
    have h2b : ij₂.2.val ≤ u := Nat.lt_succ_iff.mp ij₂.2.isLt
    calc p ^ ij₂.1.val * n ^ ij₂.2.val
        ≤ n ^ ij₂.1.val * n ^ ij₂.2.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_lt_n.le _)
      _ = n ^ (ij₂.1.val + ij₂.2.val) := (pow_add n _ _).symm
      _ ≤ n ^ (2 * u) := Nat.pow_le_pow_right (by omega) (by omega)
  have hM_exists : ∃ m M : ℕ, m < M ∧ M ≤ n ^ (2 * u) ∧ ∀ x ∈ Img, x ^ M = x ^ m := by
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · exact ⟨_, _, hlt, hle2, fun x hx => (hx_pow x hx).symm⟩
    · exact ⟨_, _, hgt, hle1, fun x hx => hx_pow x hx⟩
  obtain ⟨m, M, hm_lt_M, hM_le, hImg_pow⟩ := hM_exists
  let Q : F[X] := X ^ M - X ^ m
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : F[X] => f.coeff M) h0
    simp only [Q, coeff_sub, coeff_X_pow, coeff_zero, ↓reduceIte,
      if_neg (ne_of_gt hm_lt_M), sub_zero] at hc
    exact one_ne_zero hc
  have hQ_deg : Q.natDegree ≤ M :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le M)
        ((Polynomial.natDegree_X_pow_le m).trans hm_lt_M.le))
  have hImg_sub : Img ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact hImg_pow x hx
  have hImg_le_M : Img.card ≤ M :=
    (Finset.card_le_card hImg_sub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQ_deg))
  have hs : n < 2 ^ n.size := Nat.lt_size_self n
  have hu_ge : 2 * n.size + 1 ≤ u := Nat.le_sqrt.mpr (by
    have : (2 * n.size + 1) ^ 2 < t := hB_lt_t
    nlinarith)
  have hM_lt : M < 2 ^ (2 * u * n.size) := by
    have h1 : n ^ (2 * u) < (2 ^ n.size) ^ (2 * u) :=
      Nat.pow_lt_pow_left hs (by omega)
    have h2 : (2 ^ n.size) ^ (2 * u) = 2 ^ (2 * u * n.size) := by rw [← pow_mul, mul_comm]
    exact hM_le.trans_lt (h2 ▸ h1)
  have hexp_le : 2 * u * n.size ≤ t - 1 := by
    have husq : u ^ 2 ≤ t := Nat.sqrt_le' t
    have h1 : 2 * u * n.size + u ≤ u ^ 2 := by nlinarith
    omega
  have hpow_le : 2 ^ (2 * u * n.size) ≤ 2 ^ (t - 1) :=
    Nat.pow_le_pow_right (by decide) hexp_le
  rw [hImg_card] at hImg_le_M
  omega

/-- AKS Main Theorem: `aksCheck n = true ↔ n.Prime`. -/
theorem aksCheck_iff_prime (n : ℕ) : aksCheck n = true ↔ n.Prime := by
  constructor
  swap
  · exact aksCheck_of_prime
  intro haks
  by_contra hnotp
  unfold aksCheck at haks
  by_cases hn2 : n < 2
  · rw [if_pos hn2] at haks; cases haks
  rw [if_neg hn2] at haks
  have hn_ge2 : 2 ≤ n := by omega
  cases hpp : isPerfectPower n with
  | true => rw [hpp] at haks; simp at haks
  | false =>
    rw [hpp] at haks; simp only [Bool.false_eq_true, ↓reduceIte] at haks
    have hnotpp : ∀ a b : ℕ, 2 ≤ b → a ^ b ≠ n := by
      intro a b hb hab
      have := (isPerfectPower_iff hn_ge2).mpr ⟨a, b, hb, hab⟩
      rw [hpp] at this; cases this
    set r := findR n
    obtain ⟨hr2, _, hrord⟩ := findR_spec hn_ge2
    rw [if_neg (by omega : ¬ r < 2)] at haks
    cases hsd : hasSmallDivisor n (min r (n - 1)) with
    | true => rw [hsd] at haks; simp at haks
    | false =>
      rw [hsd] at haks; simp only [Bool.false_eq_true, ↓reduceIte] at haks
      have hnodiv : ∀ d : ℕ, 2 ≤ d → d ≤ min r (n - 1) → ¬ d ∣ n := by
        intro d hd2 hdle hdn
        have := (hasSmallDivisor_iff n (min r (n - 1))).mpr ⟨d, hd2, hdle, hdn⟩
        rw [hsd] at this; cases this
      by_cases hnr : n ≤ r
      · apply hnotp
        rw [Nat.prime_def_lt']
        refine ⟨hn_ge2, fun d hd2 hdlt hdn => hnodiv d hd2 (by omega) hdn⟩
      rw [if_neg hnr] at haks
      have hr_lt_n : r < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp_ne_n : p ≠ n := fun h => hnotp (h ▸ hp)
      have hr_lt_p : r < p := by
        by_contra hle; push Not at hle
        exact hnodiv p hp.two_le (by omega) hpn
      have hp_lt_n : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpn) hp_ne_n
      have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr
        (fun hd => not_lt_of_ge (Nat.le_of_dvd (by omega) hd) hr_lt_p)
      have hcop_nr : Nat.Coprime n r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        have hgd : 2 ≤ n.gcd r := by
          have hpos : 0 < n.gcd r := Nat.gcd_pos_of_pos_left r (by omega)
          omega
        exact hnodiv (n.gcd r) hgd (le_min (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n r))
          (by have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n r); omega))
          (Nat.gcd_dvd_left n r)
      have : NeZero r := ⟨by omega⟩
      have : NeZero (r : ZMod p) := ⟨by
        intro h0
        have : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
        exact not_lt_of_ge (Nat.le_of_dvd (by omega) this) hr_lt_p⟩
      have hcyc_deg : 0 < (Polynomial.cyclotomic r (ZMod p)).natDegree := by
        rw [Polynomial.natDegree_cyclotomic]
        exact Nat.totient_pos.mpr (by omega)
      have hcyc_not_unit : ¬ IsUnit (Polynomial.cyclotomic r (ZMod p)) := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have hcyc_ne0 : Polynomial.cyclotomic r (ZMod p) ≠ 0 := Polynomial.cyclotomic_ne_zero r _
      obtain ⟨h, hh_irr, hh_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hcyc_not_unit hcyc_ne0
      have : Fact (Irreducible h) := ⟨hh_irr⟩
      let F := AdjoinRoot h
      let ζ : F := AdjoinRoot.root h
      have : NeZero (r : F) := ⟨by
        intro h0
        have hZ : (r : ZMod p) = 0 :=
          (algebraMap (ZMod p) F).injective (by rw [map_natCast, map_zero]; exact h0)
        exact NeZero.ne (r : ZMod p) hZ⟩
      have hζ_cyc : Polynomial.aeval ζ (Polynomial.cyclotomic r (ZMod p)) = 0 := by
        obtain ⟨g, hg⟩ := hh_dvd
        rw [hg, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      have hζ_root : (Polynomial.cyclotomic r F).IsRoot ζ := by
        rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic r (algebraMap (ZMod p) F),
          Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hζ_cyc
      have hζ_prim : IsPrimitiveRoot ζ r :=
        (Polynomial.isRoot_cyclotomic_iff (n := r) (R := F)).mp hζ_root
      let redMod : ZMod n →+* ZMod p := ZMod.castHom hpn (ZMod p)
      have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have hfactor_pow : ∀ (a : ℕ), 1 ≤ a → a ≤ r → ∀ i j : ℕ,
          (ζ + (a : F)) ^ (p ^ i * n ^ j) = ζ ^ (p ^ i * n ^ j) + (a : F) := by
        intro a ha1 har i j
        have hstep_n : ∀ k : ℕ, (ζ ^ k + (a : F)) ^ n = ζ ^ (k * n) + (a : F) := by
          intro k
          unfold aksPolyLoop at haks
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at haks
          have heq_list := haks (a - 1) (by omega)
          rw [show a - 1 + 1 = a by omega] at heq_list
          have heq_ring : evalList (R := ZMod n) r (polyPowMod r n (polyXAdd r n a) n) =
              evalList (R := ZMod n) r (polyXPowAdd r n a n) := by rw [heq_list]
          rw [evalList_polyPowMod (by omega) _ (polyXAdd_length r n a),
            evalList_polyXAdd hr2, evalList_polyXPowAdd (by omega)] at heq_ring
          let evalFk : (ZMod n)[X] →+* F :=
            Polynomial.eval₂RingHom ((algebraMap (ZMod p) F).comp redMod) (ζ ^ k)
          have hXr_k : (X : (ZMod n)[X]) ^ r - 1 ∈ RingHom.ker evalFk := by
            rw [RingHom.mem_ker, map_sub, map_pow, map_one]
            have hX : evalFk X = ζ ^ k := by simp [evalFk]
            rw [hX, ← pow_mul, mul_comm k r, pow_mul, hζ_prim.pow_eq_one, one_pow, sub_self]
          let φk : CycRing (ZMod n) r →+* F :=
            Ideal.Quotient.lift (Ideal.span {(X : (ZMod n)[X]) ^ r - 1}) evalFk (fun f hf => by
              obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
              rw [map_mul, RingHom.mem_ker.mp hXr_k, zero_mul])
          have h := congrArg φk heq_ring
          have hφk_X : φk (Xq (ZMod n) r) = ζ ^ k := by change evalFk X = ζ ^ k; simp [evalFk]
          rw [map_pow, map_add, map_add, map_pow, hφk_X, map_natCast, ← pow_mul] at h
          exact h
        have hstep_p : ∀ k : ℕ, (ζ ^ k + (a : F)) ^ p = ζ ^ (k * p) + (a : F) := by
          intro k
          rw [add_pow_char, ← pow_mul]
          have hap : ((a : F) ^ p) = (a : F) := by
            have h1 : (a : ZMod p) ^ p = (a : ZMod p) := ZMod.pow_card (a : ZMod p)
            have h2 := congrArg (algebraMap (ZMod p) F) h1
            rwa [map_pow, map_natCast] at h2
          rw [hap]
        have hp_pow : ∀ i : ℕ, (ζ + (a : F)) ^ (p ^ i) = ζ ^ (p ^ i) + (a : F) := by
          intro i
          induction i with
          | zero => simp
          | succ i ih => rw [pow_succ, pow_mul, ih, hstep_p (p ^ i)]
        have hpn_pow : ∀ k j : ℕ, (ζ ^ k + (a : F)) ^ (n ^ j) = ζ ^ (k * n ^ j) + (a : F) := by
          intro k j
          induction j generalizing k with
          | zero => simp
          | succ j ih => rw [pow_succ', pow_mul, hstep_n k, ih (k * n), mul_assoc]
        rw [pow_mul, hp_pow i, hpn_pow (p ^ i) j]
      have hinj_cast : ∀ a b : ℕ, a < p → b < p → (a : F) = (b : F) → a = b := by
        intro a b ha hb hab
        have hZ : (a : ZMod p) = (b : ZMod p) :=
          (algebraMap (ZMod p) F).injective (by simpa [map_natCast] using hab)
        have hv := congrArg ZMod.val hZ
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      exact aks_field_contradiction hr2 hp hpn hp_ne_n hp_lt_n hr_lt_p hcop_pr hcop_nr hnotpp hrord
        ζ hζ_prim hfactor_pow hinj_cast

end AKS

namespace AKSTM2

open Turing Turing.TM2 Turing.TM2.Stmt StateTransition Polynomial

-- Section 1: Polynomial evaluation monotonicity and output length bound

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | push _ _ q => 1 + pushCount q
  | peek _ _ q => pushCount q
  | pop _ _ q => pushCount q
  | load _ q => pushCount q
  | branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | goto _ => 0
  | halt => 0

lemma stepAux_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [stepAux, pushCount, Function.update_self, List.length_cons] at h1 ⊢
      omega
    · simp only [stepAux, pushCount, Function.update_of_ne hk] at h1 ⊢
      omega
  | peek k' f q ih =>
    simpa [stepAux, pushCount] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [stepAux, pushCount, Function.update_self, List.length_tail] at h1 ⊢
      omega
    · simp only [stepAux, pushCount, Function.update_of_ne hk] at h1 ⊢
      omega
  | load a q ih =>
    simpa [stepAux, pushCount] using ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, pushCount]
    cases f v
    · have h2 := ih₂ v S
      simp only [Bool.cond_false]
      omega
    · have h1 := ih₁ v S
      simp only [Bool.cond_true]
      omega
  | goto f =>
    simp [stepAux, pushCount]
  | halt =>
    simp [stepAux, pushCount]

def maxPush (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l => pushCount (tm.m l)

lemma step_len_le (tm : FinTM2) (c₁ c₂ : tm.Cfg) (h : tm.step c₁ = some c₂) (k : tm.K) :
    (c₂.stk k).length ≤ (c₁.stk k).length + maxPush tm := by
  let _ : Fintype tm.Λ := tm.ΛFin
  rcases c₁ with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    change some (stepAux (tm.m l) v S) = some c₂ at h
    injection h with h'
    have hstk : c₂.stk k = (stepAux (tm.m l) v S).stk k := congrArg (fun c => c.stk k) h'.symm
    rw [hstk]
    have h1 := stepAux_len_le (tm.m l) v S k
    have h2 : pushCount (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l' => pushCount (tm.m l')) (Finset.mem_univ l)
    dsimp only
    omega

lemma iter_len_le (tm : FinTM2) (n : ℕ) (c₁ c₂ : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some c₁) = some c₂) (k : tm.K) :
    (c₂.stk k).length ≤ (c₁.stk k).length + n * maxPush tm := by
  induction n generalizing c₁ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c₁) = some c₂ at h
    cases hs : tm.step c₁ with
    | none =>
      rw [hs] at h
      have hnone : ∀ m, (flip bind tm.step)^[m] (none : Option tm.Cfg) = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply]
          exact ihm
      rw [hnone] at h
      cases h
    | some cmid =>
      rw [hs] at h
      have h1 := step_len_le tm c₁ cmid hs k
      have h2 := ih cmid h
      have hmul : (n + 1) * maxPush tm = n * maxPush tm + maxPush tm := Nat.succ_mul n _
      omega

noncomputable def outputLenPoly {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) :
    Polynomial ℕ :=
  Polynomial.X + Polynomial.C (maxPush M.tm) * M.time

lemma output_len_le_poly {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (s : List Bool) :
    (f s).length ≤ (outputLenPoly M).eval s.length := by
  have hout := M.outputsFun s
  have hlen := iter_len_le M.tm hout.steps (initList M.tm (s.map M.inputAlphabet.invFun))
    (haltList M.tm ((f s).map M.outputAlphabet.invFun)) hout.evals_in_steps M.tm.k₁
  have hfin : ((haltList M.tm ((f s).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
      (f s).length := by
    simp [haltList]
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (s.map M.inputAlphabet.invFun)).stk k).length ≤ s.length := by
    intro k
    unfold initList
    dsimp only
    split_ifs with hk
    · subst hk; simp
    · simp
  have hinit := hinit_all M.tm.k₁
  have hsteps : hout.steps ≤ M.time.eval s.length := hout.steps_le_m
  have hmul : hout.steps * maxPush M.tm ≤ maxPush M.tm * M.time.eval s.length := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hsteps
  simp only [outputLenPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

-- Section 2: Generic FinTM2 submachine embedding

def embedStmtDef {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (ι : K₁ → K₂) (jΛ : Λ₁ → Λ₂) (nextL : Λ₂)
    (getV : σ₂ → σ₁) (putV : σ₂ → σ₁ → σ₂) :
    Stmt (fun k => Γ₂ (ι k)) Λ₁ σ₁ → Stmt Γ₂ Λ₂ σ₂
  | push k f q =>
    push (ι k) (fun v => f (getV v)) (embedStmtDef ι jΛ nextL getV putV q)
  | peek k f q =>
    peek (ι k) (fun v o => putV v (f (getV v) o)) (embedStmtDef ι jΛ nextL getV putV q)
  | pop k f q =>
    pop (ι k) (fun v o => putV v (f (getV v) o)) (embedStmtDef ι jΛ nextL getV putV q)
  | load a q =>
    load (fun v => putV v (a (getV v))) (embedStmtDef ι jΛ nextL getV putV q)
  | branch f q₁ q₂ =>
    branch (fun v => f (getV v))
      (embedStmtDef ι jΛ nextL getV putV q₁)
      (embedStmtDef ι jΛ nextL getV putV q₂)
  | goto f =>
    goto (fun v => jΛ (f (getV v)))
  | halt =>
    goto (fun _ => nextL)

def mergeStk {K₁ K₂ : Type} [DecidableEq K₂] {Γ₂ : K₂ → Type}
    (ι : K₁ → K₂) (pinv : K₂ → Option K₁)
    (S₀ : ∀ k, List (Γ₂ k)) (S₁ : ∀ k, List (Γ₂ (ι k))) : ∀ k, List (Γ₂ k) :=
  fun k =>
    match pinv k with
    | none => S₀ k
    | some k₁ => if h : ι k₁ = k then h ▸ S₁ k₁ else S₀ k

lemma mergeStk_apply {K₁ K₂ : Type} [DecidableEq K₂] {Γ₂ : K₂ → Type}
    (ι : K₁ → K₂) (pinv : K₂ → Option K₁) (hpinv : ∀ k₁, pinv (ι k₁) = some k₁)
    (S₀ : ∀ k, List (Γ₂ k)) (S₁ : ∀ k, List (Γ₂ (ι k))) (k₁ : K₁) :
    mergeStk ι pinv S₀ S₁ (ι k₁) = S₁ k₁ := by
  simp [mergeStk, hpinv k₁]

lemma mergeStk_update {K₁ K₂ : Type} [DecidableEq K₂] [DecidableEq K₁] {Γ₂ : K₂ → Type}
    (ι : K₁ → K₂) (pinv : K₂ → Option K₁)
    (hpinv : ∀ k₁, pinv (ι k₁) = some k₁)
    (hpinv_some : ∀ k k₁, pinv k = some k₁ → ι k₁ = k)
    (S₀ : ∀ k, List (Γ₂ k)) (S₁ : ∀ k, List (Γ₂ (ι k)))
    (k₁ : K₁) (L : List (Γ₂ (ι k₁))) :
    Function.update (mergeStk ι pinv S₀ S₁) (ι k₁) L =
      mergeStk ι pinv S₀ (Function.update S₁ k₁ L) := by
  funext k
  by_cases hk : k = ι k₁
  · subst hk
    simp [mergeStk, hpinv k₁]
  · rw [Function.update_of_ne hk]
    unfold mergeStk
    cases hp : pinv k with
    | none => rfl
    | some k' =>
      have heq := hpinv_some k k' hp
      have hne : k' ≠ k₁ := fun h => hk (heq.symm.trans (congrArg ι h))
      simp [heq, Function.update_of_ne hne]

lemma stepAux_embedStmtDef {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (ι : K₁ → K₂) (pinv : K₂ → Option K₁)
    (hpinv : ∀ k₁, pinv (ι k₁) = some k₁)
    (hpinv_some : ∀ k k₁, pinv k = some k₁ → ι k₁ = k)
    (jΛ : Λ₁ → Λ₂) (nextL : Λ₂)
    (getV : σ₂ → σ₁) (putV : σ₂ → σ₁ → σ₂)
    (hgp : ∀ v s, getV (putV v s) = s)
    (hpp : ∀ v s₁ s₂, putV (putV v s₁) s₂ = putV v s₂)
    (v₀ : σ₂) (S₀ : ∀ k, List (Γ₂ k))
    (q : Stmt (fun k => Γ₂ (ι k)) Λ₁ σ₁) (v : σ₁) (S₁ : ∀ k, List (Γ₂ (ι k))) :
    stepAux (embedStmtDef ι jΛ nextL getV putV q) (putV v₀ v) (mergeStk ι pinv S₀ S₁) =
      let c := stepAux q v S₁
      ⟨c.l.elim (some nextL) (fun l => some (jΛ l)), putV v₀ c.var, mergeStk ι pinv S₀ c.stk⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
    simp only [embedStmtDef, stepAux, hgp, mergeStk_apply ι pinv hpinv]
    rw [mergeStk_update ι pinv hpinv hpinv_some]
    exact ih v (Function.update S₁ k (f v :: S₁ k))
  | peek k f q ih =>
    simp only [embedStmtDef, stepAux, hgp, hpp, mergeStk_apply ι pinv hpinv]
    exact ih (f v (S₁ k).head?) S₁
  | pop k f q ih =>
    simp only [embedStmtDef, stepAux, hgp, hpp, mergeStk_apply ι pinv hpinv]
    rw [mergeStk_update ι pinv hpinv hpinv_some]
    exact ih (f v (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load a q ih =>
    simp only [embedStmtDef, stepAux, hgp, hpp]
    exact ih (a v) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedStmtDef, stepAux, hgp]
    cases f v
    · exact ih₂ v S₁
    · exact ih₁ v S₁
  | goto f =>
    simp [embedStmtDef, stepAux, hgp]
  | halt =>
    simp [embedStmtDef, stepAux]

lemma iter_embedStmtDef {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (ι : K₁ → K₂) (pinv : K₂ → Option K₁)
    (hpinv : ∀ k₁, pinv (ι k₁) = some k₁)
    (hpinv_some : ∀ k k₁, pinv k = some k₁ → ι k₁ = k)
    (jΛ : Λ₁ → Λ₂) (nextL : Λ₂)
    (getV : σ₂ → σ₁) (putV : σ₂ → σ₁ → σ₂)
    (hgp : ∀ v s, getV (putV v s) = s)
    (hpp : ∀ v s₁ s₂, putV (putV v s₁) s₂ = putV v s₂)
    (M₁ : Λ₁ → Stmt (fun k => Γ₂ (ι k)) Λ₁ σ₁)
    (M₂ : Λ₂ → Stmt Γ₂ Λ₂ σ₂)
    (hM : ∀ l, M₂ (jΛ l) = embedStmtDef ι jΛ nextL getV putV (M₁ l))
    (v₀ : σ₂) (S₀ : ∀ k, List (Γ₂ k))
    (n : ℕ) (c₁ c₂ : TM2.Cfg (fun k => Γ₂ (ι k)) Λ₁ σ₁)
    (h : (flip bind (TM2.step M₁))^[n] (some c₁) = some c₂) :
    (flip bind (TM2.step M₂))^[n]
      (some ⟨c₁.l.elim (some nextL) (fun l => some (jΛ l)), putV v₀ c₁.var, mergeStk ι pinv S₀ c₁.stk⟩) =
      some ⟨c₂.l.elim (some nextL) (fun l => some (jΛ l)), putV v₀ c₂.var, mergeStk ι pinv S₀ c₂.stk⟩ := by
  induction n generalizing c₁ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind (TM2.step M₁))^[n] (TM2.step M₁ c₁) = some c₂ at h
    rcases c₁ with ⟨l, v, S₁⟩
    cases l with
    | none =>
      simp only [TM2.step] at h
      have hnone : ∀ m, (flip bind (TM2.step M₁))^[m] (none : Option _) = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at h
      cases h
    | some l =>
      simp only [TM2.step] at h
      change (flip bind (TM2.step M₂))^[n] (some (stepAux (M₂ (jΛ l)) (putV v₀ v) (mergeStk ι pinv S₀ S₁))) = _
      rw [hM l, stepAux_embedStmtDef ι pinv hpinv hpinv_some jΛ nextL getV putV hgp hpp]
      exact ih (stepAux (M₁ l) v S₁) h

-- Section 3: Stack transfer loop lemmas

def evals_step_one {α : Type*} (f : α → Option α) (a b : α) (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  { steps := 1
    evals_in_steps := by simpa [flip] using h
    steps_le_m := le_rfl }

def evals_weaken {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  { steps := h.steps
    evals_in_steps := h.evals_in_steps
    steps_le_m := h.steps_le_m.trans hle }

def revMoveStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src dst : K) (toB : Γ src → Bool) (fromB : Bool → Γ dst)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (selfL nextL : Λ) : Stmt Γ Λ σ :=
  pop src (fun v o => setB v (o.map toB))
    (branch (fun v => (getB v).isSome)
      (push dst (fun v => fromB ((getB v).getD false))
        (load (fun v => setB v none) (goto (fun _ => selfL))))
      (goto (fun _ => nextL)))

def evals_revMove {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (src dst : K) (hne : src ≠ dst)
    (toB : Γ src → Bool) (fromB : Bool → Γ dst)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (hgs : ∀ v o, getB (setB v o) = o)
    (hss : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hsn : ∀ v, getB v = none → setB v none = v)
    (selfL nextL : Λ)
    (hM : M selfL = revMoveStmt src dst toB fromB getB setB selfL nextL)
    (v : σ) (hv : getB v = none)
    (L : List (Γ src)) (R : List (Γ dst)) (S : ∀ k, List (Γ k))
    (hSsrc : S src = L) (hSdst : S dst = R) :
    EvalsToInTime (TM2.step M)
      ⟨some selfL, v, S⟩
      (some ⟨some nextL, v, Function.update (Function.update S src []) dst
        ((L.map (fun x => fromB (toB x))).reverse ++ R)⟩)
      (L.length + 1) := by
  induction L generalizing R S with
  | nil =>
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some nextL, v, S⟩ := by
      simp [TM2.step, hM, revMoveStmt, hSsrc, hsn v hv, hv, Function.update_eq_self_iff]
    have hupd : Function.update (Function.update S src []) dst
        ((([] : List (Γ src)).map (fun x => fromB (toB x))).reverse ++ R) = S := by
      funext k
      by_cases hd : k = dst
      · subst hd; simp [hSdst]
      · rw [Function.update_of_ne hd]
        by_cases hs : k = src
        · subst hs; simp [hSsrc]
        · rw [Function.update_of_ne hs]
    rw [hupd]
    exact evals_step_one _ _ _ hstep
  | cons a t ih =>
    let S1 := Function.update (Function.update S src t) dst (fromB (toB a) :: R)
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some selfL, v, S1⟩ := by
      have h1 : (S src).head? = some a := by simp [hSsrc]
      have h2 : (S src).tail = t := by simp [hSsrc]
      have h3 : Function.update S src t dst = R := by
        rw [Function.update_of_ne hne.symm, hSdst]
      simp [TM2.step, hM, revMoveStmt, h1, h2, hgs, hss, hsn v hv, h3, S1]
    have hS1src : S1 src = t := by
      simp [S1, Function.update_of_ne hne]
    have hS1dst : S1 dst = fromB (toB a) :: R := by
      simp [S1]
    have hrest := ih (fromB (toB a) :: R) S1 hS1src hS1dst
    have hfin : Function.update (Function.update S1 src []) dst
        ((t.map (fun x => fromB (toB x))).reverse ++ (fromB (toB a) :: R)) =
        Function.update (Function.update S src []) dst
        (((a :: t).map (fun x => fromB (toB x))).reverse ++ R) := by
      funext k
      by_cases hd : k = dst
      · subst hd; simp [List.reverse_cons, List.append_assoc]
      · rw [Function.update_of_ne hd, Function.update_of_ne hd]
        by_cases hs : k = src
        · subst hs; simp
        · simp [S1, Function.update_of_ne hs, Function.update_of_ne hd]
    rw [hfin] at hrest
    exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hrest)
      (by simp only [List.length_cons]; omega)

def revCopy2Stmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src dst₁ dst₂ : K) (toB : Γ src → Bool)
    (fromB₁ : Bool → Γ dst₁) (fromB₂ : Bool → Γ dst₂)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (selfL nextL : Λ) : Stmt Γ Λ σ :=
  pop src (fun v o => setB v (o.map toB))
    (branch (fun v => (getB v).isSome)
      (push dst₁ (fun v => fromB₁ ((getB v).getD false))
        (push dst₂ (fun v => fromB₂ ((getB v).getD false))
          (load (fun v => setB v none) (goto (fun _ => selfL)))))
      (goto (fun _ => nextL)))

def evals_revCopy2 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (src dst₁ dst₂ : K)
    (h01 : src ≠ dst₁) (h02 : src ≠ dst₂) (h12 : dst₁ ≠ dst₂)
    (toB : Γ src → Bool) (fromB₁ : Bool → Γ dst₁) (fromB₂ : Bool → Γ dst₂)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (hgs : ∀ v o, getB (setB v o) = o)
    (hss : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hsn : ∀ v, getB v = none → setB v none = v)
    (selfL nextL : Λ)
    (hM : M selfL = revCopy2Stmt src dst₁ dst₂ toB fromB₁ fromB₂ getB setB selfL nextL)
    (v : σ) (hv : getB v = none)
    (L : List (Γ src)) (R₁ : List (Γ dst₁)) (R₂ : List (Γ dst₂)) (S : ∀ k, List (Γ k))
    (hS0 : S src = L) (hS1 : S dst₁ = R₁) (hS2 : S dst₂ = R₂) :
    EvalsToInTime (TM2.step M)
      ⟨some selfL, v, S⟩
      (some ⟨some nextL, v,
        Function.update
          (Function.update (Function.update S src []) dst₁
            ((L.map (fun x => fromB₁ (toB x))).reverse ++ R₁))
          dst₂ ((L.map (fun x => fromB₂ (toB x))).reverse ++ R₂)⟩)
      (L.length + 1) := by
  induction L generalizing R₁ R₂ S with
  | nil =>
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some nextL, v, S⟩ := by
      simp [TM2.step, hM, revCopy2Stmt, hS0, hsn v hv, hv, Function.update_eq_self_iff]
    have hupd :
        Function.update
          (Function.update (Function.update S src []) dst₁
            ((([] : List (Γ src)).map (fun x => fromB₁ (toB x))).reverse ++ R₁))
          dst₂ ((([] : List (Γ src)).map (fun x => fromB₂ (toB x))).reverse ++ R₂) = S := by
      funext k
      by_cases h2 : k = dst₂
      · subst h2; simp [hS2]
      · rw [Function.update_of_ne h2]
        by_cases h1 : k = dst₁
        · subst h1; simp [hS1]
        · rw [Function.update_of_ne h1]
          by_cases h0 : k = src
          · subst h0; simp [hS0]
          · rw [Function.update_of_ne h0]
    rw [hupd]
    exact evals_step_one _ _ _ hstep
  | cons a t ih =>
    let S' := Function.update
      (Function.update (Function.update S src t) dst₁ (fromB₁ (toB a) :: R₁))
      dst₂ (fromB₂ (toB a) :: R₂)
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some selfL, v, S'⟩ := by
      have ha : (S src).head? = some a := by simp [hS0]
      have ht : (S src).tail = t := by simp [hS0]
      have hd1 : Function.update S src t dst₁ = R₁ := by
        rw [Function.update_of_ne h01.symm, hS1]
      have hd2 : Function.update (Function.update S src t) dst₁ (fromB₁ (toB a) :: R₁) dst₂ = R₂ := by
        rw [Function.update_of_ne h12.symm, Function.update_of_ne h02.symm, hS2]
      simp [TM2.step, hM, revCopy2Stmt, ha, ht, hgs, hss, hsn v hv, hd1, hd2, S']
    have hS'0 : S' src = t := by
      simp [S', Function.update_of_ne h02, Function.update_of_ne h01]
    have hS'1 : S' dst₁ = fromB₁ (toB a) :: R₁ := by
      simp [S', Function.update_of_ne h12]
    have hS'2 : S' dst₂ = fromB₂ (toB a) :: R₂ := by
      simp [S']
    have hrest := ih (fromB₁ (toB a) :: R₁) (fromB₂ (toB a) :: R₂) S' hS'0 hS'1 hS'2
    have hfin :
        Function.update
          (Function.update (Function.update S' src []) dst₁
            ((t.map (fun x => fromB₁ (toB x))).reverse ++ (fromB₁ (toB a) :: R₁)))
          dst₂ ((t.map (fun x => fromB₂ (toB x))).reverse ++ (fromB₂ (toB a) :: R₂)) =
        Function.update
          (Function.update (Function.update S src []) dst₁
            (((a :: t).map (fun x => fromB₁ (toB x))).reverse ++ R₁))
          dst₂ (((a :: t).map (fun x => fromB₂ (toB x))).reverse ++ R₂) := by
      funext k
      by_cases h2 : k = dst₂
      · subst h2; simp [List.reverse_cons, List.append_assoc]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2]
        by_cases h1 : k = dst₁
        · subst h1; simp [List.reverse_cons, List.append_assoc]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
          by_cases h0 : k = src
          · subst h0; simp
          · simp [S', Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
    rw [hfin] at hrest
    exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hrest)
      (by simp only [List.length_cons]; omega)

def drainStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src : K) (toB : Γ src → Bool)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (selfL nextL : Λ) : Stmt Γ Λ σ :=
  pop src (fun v o => setB v (o.map toB))
    (branch (fun v => (getB v).isSome)
      (load (fun v => setB v none) (goto (fun _ => selfL)))
      (goto (fun _ => nextL)))

def evals_drain {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (src : K) (toB : Γ src → Bool)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (hgs : ∀ v o, getB (setB v o) = o)
    (hss : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hsn : ∀ v, getB v = none → setB v none = v)
    (selfL nextL : Λ)
    (hM : M selfL = drainStmt src toB getB setB selfL nextL)
    (v : σ) (hv : getB v = none)
    (L : List (Γ src)) (S : ∀ k, List (Γ k)) (hS : S src = L) :
    EvalsToInTime (TM2.step M)
      ⟨some selfL, v, S⟩
      (some ⟨some nextL, v, Function.update S src []⟩)
      (L.length + 1) := by
  induction L generalizing S with
  | nil =>
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some nextL, v, S⟩ := by
      simp [TM2.step, hM, drainStmt, hS, hsn v hv, hv, Function.update_eq_self_iff]
    have hupd : Function.update S src [] = S := by
      rw [Function.update_eq_self_iff]; exact hS.symm
    rw [hupd]
    exact evals_step_one _ _ _ hstep
  | cons a t ih =>
    let S1 := Function.update S src t
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some selfL, v, S1⟩ := by
      have ha : (S src).head? = some a := by simp [hS]
      have ht : (S src).tail = t := by simp [hS]
      simp [TM2.step, hM, drainStmt, ha, ht, hgs, hss, hsn v hv, S1]
    have hS1 : S1 src = t := by simp [S1]
    have hrest := ih S1 hS1
    have hfin : Function.update S1 src [] = Function.update S src [] := by
      simp [S1]
    rw [hfin] at hrest
    exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hrest)
      (by simp only [List.length_cons]; omega)

-- Section 4: Auxiliary index types and Combinator 1 — Composition

inductive K2 | k0 | k1 deriving DecidableEq

instance : Fintype K2 := ⟨{K2.k0, K2.k1}, fun x => by cases x <;> simp⟩

inductive K3 | k0 | k1 | k2 deriving DecidableEq

instance : Fintype K3 := ⟨{K3.k0, K3.k1, K3.k2}, fun x => by cases x <;> simp⟩

abbrev CompK (K₁ K₂ : Type) := Unit ⊕ K₁ ⊕ K₂
abbrev AppK (K₁ K₂ : Type) := K2 ⊕ K₁ ⊕ K₂
abbrev IteK (Kc Kt Ke : Type) := K3 ⊕ Kc ⊕ Kt ⊕ Ke

lemma list_drop_eq_cons {α : Type*} (c : List α) (i : ℕ) (hi : i < c.length) :
    c.drop i = c.get ⟨i, hi⟩ :: c.drop (i + 1) := by
  rw [List.get_eq_getElem]
  exact List.drop_eq_getElem_cons hi

noncomputable def poly_comp {f₁ f₂ : List Bool → List Bool}
    (M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f₂) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun s => f₂ (f₁ s)) := by
  letI : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
  letI : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
  letI : Fintype M₁.tm.K := M₁.tm.kFin
  letI : Fintype M₂.tm.K := M₂.tm.kFin
  letI : Fintype M₁.tm.Λ := M₁.tm.ΛFin
  letI : Fintype M₂.tm.Λ := M₂.tm.ΛFin
  letI : Fintype M₁.tm.σ := M₁.tm.σFin
  letI : Fintype M₂.tm.σ := M₂.tm.σFin
  letI : Fintype (M₁.tm.Γ M₁.tm.k₀) := M₁.tm.Γk₀Fin
  let Γ' : CompK M₁.tm.K M₂.tm.K → Type
    | Sum.inl _ => Bool
    | Sum.inr (Sum.inl k) => M₁.tm.Γ k
    | Sum.inr (Sum.inr k) => M₂.tm.Γ k
  let vInit : Option Bool × M₁.tm.σ × M₂.tm.σ := (none, M₁.tm.initialState, M₂.tm.initialState)
  let getB : Option Bool × M₁.tm.σ × M₂.tm.σ → Option Bool := fun v => v.1
  let setB : Option Bool × M₁.tm.σ × M₂.tm.σ → Option Bool → Option Bool × M₁.tm.σ × M₂.tm.σ :=
    fun v o => (o, v.2.1, v.2.2)
  let ι₁ : M₁.tm.K → CompK M₁.tm.K M₂.tm.K := fun k => Sum.inr (Sum.inl k)
  let pinv₁ : CompK M₁.tm.K M₂.tm.K → Option M₁.tm.K
    | Sum.inr (Sum.inl k) => some k
    | _ => none
  let ι₂ : M₂.tm.K → CompK M₁.tm.K M₂.tm.K := fun k => Sum.inr (Sum.inr k)
  let pinv₂ : CompK M₁.tm.K M₂.tm.K → Option M₂.tm.K
    | Sum.inr (Sum.inr k) => some k
    | _ => none
  let prog : Fin 3 ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ →
      Stmt Γ' (Fin 3 ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ) (Option Bool × M₁.tm.σ × M₂.tm.σ)
    | Sum.inl 0 =>
      revMoveStmt (ι₁ M₁.tm.k₁) (Sum.inl ()) M₁.outputAlphabet id getB setB
        (Sum.inl 0) (Sum.inl 1)
    | Sum.inl 1 =>
      revMoveStmt (Sum.inl ()) (ι₂ M₂.tm.k₀) id M₂.inputAlphabet.symm getB setB
        (Sum.inl 1) (Sum.inr (Sum.inr M₂.tm.main))
    | Sum.inl 2 => halt
    | Sum.inr (Sum.inl l) =>
      embedStmtDef (Γ₂ := Γ') ι₁ (fun l' => Sum.inr (Sum.inl l')) (Sum.inl 0)
        (fun v => v.2.1) (fun v s => (v.1, s, v.2.2)) (M₁.tm.m l)
    | Sum.inr (Sum.inr l) =>
      embedStmtDef (Γ₂ := Γ') ι₂ (fun l' => Sum.inr (Sum.inr l')) (Sum.inl 2)
        (fun v => v.2.2) (fun v s => (v.1, v.2.1, s)) (M₂.tm.m l)
  let tm' : FinTM2 :=
    { K := CompK M₁.tm.K M₂.tm.K
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := ι₁ M₁.tm.k₀
      k₁ := ι₂ M₂.tm.k₁
      Γ := Γ'
      Λ := Fin 3 ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ
      main := Sum.inr (Sum.inl M₁.tm.main)
      ΛFin := inferInstance
      σ := Option Bool × M₁.tm.σ × M₂.tm.σ
      initialState := vInit
      σFin := inferInstance
      Γk₀Fin := M₁.tm.Γk₀Fin
      m := prog }
  let Q₁ : Polynomial ℕ := outputLenPoly M₁
  let T : Polynomial ℕ :=
    M₁.time + (Polynomial.C 2 * Q₁ + Polynomial.C 3) + M₂.time.comp Q₁
  refine
    { tm := tm'
      inputAlphabet := M₁.inputAlphabet
      outputAlphabet := M₂.outputAlphabet
      time := T
      outputsFun := fun s => ?_ }
  let emptyS : ∀ k : CompK M₁.tm.K M₂.tm.K, List (Γ' k) := fun _ => []
  have h1 := M₁.outputsFun s
  have hrun1_raw := iter_embedStmtDef (Γ₂ := Γ') ι₁ pinv₁ (fun _ => rfl)
    (fun k k₁ hk => by cases k with | inl u => cases hk | inr k => cases k with | inl k' => simp [pinv₁] at hk; subst hk; rfl | inr _ => cases hk)
    (fun l => Sum.inr (Sum.inl l)) (Sum.inl 0)
    (fun v => v.2.1) (fun v s => (v.1, s, v.2.2))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    M₁.tm.m prog (fun _ => rfl) vInit emptyS h1.steps
    (initList M₁.tm (s.map M₁.inputAlphabet.invFun))
    (haltList M₁.tm ((f₁ s).map M₁.outputAlphabet.invFun))
    h1.evals_in_steps
  have hinit_eq :
      (⟨(initList M₁.tm (s.map M₁.inputAlphabet.invFun)).l.elim (some (Sum.inl 0))
          (fun l => some (Sum.inr (Sum.inl l))),
        (vInit.1, (initList M₁.tm (s.map M₁.inputAlphabet.invFun)).var, vInit.2.2),
        mergeStk (Γ₂ := Γ') ι₁ pinv₁ emptyS (initList M₁.tm (s.map M₁.inputAlphabet.invFun)).stk⟩ : tm'.Cfg) =
      initList tm' (s.map M₁.inputAlphabet.invFun) := by
    dsimp only [initList, tm', vInit]
    congr 1
    funext k
    cases k with
    | inl u => simp [mergeStk, pinv₁, emptyS, ι₁]
    | inr k =>
      cases k with
      | inl k₁ =>
        by_cases hk : k₁ = M₁.tm.k₀
        · subst hk; simp [mergeStk, pinv₁, ι₁]
        · simp [mergeStk, pinv₁, ι₁, hk]
      | inr k₂ => simp [mergeStk, pinv₁, emptyS, ι₁]
  let S_after1 : ∀ k : CompK M₁.tm.K M₂.tm.K, List (Γ' k) :=
    mergeStk (Γ₂ := Γ') ι₁ pinv₁ emptyS (haltList M₁.tm ((f₁ s).map M₁.outputAlphabet.invFun)).stk
  have hev1 : EvalsToInTime tm'.step (initList tm' (s.map M₁.inputAlphabet.invFun))
      (some ⟨some (Sum.inl 0), vInit, S_after1⟩) (M₁.time.eval s.length) :=
    { steps := h1.steps
      evals_in_steps := by rw [← hinit_eq]; exact hrun1_raw
      steps_le_m := h1.steps_le_m }
  have hS1_out : S_after1 (ι₁ M₁.tm.k₁) = (f₁ s).map M₁.outputAlphabet.invFun := by
    simp [S_after1, mergeStk_apply (Γ₂ := Γ') ι₁ pinv₁ (fun _ => rfl), haltList]
  have hS1_tmp : S_after1 (Sum.inl ()) = [] := by
    simp [S_after1, mergeStk, pinv₁, emptyS]
  have hev2 := evals_revMove prog (ι₁ M₁.tm.k₁) (Sum.inl ()) (by simp [ι₁])
    M₁.outputAlphabet id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 0) (Sum.inl 1) rfl
    vInit rfl ((f₁ s).map M₁.outputAlphabet.invFun) [] S_after1 hS1_out hS1_tmp
  let S_after2 := Function.update (Function.update S_after1 (ι₁ M₁.tm.k₁) []) (Sum.inl ())
    ((((f₁ s).map M₁.outputAlphabet.invFun).map (fun x => id (M₁.outputAlphabet x))).reverse ++ [])
  have hS2_tmp : S_after2 (Sum.inl ()) = (f₁ s).reverse := by
    simp [S_after2, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
  have hS2_in2 : S_after2 (ι₂ M₂.tm.k₀) = [] := by
    simp [S_after2, S_after1, mergeStk, pinv₁, emptyS, ι₁, ι₂]
  have hev3 := evals_revMove prog (Sum.inl ()) (ι₂ M₂.tm.k₀) (by simp [ι₂])
    id M₂.inputAlphabet.symm getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 1) (Sum.inr (Sum.inr M₂.tm.main)) rfl
    vInit rfl (f₁ s).reverse [] S_after2 hS2_tmp hS2_in2
  let S_after3 := Function.update (Function.update S_after2 (Sum.inl ()) []) (ι₂ M₂.tm.k₀)
    (((f₁ s).reverse.map (fun x => M₂.inputAlphabet.symm (id x))).reverse ++ [])
  have hS3_eq : S_after3 =
      mergeStk (Γ₂ := Γ') ι₂ pinv₂ emptyS (initList M₂.tm ((f₁ s).map M₂.inputAlphabet.invFun)).stk := by
    funext k
    cases k with
    | inl u =>
      simp [S_after3, mergeStk, pinv₂, emptyS, ι₂]
    | inr k =>
      cases k with
      | inl k₁ =>
        by_cases hk : k₁ = M₁.tm.k₁
        · subst hk
          simp [S_after3, S_after2, mergeStk, pinv₂, emptyS, ι₁, ι₂]
        · simp [S_after3, S_after2, S_after1, mergeStk, pinv₁, pinv₂,
            haltList, emptyS, ι₁, ι₂, hk]
      | inr k₂ =>
        by_cases hk : k₂ = M₂.tm.k₀
        · subst hk
          simp [S_after3, ι₂, mergeStk, pinv₂, initList, List.map_reverse,
            Equiv.invFun_as_coe]
        · simp [S_after3, S_after2, S_after1,
            mergeStk, pinv₁, pinv₂, initList, emptyS, ι₁, ι₂, hk]
  have h2 := M₂.outputsFun (f₁ s)
  have hrun2_raw := iter_embedStmtDef (Γ₂ := Γ') ι₂ pinv₂ (fun _ => rfl)
    (fun k k₂ hk => by cases k with | inl u => cases hk | inr k => cases k with | inl _ => cases hk | inr k' => simp [pinv₂] at hk; subst hk; rfl)
    (fun l => Sum.inr (Sum.inr l)) (Sum.inl 2)
    (fun v => v.2.2) (fun v s => (v.1, v.2.1, s))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    M₂.tm.m prog (fun _ => rfl) vInit emptyS h2.steps
    (initList M₂.tm ((f₁ s).map M₂.inputAlphabet.invFun))
    (haltList M₂.tm ((f₂ (f₁ s)).map M₂.outputAlphabet.invFun))
    h2.evals_in_steps
  let S_after4 : ∀ k : CompK M₁.tm.K M₂.tm.K, List (Γ' k) :=
    mergeStk (Γ₂ := Γ') ι₂ pinv₂ emptyS (haltList M₂.tm ((f₂ (f₁ s)).map M₂.outputAlphabet.invFun)).stk
  have hev4 : EvalsToInTime tm'.step ⟨some (Sum.inr (Sum.inr M₂.tm.main)), vInit, S_after3⟩
      (some ⟨some (Sum.inl 2), vInit, S_after4⟩) (M₂.time.eval (f₁ s).length) :=
    { steps := h2.steps
      evals_in_steps := by rw [hS3_eq]; exact hrun2_raw
      steps_le_m := h2.steps_le_m }
  have hhalt_eq : (⟨none, vInit, S_after4⟩ : tm'.Cfg) =
      haltList tm' ((f₂ (f₁ s)).map M₂.outputAlphabet.invFun) := by
    dsimp only [haltList, tm', vInit]
    congr 1
    funext k
    cases k with
    | inl u => simp [S_after4, mergeStk, pinv₂, emptyS, ι₂]
    | inr k =>
      cases k with
      | inl k₁ => simp [S_after4, mergeStk, pinv₂, emptyS, ι₂]
      | inr k₂ =>
        by_cases hk : k₂ = M₂.tm.k₁
        · subst hk; simp [S_after4, mergeStk, pinv₂, haltList, ι₂]
        · simp [S_after4, mergeStk, pinv₂, haltList, ι₂, hk]
  have hev5 : EvalsToInTime tm'.step ⟨some (Sum.inl 2), vInit, S_after4⟩
      (some (haltList tm' ((f₂ (f₁ s)).map M₂.outputAlphabet.invFun))) 1 :=
    evals_step_one _ _ _ (by rw [← hhalt_eq]; rfl)
  have hall :=
    EvalsToInTime.trans _ _ _ _ _ _ hev1
      (EvalsToInTime.trans _ _ _ _ _ _ hev2
        (EvalsToInTime.trans _ _ _ _ _ _ hev3
          (EvalsToInTime.trans _ _ _ _ _ _ hev4 hev5)))
  refine evals_weaken hall ?_
  have hq : (f₁ s).length ≤ Q₁.eval s.length := output_len_le_poly M₁ s
  have hm2 := poly_eval_mono M₂.time hq
  simp only [T, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, List.length_map, List.length_reverse]
  omega

-- Section 5: Combinator 2 — List concatenation

noncomputable def poly_append {f₁ f₂ : List Bool → List Bool}
    (M₁ : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f₁)
    (M₂ : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f₂) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun s => f₁ s ++ f₂ s) := by
  letI : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
  letI : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
  letI : Fintype M₁.tm.K := M₁.tm.kFin
  letI : Fintype M₂.tm.K := M₂.tm.kFin
  letI : Fintype M₁.tm.Λ := M₁.tm.ΛFin
  letI : Fintype M₂.tm.Λ := M₂.tm.ΛFin
  letI : Fintype M₁.tm.σ := M₁.tm.σFin
  letI : Fintype M₂.tm.σ := M₂.tm.σFin
  let Γ' : AppK M₁.tm.K M₂.tm.K → Type
    | Sum.inl _ => Bool
    | Sum.inr (Sum.inl k) => M₁.tm.Γ k
    | Sum.inr (Sum.inr k) => M₂.tm.Γ k
  let vInit : Option Bool × M₁.tm.σ × M₂.tm.σ := (none, M₁.tm.initialState, M₂.tm.initialState)
  let getB : Option Bool × M₁.tm.σ × M₂.tm.σ → Option Bool := fun v => v.1
  let setB : Option Bool × M₁.tm.σ × M₂.tm.σ → Option Bool → Option Bool × M₁.tm.σ × M₂.tm.σ :=
    fun v o => (o, v.2.1, v.2.2)
  let ι₁ : M₁.tm.K → AppK M₁.tm.K M₂.tm.K := fun k => Sum.inr (Sum.inl k)
  let pinv₁ : AppK M₁.tm.K M₂.tm.K → Option M₁.tm.K
    | Sum.inr (Sum.inl k) => some k
    | _ => none
  let ι₂ : M₂.tm.K → AppK M₁.tm.K M₂.tm.K := fun k => Sum.inr (Sum.inr k)
  let pinv₂ : AppK M₁.tm.K M₂.tm.K → Option M₂.tm.K
    | Sum.inr (Sum.inr k) => some k
    | _ => none
  let prog : Fin 7 ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ →
      Stmt Γ' (Fin 7 ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ) (Option Bool × M₁.tm.σ × M₂.tm.σ)
    | Sum.inl 0 =>
      revMoveStmt (Sum.inl K2.k0) (Sum.inl K2.k1) id id getB setB (Sum.inl 0) (Sum.inl 1)
    | Sum.inl 1 =>
      revCopy2Stmt (Sum.inl K2.k1) (ι₁ M₁.tm.k₀) (ι₂ M₂.tm.k₀) id
        M₁.inputAlphabet.symm M₂.inputAlphabet.symm getB setB
        (Sum.inl 1) (Sum.inr (Sum.inl M₁.tm.main))
    | Sum.inl 2 =>
      revMoveStmt (ι₂ M₂.tm.k₁) (Sum.inl K2.k1) M₂.outputAlphabet id getB setB
        (Sum.inl 2) (Sum.inl 3)
    | Sum.inl 3 =>
      revMoveStmt (Sum.inl K2.k1) (Sum.inl K2.k0) id id getB setB (Sum.inl 3) (Sum.inl 4)
    | Sum.inl 4 =>
      revMoveStmt (ι₁ M₁.tm.k₁) (Sum.inl K2.k1) M₁.outputAlphabet id getB setB
        (Sum.inl 4) (Sum.inl 5)
    | Sum.inl 5 =>
      revMoveStmt (Sum.inl K2.k1) (Sum.inl K2.k0) id id getB setB (Sum.inl 5) (Sum.inl 6)
    | Sum.inl 6 => halt
    | Sum.inr (Sum.inl l) =>
      embedStmtDef (Γ₂ := Γ') ι₁ (fun l' => Sum.inr (Sum.inl l')) (Sum.inr (Sum.inr M₂.tm.main))
        (fun v => v.2.1) (fun v s => (v.1, s, v.2.2)) (M₁.tm.m l)
    | Sum.inr (Sum.inr l) =>
      embedStmtDef (Γ₂ := Γ') ι₂ (fun l' => Sum.inr (Sum.inr l')) (Sum.inl 2)
        (fun v => v.2.2) (fun v s => (v.1, v.2.1, s)) (M₂.tm.m l)
  let tm' : FinTM2 :=
    { K := AppK M₁.tm.K M₂.tm.K
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := Sum.inl K2.k0
      k₁ := Sum.inl K2.k0
      Γ := Γ'
      Λ := Fin 7 ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ
      main := Sum.inl 0
      ΛFin := inferInstance
      σ := Option Bool × M₁.tm.σ × M₂.tm.σ
      initialState := vInit
      σFin := inferInstance
      Γk₀Fin := inferInstance
      m := prog }
  let Q₁ : Polynomial ℕ := outputLenPoly M₁
  let Q₂ : Polynomial ℕ := outputLenPoly M₂
  let T : Polynomial ℕ :=
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
      M₁.time + M₂.time + Polynomial.C 2 * Q₁ + Polynomial.C 2 * Q₂
  refine
    { tm := tm'
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := T
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  let S0 : ∀ k : AppK M₁.tm.K M₂.tm.K, List (Γ' k) := (initList tm' s).stk
  have hS0_0 : S0 (Sum.inl K2.k0) = s := by simp [S0, initList, tm']
  have hS0_1 : S0 (Sum.inl K2.k1) = [] := by simp [S0, initList, tm']
  have hev0 := evals_revMove prog (Sum.inl K2.k0) (Sum.inl K2.k1) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 0) (Sum.inl 1) rfl
    vInit rfl s [] S0 hS0_0 hS0_1
  let S1 := Function.update (Function.update S0 (Sum.inl K2.k0) []) (Sum.inl K2.k1)
    ((s.map (fun x => id (id x))).reverse ++ [])
  have hS1_1 : S1 (Sum.inl K2.k1) = s.reverse := by simp [S1]
  have hS1_i1 : S1 (ι₁ M₁.tm.k₀) = [] := by
    simp [S1, S0, initList, tm', ι₁]
  have hS1_i2 : S1 (ι₂ M₂.tm.k₀) = [] := by
    simp [S1, S0, initList, tm', ι₂]
  have hev1 := evals_revCopy2 prog (Sum.inl K2.k1) (ι₁ M₁.tm.k₀) (ι₂ M₂.tm.k₀)
    (by simp [ι₁]) (by simp [ι₂]) (by simp [ι₁, ι₂])
    id M₁.inputAlphabet.symm M₂.inputAlphabet.symm getB setB
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
    (Sum.inl 1) (Sum.inr (Sum.inl M₁.tm.main)) rfl
    vInit rfl s.reverse [] [] S1 hS1_1 hS1_i1 hS1_i2
  let S2 := Function.update
    (Function.update (Function.update S1 (Sum.inl K2.k1) []) (ι₁ M₁.tm.k₀)
      ((s.reverse.map M₁.inputAlphabet.symm).reverse ++ []))
    (ι₂ M₂.tm.k₀) ((s.reverse.map M₂.inputAlphabet.symm).reverse ++ [])
  let S_base1 : ∀ k : AppK M₁.tm.K M₂.tm.K, List (Γ' k) :=
    mergeStk (Γ₂ := Γ') ι₂ pinv₂ (fun _ => []) (initList M₂.tm (s.map M₂.inputAlphabet.invFun)).stk
  have hS2_eq : S2 =
      mergeStk (Γ₂ := Γ') ι₁ pinv₁ S_base1 (initList M₁.tm (s.map M₁.inputAlphabet.invFun)).stk := by
    funext k
    cases k with
    | inl i =>
      cases i <;>
        simp [S2, S1, S0, S_base1, initList, tm', mergeStk, pinv₁, pinv₂, ι₁, ι₂]
    | inr k =>
      cases k with
      | inl k₁ =>
        by_cases hk : k₁ = M₁.tm.k₀
        · subst hk
          simp [S2, ι₁, ι₂, mergeStk, pinv₁, initList, List.map_reverse,
            Equiv.invFun_as_coe]
        · simp [S2, S1, S0, initList, tm', mergeStk, pinv₁, ι₁, ι₂, hk]
      | inr k₂ =>
        by_cases hk : k₂ = M₂.tm.k₀
        · subst hk
          simp [S2, S_base1, ι₁, ι₂, mergeStk, pinv₁, pinv₂, initList,
            List.map_reverse, Equiv.invFun_as_coe]
        · simp [S2, S1, S0, S_base1, initList, tm', mergeStk, pinv₁, pinv₂,
            ι₁, ι₂, hk]
  have hm1 := M₁.outputsFun s
  have hrun1_raw := iter_embedStmtDef (Γ₂ := Γ') ι₁ pinv₁ (fun _ => rfl)
    (fun k k₁ hk => by cases k with | inl _ => cases hk | inr k => cases k with | inl k' => simp [pinv₁] at hk; subst hk; rfl | inr _ => cases hk)
    (fun l => Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr M₂.tm.main))
    (fun v => v.2.1) (fun v s => (v.1, s, v.2.2))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    M₁.tm.m prog (fun _ => rfl) vInit S_base1 hm1.steps
    (initList M₁.tm (s.map M₁.inputAlphabet.invFun))
    (haltList M₁.tm ((f₁ s).map M₁.outputAlphabet.invFun))
    hm1.evals_in_steps
  let S3 : ∀ k : AppK M₁.tm.K M₂.tm.K, List (Γ' k) :=
    mergeStk (Γ₂ := Γ') ι₁ pinv₁ S_base1 (haltList M₁.tm ((f₁ s).map M₁.outputAlphabet.invFun)).stk
  have hev2 : EvalsToInTime tm'.step ⟨some (Sum.inr (Sum.inl M₁.tm.main)), vInit, S2⟩
      (some ⟨some (Sum.inr (Sum.inr M₂.tm.main)), vInit, S3⟩) (M₁.time.eval s.length) :=
    { steps := hm1.steps
      evals_in_steps := by rw [hS2_eq]; exact hrun1_raw
      steps_le_m := hm1.steps_le_m }
  let S_base2 : ∀ k : AppK M₁.tm.K M₂.tm.K, List (Γ' k) :=
    mergeStk (Γ₂ := Γ') ι₁ pinv₁ (fun _ => []) (haltList M₁.tm ((f₁ s).map M₁.outputAlphabet.invFun)).stk
  have hS3_eq : S3 =
      mergeStk (Γ₂ := Γ') ι₂ pinv₂ S_base2 (initList M₂.tm (s.map M₂.inputAlphabet.invFun)).stk := by
    funext k
    cases k with
    | inl i => simp [S3, S_base1, S_base2, mergeStk, pinv₁, pinv₂]
    | inr k =>
      cases k with
      | inl k₁ => simp [S3, S_base2, mergeStk, pinv₁, pinv₂, ι₁]
      | inr k₂ => simp [S3, S_base1, mergeStk, pinv₁, pinv₂, ι₁, ι₂]
  have hm2 := M₂.outputsFun s
  have hrun2_raw := iter_embedStmtDef (Γ₂ := Γ') ι₂ pinv₂ (fun _ => rfl)
    (fun k k₂ hk => by cases k with | inl _ => cases hk | inr k => cases k with | inl _ => cases hk | inr k' => simp [pinv₂] at hk; subst hk; rfl)
    (fun l => Sum.inr (Sum.inr l)) (Sum.inl 2)
    (fun v => v.2.2) (fun v s => (v.1, v.2.1, s))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    M₂.tm.m prog (fun _ => rfl) vInit S_base2 hm2.steps
    (initList M₂.tm (s.map M₂.inputAlphabet.invFun))
    (haltList M₂.tm ((f₂ s).map M₂.outputAlphabet.invFun))
    hm2.evals_in_steps
  let S4 : ∀ k : AppK M₁.tm.K M₂.tm.K, List (Γ' k) :=
    mergeStk (Γ₂ := Γ') ι₂ pinv₂ S_base2 (haltList M₂.tm ((f₂ s).map M₂.outputAlphabet.invFun)).stk
  have hev3 : EvalsToInTime tm'.step ⟨some (Sum.inr (Sum.inr M₂.tm.main)), vInit, S3⟩
      (some ⟨some (Sum.inl 2), vInit, S4⟩) (M₂.time.eval s.length) :=
    { steps := hm2.steps
      evals_in_steps := by rw [hS3_eq]; exact hrun2_raw
      steps_le_m := hm2.steps_le_m }
  have hS4_o2 : S4 (ι₂ M₂.tm.k₁) = (f₂ s).map M₂.outputAlphabet.invFun := by
    simp [S4, mergeStk_apply (Γ₂ := Γ') ι₂ pinv₂ (fun _ => rfl), haltList]
  have hS4_1 : S4 (Sum.inl K2.k1) = [] := by simp [S4, S_base2, mergeStk, pinv₁, pinv₂]
  have hev4 := evals_revMove prog (ι₂ M₂.tm.k₁) (Sum.inl K2.k1) (by simp [ι₂])
    M₂.outputAlphabet id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 2) (Sum.inl 3) rfl
    vInit rfl ((f₂ s).map M₂.outputAlphabet.invFun) [] S4 hS4_o2 hS4_1
  let S5 := Function.update (Function.update S4 (ι₂ M₂.tm.k₁) []) (Sum.inl K2.k1)
    ((((f₂ s).map M₂.outputAlphabet.invFun).map (fun x => id (M₂.outputAlphabet x))).reverse ++ [])
  have hS5_1 : S5 (Sum.inl K2.k1) = (f₂ s).reverse := by
    simp [S5, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
  have hS5_0 : S5 (Sum.inl K2.k0) = [] := by
    simp [S5, S4, S_base2, mergeStk, pinv₁, pinv₂, ι₂]
  have hev5 := evals_revMove prog (Sum.inl K2.k1) (Sum.inl K2.k0) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 3) (Sum.inl 4) rfl
    vInit rfl (f₂ s).reverse [] S5 hS5_1 hS5_0
  let S6 := Function.update (Function.update S5 (Sum.inl K2.k1) []) (Sum.inl K2.k0)
    (((f₂ s).reverse.map (fun x => id (id x))).reverse ++ [])
  have hS6_o1 : S6 (ι₁ M₁.tm.k₁) = (f₁ s).map M₁.outputAlphabet.invFun := by
    simp [S6, S5, S4, S_base2, mergeStk, pinv₁, pinv₂, haltList, ι₁, ι₂]
  have hS6_1 : S6 (Sum.inl K2.k1) = [] := by simp [S6]
  have hev6 := evals_revMove prog (ι₁ M₁.tm.k₁) (Sum.inl K2.k1) (by simp [ι₁])
    M₁.outputAlphabet id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 4) (Sum.inl 5) rfl
    vInit rfl ((f₁ s).map M₁.outputAlphabet.invFun) [] S6 hS6_o1 hS6_1
  let S7 := Function.update (Function.update S6 (ι₁ M₁.tm.k₁) []) (Sum.inl K2.k1)
    ((((f₁ s).map M₁.outputAlphabet.invFun).map (fun x => id (M₁.outputAlphabet x))).reverse ++ [])
  have hS7_1 : S7 (Sum.inl K2.k1) = (f₁ s).reverse := by
    simp [S7, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
  have hS7_0 : S7 (Sum.inl K2.k0) = f₂ s := by
    simp [S7, S6, ι₁]
  have hev7 := evals_revMove prog (Sum.inl K2.k1) (Sum.inl K2.k0) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 5) (Sum.inl 6) rfl
    vInit rfl (f₁ s).reverse (f₂ s) S7 hS7_1 hS7_0
  let S8 := Function.update (Function.update S7 (Sum.inl K2.k1) []) (Sum.inl K2.k0)
    (((f₁ s).reverse.map (fun x => id (id x))).reverse ++ f₂ s)
  have hhalt_eq : (⟨none, vInit, S8⟩ : tm'.Cfg) = haltList tm' (f₁ s ++ f₂ s) := by
    dsimp only [haltList, tm', vInit]
    congr 1
    funext k
    cases k with
    | inl i =>
      cases i <;> simp [S8]
    | inr k =>
      cases k with
      | inl k₁ =>
        by_cases hk : k₁ = M₁.tm.k₁
        · subst hk; simp [S8, S7, ι₁]
        · simp [S8, S7, S6, S5, S4, S_base2,
            mergeStk, pinv₁, pinv₂, haltList, ι₁, ι₂, hk]
      | inr k₂ =>
        by_cases hk : k₂ = M₂.tm.k₁
        · subst hk; simp [S8, S7, S6, S5, ι₁, ι₂]
        · simp [S8, S7, S6, S5, S4,
            mergeStk, pinv₂, haltList, ι₁, ι₂, hk]
  have hev8 : EvalsToInTime tm'.step ⟨some (Sum.inl 6), vInit, S8⟩
      (some (haltList tm' (f₁ s ++ f₂ s))) 1 :=
    evals_step_one _ _ _ (by rw [← hhalt_eq]; rfl)
  have hall :=
    EvalsToInTime.trans _ _ _ _ _ _ hev0
      (EvalsToInTime.trans _ _ _ _ _ _ hev1
        (EvalsToInTime.trans _ _ _ _ _ _ hev2
          (EvalsToInTime.trans _ _ _ _ _ _ hev3
            (EvalsToInTime.trans _ _ _ _ _ _ hev4
              (EvalsToInTime.trans _ _ _ _ _ _ hev5
                (EvalsToInTime.trans _ _ _ _ _ _ hev6
                  (EvalsToInTime.trans _ _ _ _ _ _ hev7 hev8)))))))
  refine evals_weaken hall ?_
  have h1 : (f₁ s).length ≤ Q₁.eval s.length := output_len_le_poly M₁ s
  have h2 : (f₂ s).length ≤ Q₂.eval s.length := output_len_le_poly M₂ s
  simp only [T, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, List.length_map, List.length_reverse]
  omega

-- Section 6: Combinator 3 — Constant-equality branching

def checkConstStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src : K) (toB : Γ src → Bool)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (c : List Bool) (chkL : Fin (c.length + 1) → Λ) (thenL elseL drainL : Λ)
    (i : Fin (c.length + 1)) : Stmt Γ Λ σ :=
  if hi : i.val < c.length then
    pop src (fun v o => setB v (o.map toB))
      (branch (fun v => getB v == some (c.get ⟨i.val, hi⟩))
        (load (fun v => setB v none) (goto (fun _ => chkL ⟨i.val + 1, by omega⟩)))
        (branch (fun v => (getB v).isSome)
          (load (fun v => setB v none) (goto (fun _ => drainL)))
          (goto (fun _ => elseL))))
  else
    pop src (fun v o => setB v (o.map toB))
      (branch (fun v => (getB v).isSome)
        (load (fun v => setB v none) (goto (fun _ => drainL)))
        (goto (fun _ => thenL)))

def evals_checkConst {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (src : K) (toB : Γ src → Bool)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (hgs : ∀ v o, getB (setB v o) = o)
    (hss : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hsn : ∀ v, getB v = none → setB v none = v)
    (c : List Bool) (chkL : Fin (c.length + 1) → Λ) (thenL elseL drainL : Λ)
    (hMchk : ∀ i, M (chkL i) = checkConstStmt src toB getB setB c chkL thenL elseL drainL i)
    (hMdrain : M drainL = drainStmt src toB getB setB drainL elseL)
    (v : σ) (hv : getB v = none)
    (i : ℕ) (hi : i ≤ c.length) (L : List (Γ src)) (S : ∀ k, List (Γ k)) (hS : S src = L) :
    EvalsToInTime (TM2.step M)
      ⟨some (chkL ⟨i, Nat.lt_succ_of_le hi⟩), v, S⟩
      (some ⟨some (if L.map toB = c.drop i then thenL else elseL), v, Function.update S src []⟩)
      (L.length + 2) := by
  induction k_rem : c.length - i generalizing i L S with
  | zero =>
    have hieq : i = c.length := by omega
    subst hieq
    have hdrop : c.drop c.length = [] := List.drop_length
    cases L with
    | nil =>
      have hstep : TM2.step M ⟨some (chkL ⟨c.length, Nat.lt_succ_self _⟩), v, S⟩ =
          some ⟨some thenL, v, S⟩ := by
        simp [TM2.step, hMchk, checkConstStmt, hS, hsn v hv, hv, Function.update_eq_self_iff]
      have hupd : Function.update S src [] = S := by
        rw [Function.update_eq_self_iff]; exact hS.symm
      simp only [List.map_nil, hdrop, ite_true, hupd]
      exact evals_weaken (evals_step_one _ _ _ hstep) (by omega)
    | cons a t =>
      let S1 := Function.update S src t
      have hstep : TM2.step M ⟨some (chkL ⟨c.length, Nat.lt_succ_self _⟩), v, S⟩ =
          some ⟨some drainL, v, S1⟩ := by
        have ha : (S src).head? = some a := by simp [hS]
        have ht : (S src).tail = t := by simp [hS]
        simp [TM2.step, hMchk, checkConstStmt, ha, ht, hgs, hss, hsn v hv, S1]
      have hdrain := evals_drain M src toB getB setB hgs hss hsn drainL elseL hMdrain v hv t S1 (by simp [S1])
      have hfin : Function.update S1 src [] = Function.update S src [] := by simp [S1]
      rw [hfin] at hdrain
      simp only [List.map_cons, hdrop, reduceCtorEq, ite_false]
      exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hdrain)
        (by simp only [List.length_cons]; omega)
  | succ rem ih =>
    have hilt : i < c.length := by omega
    have hdrop : c.drop i = c.get ⟨i, hilt⟩ :: c.drop (i + 1) := list_drop_eq_cons c i hilt
    cases L with
    | nil =>
      have hstep : TM2.step M ⟨some (chkL ⟨i, Nat.lt_succ_of_le hi⟩), v, S⟩ =
          some ⟨some elseL, v, S⟩ := by
        simp [TM2.step, hMchk, checkConstStmt, hilt, hS, hsn v hv, hv, Function.update_eq_self_iff]
      have hupd : Function.update S src [] = S := by
        rw [Function.update_eq_self_iff]; exact hS.symm
      simp only [List.map_nil, hdrop, reduceCtorEq, ite_false, hupd]
      exact evals_weaken (evals_step_one _ _ _ hstep) (by omega)
    | cons a t =>
      let S1 := Function.update S src t
      by_cases hmatch : toB a = c.get ⟨i, hilt⟩
      · have hstep : TM2.step M ⟨some (chkL ⟨i, Nat.lt_succ_of_le hi⟩), v, S⟩ =
            some ⟨some (chkL ⟨i + 1, by omega⟩), v, S1⟩ := by
          have ha : (S src).head? = some a := by simp [hS]
          have ht : (S src).tail = t := by simp [hS]
          simp [TM2.step, hMchk, checkConstStmt, hilt, ha, ht, hgs, hss, hsn v hv, hmatch, S1]
        have hrest := ih (i + 1) (by omega) t S1 (by simp [S1]) (by omega)
        have hfin : Function.update S1 src [] = Function.update S src [] := by simp [S1]
        rw [hfin] at hrest
        have hiff : ((a :: t).map toB = c.drop i) ↔ (t.map toB = c.drop (i + 1)) := by
          rw [List.map_cons, hdrop, hmatch, List.cons.injEq]
          simp
        simp only [hiff]
        exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hrest)
          (by simp only [List.length_cons]; omega)
      · have hbeq : (toB a == c.get ⟨i, hilt⟩) = false := by
          rw [beq_eq_false_iff_ne]
          exact hmatch
        rw [List.get_eq_getElem] at hbeq
        have hstep : TM2.step M ⟨some (chkL ⟨i, Nat.lt_succ_of_le hi⟩), v, S⟩ =
            some ⟨some drainL, v, S1⟩ := by
          have ha : (S src).head? = some a := by simp [hS]
          have ht : (S src).tail = t := by simp [hS]
          simp [TM2.step, hMchk, checkConstStmt, hilt, ha, ht, hgs, hss, hsn v hv, hbeq, S1]
        have hdrain := evals_drain M src toB getB setB hgs hss hsn drainL elseL hMdrain v hv t S1 (by simp [S1])
        have hfin : Function.update S1 src [] = Function.update S src [] := by simp [S1]
        rw [hfin] at hdrain
        have hne_list : (a :: t).map toB ≠ c.drop i := by
          rw [List.map_cons, hdrop]; intro heq; exact hmatch (List.cons.inj heq).1
        rw [if_neg hne_list]
        exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hdrain)
          (by simp only [List.length_cons]; omega)

noncomputable def poly_ite_eq_const (c : List Bool) {fc ft fe : List Bool → List Bool}
    (Mc : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) fc)
    (Mt : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ft)
    (Me : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) fe) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun s => if fc s = c then ft s else fe s) := by
  letI : DecidableEq Mc.tm.K := Mc.tm.kDecidableEq
  letI : DecidableEq Mt.tm.K := Mt.tm.kDecidableEq
  letI : DecidableEq Me.tm.K := Me.tm.kDecidableEq
  letI : Fintype Mc.tm.K := Mc.tm.kFin
  letI : Fintype Mt.tm.K := Mt.tm.kFin
  letI : Fintype Me.tm.K := Me.tm.kFin
  letI : Fintype Mc.tm.Λ := Mc.tm.ΛFin
  letI : Fintype Mt.tm.Λ := Mt.tm.ΛFin
  letI : Fintype Me.tm.Λ := Me.tm.ΛFin
  letI : Fintype Mc.tm.σ := Mc.tm.σFin
  letI : Fintype Mt.tm.σ := Mt.tm.σFin
  letI : Fintype Me.tm.σ := Me.tm.σFin
  let Γ' : IteK Mc.tm.K Mt.tm.K Me.tm.K → Type
    | Sum.inl _ => Bool
    | Sum.inr (Sum.inl k) => Mc.tm.Γ k
    | Sum.inr (Sum.inr (Sum.inl k)) => Mt.tm.Γ k
    | Sum.inr (Sum.inr (Sum.inr k)) => Me.tm.Γ k
  let vInit : Option Bool × Mc.tm.σ × Mt.tm.σ × Me.tm.σ :=
    (none, Mc.tm.initialState, Mt.tm.initialState, Me.tm.initialState)
  let getB : Option Bool × Mc.tm.σ × Mt.tm.σ × Me.tm.σ → Option Bool := fun v => v.1
  let setB : Option Bool × Mc.tm.σ × Mt.tm.σ × Me.tm.σ → Option Bool →
      Option Bool × Mc.tm.σ × Mt.tm.σ × Me.tm.σ :=
    fun v o => (o, v.2.1, v.2.2.1, v.2.2.2)
  let ιc : Mc.tm.K → IteK Mc.tm.K Mt.tm.K Me.tm.K := fun k => Sum.inr (Sum.inl k)
  let pinvc : IteK Mc.tm.K Mt.tm.K Me.tm.K → Option Mc.tm.K
    | Sum.inr (Sum.inl k) => some k
    | _ => none
  let ιt : Mt.tm.K → IteK Mc.tm.K Mt.tm.K Me.tm.K := fun k => Sum.inr (Sum.inr (Sum.inl k))
  let pinvt : IteK Mc.tm.K Mt.tm.K Me.tm.K → Option Mt.tm.K
    | Sum.inr (Sum.inr (Sum.inl k)) => some k
    | _ => none
  let ιe : Me.tm.K → IteK Mc.tm.K Mt.tm.K Me.tm.K := fun k => Sum.inr (Sum.inr (Sum.inr k))
  let pinve : IteK Mc.tm.K Mt.tm.K Me.tm.K → Option Me.tm.K
    | Sum.inr (Sum.inr (Sum.inr k)) => some k
    | _ => none
  let chkL : Fin (c.length + 1) → Fin 12 ⊕ Fin (c.length + 1) ⊕ Mc.tm.Λ ⊕ Mt.tm.Λ ⊕ Me.tm.Λ :=
    fun i => Sum.inr (Sum.inl i)
  let jMc : Mc.tm.Λ → Fin 12 ⊕ Fin (c.length + 1) ⊕ Mc.tm.Λ ⊕ Mt.tm.Λ ⊕ Me.tm.Λ :=
    fun l => Sum.inr (Sum.inr (Sum.inl l))
  let jMt : Mt.tm.Λ → Fin 12 ⊕ Fin (c.length + 1) ⊕ Mc.tm.Λ ⊕ Mt.tm.Λ ⊕ Me.tm.Λ :=
    fun l => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
  let jMe : Me.tm.Λ → Fin 12 ⊕ Fin (c.length + 1) ⊕ Mc.tm.Λ ⊕ Mt.tm.Λ ⊕ Me.tm.Λ :=
    fun l => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))
  let prog : Fin 12 ⊕ Fin (c.length + 1) ⊕ Mc.tm.Λ ⊕ Mt.tm.Λ ⊕ Me.tm.Λ →
      Stmt Γ' (Fin 12 ⊕ Fin (c.length + 1) ⊕ Mc.tm.Λ ⊕ Mt.tm.Λ ⊕ Me.tm.Λ)
        (Option Bool × Mc.tm.σ × Mt.tm.σ × Me.tm.σ)
    | Sum.inl 0 =>
      revMoveStmt (Sum.inl K3.k0) (Sum.inl K3.k1) id id getB setB (Sum.inl 0) (Sum.inl 1)
    | Sum.inl 1 =>
      revCopy2Stmt (Sum.inl K3.k1) (ιc Mc.tm.k₀) (Sum.inl K3.k2) id
        Mc.inputAlphabet.symm id getB setB (Sum.inl 1) (jMc Mc.tm.main)
    | Sum.inl 2 =>
      drainStmt (ιc Mc.tm.k₁) Mc.outputAlphabet getB setB (Sum.inl 2) (Sum.inl 7)
    | Sum.inl 3 =>
      revMoveStmt (Sum.inl K3.k2) (Sum.inl K3.k1) id id getB setB (Sum.inl 3) (Sum.inl 4)
    | Sum.inl 4 =>
      revMoveStmt (Sum.inl K3.k1) (ιt Mt.tm.k₀) id Mt.inputAlphabet.symm getB setB
        (Sum.inl 4) (jMt Mt.tm.main)
    | Sum.inl 5 =>
      revMoveStmt (ιt Mt.tm.k₁) (Sum.inl K3.k1) Mt.outputAlphabet id getB setB
        (Sum.inl 5) (Sum.inl 6)
    | Sum.inl 6 =>
      revMoveStmt (Sum.inl K3.k1) (Sum.inl K3.k0) id id getB setB (Sum.inl 6) (Sum.inl 11)
    | Sum.inl 7 =>
      revMoveStmt (Sum.inl K3.k2) (Sum.inl K3.k1) id id getB setB (Sum.inl 7) (Sum.inl 8)
    | Sum.inl 8 =>
      revMoveStmt (Sum.inl K3.k1) (ιe Me.tm.k₀) id Me.inputAlphabet.symm getB setB
        (Sum.inl 8) (jMe Me.tm.main)
    | Sum.inl 9 =>
      revMoveStmt (ιe Me.tm.k₁) (Sum.inl K3.k1) Me.outputAlphabet id getB setB
        (Sum.inl 9) (Sum.inl 10)
    | Sum.inl 10 =>
      revMoveStmt (Sum.inl K3.k1) (Sum.inl K3.k0) id id getB setB (Sum.inl 10) (Sum.inl 11)
    | Sum.inl 11 => halt
    | Sum.inr (Sum.inl i) =>
      checkConstStmt (ιc Mc.tm.k₁) Mc.outputAlphabet getB setB c chkL
        (Sum.inl 3) (Sum.inl 7) (Sum.inl 2) i
    | Sum.inr (Sum.inr (Sum.inl l)) =>
      embedStmtDef (Γ₂ := Γ') ιc jMc (chkL ⟨0, Nat.zero_lt_succ _⟩)
        (fun v => v.2.1) (fun v s => (v.1, s, v.2.2.1, v.2.2.2)) (Mc.tm.m l)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) =>
      embedStmtDef (Γ₂ := Γ') ιt jMt (Sum.inl 5)
        (fun v => v.2.2.1) (fun v s => (v.1, v.2.1, s, v.2.2.2)) (Mt.tm.m l)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) =>
      embedStmtDef (Γ₂ := Γ') ιe jMe (Sum.inl 9)
        (fun v => v.2.2.2) (fun v s => (v.1, v.2.1, v.2.2.1, s)) (Me.tm.m l)
  let tm' : FinTM2 :=
    { K := IteK Mc.tm.K Mt.tm.K Me.tm.K
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := Sum.inl K3.k0
      k₁ := Sum.inl K3.k0
      Γ := Γ'
      Λ := Fin 12 ⊕ Fin (c.length + 1) ⊕ Mc.tm.Λ ⊕ Mt.tm.Λ ⊕ Me.tm.Λ
      main := Sum.inl 0
      ΛFin := inferInstance
      σ := Option Bool × Mc.tm.σ × Mt.tm.σ × Me.tm.σ
      initialState := vInit
      σFin := inferInstance
      Γk₀Fin := inferInstance
      m := prog }
  let Qc : Polynomial ℕ := outputLenPoly Mc
  let Qt : Polynomial ℕ := outputLenPoly Mt
  let Qe : Polynomial ℕ := outputLenPoly Me
  let T : Polynomial ℕ :=
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 15) +
      Mc.time + Mt.time + Me.time + Qc + Polynomial.C 2 * Qt + Polynomial.C 2 * Qe
  refine
    { tm := tm'
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := T
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  let S0 : ∀ k : IteK Mc.tm.K Mt.tm.K Me.tm.K, List (Γ' k) := (initList tm' s).stk
  have hev0 := evals_revMove prog (Sum.inl K3.k0) (Sum.inl K3.k1) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 0) (Sum.inl 1) rfl
    vInit rfl s [] S0 (by simp [S0, initList, tm']) (by simp [S0, initList, tm'])
  let S1 := Function.update (Function.update S0 (Sum.inl K3.k0) []) (Sum.inl K3.k1)
    ((s.map (fun x => id (id x))).reverse ++ [])
  have hev1 := evals_revCopy2 prog (Sum.inl K3.k1) (ιc Mc.tm.k₀) (Sum.inl K3.k2)
    (by simp [ιc]) (by simp) (by simp [ιc])
    id Mc.inputAlphabet.symm id getB setB
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
    (Sum.inl 1) (jMc Mc.tm.main) rfl
    vInit rfl s.reverse [] [] S1 (by simp [S1])
    (by simp [S1, S0, initList, tm', ιc])
    (by simp [S1, S0, initList, tm'])
  let S2 := Function.update
    (Function.update (Function.update S1 (Sum.inl K3.k1) []) (ιc Mc.tm.k₀)
      ((s.reverse.map Mc.inputAlphabet.symm).reverse ++ []))
    (Sum.inl K3.k2) ((s.reverse.map id).reverse ++ [])
  let S_saved : ∀ k : IteK Mc.tm.K Mt.tm.K Me.tm.K, List (Γ' k) :=
    Function.update (fun _ => []) (Sum.inl K3.k2) s
  have hS2_eq : S2 =
      mergeStk (Γ₂ := Γ') ιc pinvc S_saved (initList Mc.tm (s.map Mc.inputAlphabet.invFun)).stk := by
    funext k
    cases k with
    | inl i =>
      cases i <;>
        simp [S2, S1, S0, S_saved, initList, tm', mergeStk, pinvc, ιc]
    | inr k =>
      cases k with
      | inl kc =>
        by_cases hk : kc = Mc.tm.k₀
        · subst hk
          simp [S2, ιc, mergeStk, pinvc, initList, List.map_reverse,
            Equiv.invFun_as_coe]
        · simp [S2, S1, S0, initList, tm', mergeStk, pinvc, ιc, hk]
      | inr k' =>
        simp [S2, S1, S0, S_saved, initList, tm', mergeStk, pinvc, ιc]
  have hmc := Mc.outputsFun s
  have hrunc := iter_embedStmtDef (Γ₂ := Γ') ιc pinvc (fun _ => rfl)
    (fun k kc hk => by cases k with | inl _ => cases hk | inr k => cases k with | inl k' => simp [pinvc] at hk; subst hk; rfl | inr _ => cases hk)
    jMc (chkL ⟨0, Nat.zero_lt_succ _⟩)
    (fun v => v.2.1) (fun v s => (v.1, s, v.2.2.1, v.2.2.2))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    Mc.tm.m prog (fun _ => rfl) vInit S_saved hmc.steps
    (initList Mc.tm (s.map Mc.inputAlphabet.invFun))
    (haltList Mc.tm ((fc s).map Mc.outputAlphabet.invFun))
    hmc.evals_in_steps
  let S3 : ∀ k : IteK Mc.tm.K Mt.tm.K Me.tm.K, List (Γ' k) :=
    mergeStk (Γ₂ := Γ') ιc pinvc S_saved (haltList Mc.tm ((fc s).map Mc.outputAlphabet.invFun)).stk
  have hev2 : EvalsToInTime tm'.step ⟨some (jMc Mc.tm.main), vInit, S2⟩
      (some ⟨some (chkL ⟨0, Nat.zero_lt_succ _⟩), vInit, S3⟩) (Mc.time.eval s.length) :=
    { steps := hmc.steps
      evals_in_steps := by rw [hS2_eq]; exact hrunc
      steps_le_m := hmc.steps_le_m }
  have hS3_out : S3 (ιc Mc.tm.k₁) = (fc s).map Mc.outputAlphabet.invFun := by
    simp [S3, mergeStk_apply (Γ₂ := Γ') ιc pinvc (fun _ => rfl), haltList]
  have hev3 := evals_checkConst prog (ιc Mc.tm.k₁) Mc.outputAlphabet getB setB
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
    c chkL (Sum.inl 3) (Sum.inl 7) (Sum.inl 2)
    (fun _ => rfl) rfl vInit rfl 0 (Nat.zero_le _)
    ((fc s).map Mc.outputAlphabet.invFun) S3 hS3_out
  have hS3_clear : Function.update S3 (ιc Mc.tm.k₁) [] = S_saved := by
    funext k
    cases k with
    | inl i => simp [S3, S_saved, mergeStk, pinvc, ιc]
    | inr k =>
      cases k with
      | inl kc =>
        by_cases hk : kc = Mc.tm.k₁
        · subst hk; simp [S_saved, ιc]
        · simp [S3, S_saved, mergeStk, pinvc, haltList, ιc, hk]
      | inr k' => simp [S3, S_saved, mergeStk, pinvc, ιc]
  have hmap_fc : ((fc s).map Mc.outputAlphabet.invFun).map Mc.outputAlphabet = fc s := by
    simp [List.map_map, Function.comp_def, Equiv.invFun_as_coe]
  rw [hS3_clear, hmap_fc, List.drop_zero] at hev3
  by_cases hcond : fc s = c
  · rw [if_pos hcond] at hev3 ⊢
    have hev4 := evals_revMove prog (Sum.inl K3.k2) (Sum.inl K3.k1) (by simp)
      id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 3) (Sum.inl 4) rfl
      vInit rfl s [] S_saved (by simp [S_saved]) (by simp [S_saved])
    let St1 := Function.update (Function.update S_saved (Sum.inl K3.k2) []) (Sum.inl K3.k1)
      ((s.map (fun x => id (id x))).reverse ++ [])
    have hev5 := evals_revMove prog (Sum.inl K3.k1) (ιt Mt.tm.k₀) (by simp [ιt])
      id Mt.inputAlphabet.symm getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 4) (jMt Mt.tm.main) rfl
      vInit rfl s.reverse [] St1 (by simp [St1])
      (by simp [St1, S_saved, ιt])
    let St2 := Function.update (Function.update St1 (Sum.inl K3.k1) []) (ιt Mt.tm.k₀)
      ((s.reverse.map (fun x => Mt.inputAlphabet.symm (id x))).reverse ++ [])
    have hSt2_eq : St2 =
        mergeStk (Γ₂ := Γ') ιt pinvt (fun _ => []) (initList Mt.tm (s.map Mt.inputAlphabet.invFun)).stk := by
      funext k
      cases k with
      | inl i =>
        cases i <;> simp [St2, St1, S_saved, mergeStk, pinvt, ιt]
      | inr k =>
        cases k with
        | inl kc => simp [St2, St1, S_saved, mergeStk, pinvt, ιt]
        | inr k' =>
          cases k' with
          | inl kt =>
            by_cases hk : kt = Mt.tm.k₀
            · subst hk
              simp [St2, ιt, mergeStk, pinvt, initList, List.map_reverse,
                Equiv.invFun_as_coe]
            · simp [St2, St1, S_saved, mergeStk, pinvt, initList, ιt, hk]
          | inr ke => simp [St2, St1, S_saved, mergeStk, pinvt, ιt]
    have hmt := Mt.outputsFun s
    have hrunt := iter_embedStmtDef (Γ₂ := Γ') ιt pinvt (fun _ => rfl)
      (fun k kt hk => by cases k with | inl _ => cases hk | inr k => cases k with | inl _ => cases hk | inr k' => cases k' with | inl k'' => simp [pinvt] at hk; subst hk; rfl | inr _ => cases hk)
      jMt (Sum.inl 5)
      (fun v => v.2.2.1) (fun v s => (v.1, v.2.1, s, v.2.2.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      Mt.tm.m prog (fun _ => rfl) vInit (fun _ => []) hmt.steps
      (initList Mt.tm (s.map Mt.inputAlphabet.invFun))
      (haltList Mt.tm ((ft s).map Mt.outputAlphabet.invFun))
      hmt.evals_in_steps
    let St3 : ∀ k : IteK Mc.tm.K Mt.tm.K Me.tm.K, List (Γ' k) :=
      mergeStk (Γ₂ := Γ') ιt pinvt (fun _ => []) (haltList Mt.tm ((ft s).map Mt.outputAlphabet.invFun)).stk
    have hev6 : EvalsToInTime tm'.step ⟨some (jMt Mt.tm.main), vInit, St2⟩
        (some ⟨some (Sum.inl 5), vInit, St3⟩) (Mt.time.eval s.length) :=
      { steps := hmt.steps
        evals_in_steps := by rw [hSt2_eq]; exact hrunt
        steps_le_m := hmt.steps_le_m }
    have hev7 := evals_revMove prog (ιt Mt.tm.k₁) (Sum.inl K3.k1) (by simp [ιt])
      Mt.outputAlphabet id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 5) (Sum.inl 6) rfl
      vInit rfl ((ft s).map Mt.outputAlphabet.invFun) [] St3
      (by simp [St3, mergeStk_apply (Γ₂ := Γ') ιt pinvt (fun _ => rfl), haltList])
      (by simp [St3, mergeStk, pinvt])
    let St4 := Function.update (Function.update St3 (ιt Mt.tm.k₁) []) (Sum.inl K3.k1)
      ((((ft s).map Mt.outputAlphabet.invFun).map (fun x => id (Mt.outputAlphabet x))).reverse ++ [])
    have hev8 := evals_revMove prog (Sum.inl K3.k1) (Sum.inl K3.k0) (by simp)
      id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 6) (Sum.inl 11) rfl
      vInit rfl (ft s).reverse [] St4
      (by simp [St4, List.map_map, Function.comp_def, Equiv.invFun_as_coe])
      (by simp [St4, St3, mergeStk, pinvt, ιt])
    let St5 := Function.update (Function.update St4 (Sum.inl K3.k1) []) (Sum.inl K3.k0)
      (((ft s).reverse.map (fun x => id (id x))).reverse ++ [])
    have hhalt : (⟨none, vInit, St5⟩ : tm'.Cfg) = haltList tm' (ft s) := by
      dsimp only [haltList, tm', vInit]
      congr 1; funext k
      cases k with
      | inl i =>
        cases i <;> simp [St5, St4, St3, mergeStk, pinvt, ιt]
      | inr k =>
        cases k with
        | inl kc => simp [St5, St4, St3, mergeStk, pinvt, ιt]
        | inr k' =>
          cases k' with
          | inl kt =>
            by_cases hk : kt = Mt.tm.k₁
            · subst hk; simp [St5, St4, ιt]
            · simp [St5, St4, St3, mergeStk, pinvt, haltList, ιt, hk]
          | inr ke => simp [St5, St4, St3, mergeStk, pinvt, ιt]
    have hev9 : EvalsToInTime tm'.step ⟨some (Sum.inl 11), vInit, St5⟩
        (some (haltList tm' (ft s))) 1 :=
      evals_step_one _ _ _ (by rw [← hhalt]; rfl)
    have hall :=
      EvalsToInTime.trans _ _ _ _ _ _ hev0
        (EvalsToInTime.trans _ _ _ _ _ _ hev1
          (EvalsToInTime.trans _ _ _ _ _ _ hev2
            (EvalsToInTime.trans _ _ _ _ _ _ hev3
              (EvalsToInTime.trans _ _ _ _ _ _ hev4
                (EvalsToInTime.trans _ _ _ _ _ _ hev5
                  (EvalsToInTime.trans _ _ _ _ _ _ hev6
                    (EvalsToInTime.trans _ _ _ _ _ _ hev7
                      (EvalsToInTime.trans _ _ _ _ _ _ hev8 hev9))))))))
    refine evals_weaken hall ?_
    have hc : (fc s).length ≤ Qc.eval s.length := output_len_le_poly Mc s
    have ht : (ft s).length ≤ Qt.eval s.length := output_len_le_poly Mt s
    simp only [T, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, List.length_map, List.length_reverse]
    omega
  · rw [if_neg hcond] at hev3 ⊢
    have hev4 := evals_revMove prog (Sum.inl K3.k2) (Sum.inl K3.k1) (by simp)
      id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 7) (Sum.inl 8) rfl
      vInit rfl s [] S_saved (by simp [S_saved]) (by simp [S_saved])
    let Se1 := Function.update (Function.update S_saved (Sum.inl K3.k2) []) (Sum.inl K3.k1)
      ((s.map (fun x => id (id x))).reverse ++ [])
    have hev5 := evals_revMove prog (Sum.inl K3.k1) (ιe Me.tm.k₀) (by simp [ιe])
      id Me.inputAlphabet.symm getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 8) (jMe Me.tm.main) rfl
      vInit rfl s.reverse [] Se1 (by simp [Se1])
      (by simp [Se1, S_saved, ιe])
    let Se2 := Function.update (Function.update Se1 (Sum.inl K3.k1) []) (ιe Me.tm.k₀)
      ((s.reverse.map (fun x => Me.inputAlphabet.symm (id x))).reverse ++ [])
    have hSe2_eq : Se2 =
        mergeStk (Γ₂ := Γ') ιe pinve (fun _ => []) (initList Me.tm (s.map Me.inputAlphabet.invFun)).stk := by
      funext k
      cases k with
      | inl i =>
        cases i <;> simp [Se2, Se1, S_saved, mergeStk, pinve, ιe]
      | inr k =>
        cases k with
        | inl kc => simp [Se2, Se1, S_saved, mergeStk, pinve, ιe]
        | inr k' =>
          cases k' with
          | inl kt => simp [Se2, Se1, S_saved, mergeStk, pinve, ιe]
          | inr ke =>
            by_cases hk : ke = Me.tm.k₀
            · subst hk
              simp [Se2, ιe, mergeStk, pinve, initList, List.map_reverse,
                Equiv.invFun_as_coe]
            · simp [Se2, Se1, S_saved, mergeStk, pinve, initList, ιe, hk]
    have hme := Me.outputsFun s
    have hrune := iter_embedStmtDef (Γ₂ := Γ') ιe pinve (fun _ => rfl)
      (fun k ke hk => by cases k with | inl _ => cases hk | inr k => cases k with | inl _ => cases hk | inr k' => cases k' with | inl _ => cases hk | inr k'' => simp [pinve] at hk; subst hk; rfl)
      jMe (Sum.inl 9)
      (fun v => v.2.2.2) (fun v s => (v.1, v.2.1, v.2.2.1, s))
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      Me.tm.m prog (fun _ => rfl) vInit (fun _ => []) hme.steps
      (initList Me.tm (s.map Me.inputAlphabet.invFun))
      (haltList Me.tm ((fe s).map Me.outputAlphabet.invFun))
      hme.evals_in_steps
    let Se3 : ∀ k : IteK Mc.tm.K Mt.tm.K Me.tm.K, List (Γ' k) :=
      mergeStk (Γ₂ := Γ') ιe pinve (fun _ => []) (haltList Me.tm ((fe s).map Me.outputAlphabet.invFun)).stk
    have hev6 : EvalsToInTime tm'.step ⟨some (jMe Me.tm.main), vInit, Se2⟩
        (some ⟨some (Sum.inl 9), vInit, Se3⟩) (Me.time.eval s.length) :=
      { steps := hme.steps
        evals_in_steps := by rw [hSe2_eq]; exact hrune
        steps_le_m := hme.steps_le_m }
    have hev7 := evals_revMove prog (ιe Me.tm.k₁) (Sum.inl K3.k1) (by simp [ιe])
      Me.outputAlphabet id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 9) (Sum.inl 10) rfl
      vInit rfl ((fe s).map Me.outputAlphabet.invFun) [] Se3
      (by simp [Se3, mergeStk_apply (Γ₂ := Γ') ιe pinve (fun _ => rfl), haltList])
      (by simp [Se3, mergeStk, pinve])
    let Se4 := Function.update (Function.update Se3 (ιe Me.tm.k₁) []) (Sum.inl K3.k1)
      ((((fe s).map Me.outputAlphabet.invFun).map (fun x => id (Me.outputAlphabet x))).reverse ++ [])
    have hev8 := evals_revMove prog (Sum.inl K3.k1) (Sum.inl K3.k0) (by simp)
      id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by cases v; cases hv; rfl) (Sum.inl 10) (Sum.inl 11) rfl
      vInit rfl (fe s).reverse [] Se4
      (by simp [Se4, List.map_map, Function.comp_def, Equiv.invFun_as_coe])
      (by simp [Se4, Se3, mergeStk, pinve, ιe])
    let Se5 := Function.update (Function.update Se4 (Sum.inl K3.k1) []) (Sum.inl K3.k0)
      (((fe s).reverse.map (fun x => id (id x))).reverse ++ [])
    have hhalt : (⟨none, vInit, Se5⟩ : tm'.Cfg) = haltList tm' (fe s) := by
      dsimp only [haltList, tm', vInit]
      congr 1; funext k
      cases k with
      | inl i =>
        cases i <;> simp [Se5, Se4, Se3, mergeStk, pinve, ιe]
      | inr k =>
        cases k with
        | inl kc => simp [Se5, Se4, Se3, mergeStk, pinve, ιe]
        | inr k' =>
          cases k' with
          | inl kt => simp [Se5, Se4, Se3, mergeStk, pinve, ιe]
          | inr ke =>
            by_cases hk : ke = Me.tm.k₁
            · subst hk; simp [Se5, Se4, ιe]
            · simp [Se5, Se4, Se3, mergeStk, pinve, haltList, ιe, hk]
    have hev9 : EvalsToInTime tm'.step ⟨some (Sum.inl 11), vInit, Se5⟩
        (some (haltList tm' (fe s))) 1 :=
      evals_step_one _ _ _ (by rw [← hhalt]; rfl)
    have hall :=
      EvalsToInTime.trans _ _ _ _ _ _ hev0
        (EvalsToInTime.trans _ _ _ _ _ _ hev1
          (EvalsToInTime.trans _ _ _ _ _ _ hev2
            (EvalsToInTime.trans _ _ _ _ _ _ hev3
              (EvalsToInTime.trans _ _ _ _ _ _ hev4
                (EvalsToInTime.trans _ _ _ _ _ _ hev5
                  (EvalsToInTime.trans _ _ _ _ _ _ hev6
                    (EvalsToInTime.trans _ _ _ _ _ _ hev7
                      (EvalsToInTime.trans _ _ _ _ _ _ hev8 hev9))))))))
    refine evals_weaken hall ?_
    have hc : (fc s).length ≤ Qc.eval s.length := output_len_le_poly Mc s
    have he : (fe s).length ≤ Qe.eval s.length := output_len_le_poly Me s
    simp only [T, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, List.length_map, List.length_reverse]
    omega

-- End of base combinators (poly_comp, poly_append, poly_ite_eq_const)

-- Section 7: Unary splitting, capped rev-take, and Combinator 4 — Bounded Iteration

def splitUnaryBy {α : Type*} (toB : α → Bool) : List α → ℕ × List α
  | [] => (0, [])
  | a :: rest =>
    if toB a then
      let p := splitUnaryBy toB rest
      (p.1 + 1, p.2)
    else (0, rest)

abbrev splitUnary : List Bool → ℕ × List Bool := splitUnaryBy id

lemma splitUnaryBy_len {α : Type*} (toB : α → Bool) (L : List α) :
    (splitUnaryBy toB L).1 + (splitUnaryBy toB L).2.length ≤ L.length := by
  induction L with
  | nil => simp [splitUnaryBy]
  | cons a t ih =>
    simp only [splitUnaryBy, List.length_cons]
    cases toB a
    · simp
    · simp; omega

lemma splitUnary_replicate (n : ℕ) (rest : List Bool) :
    splitUnary (List.replicate n true ++ [false] ++ rest) = (n, rest) := by
  induction n with
  | zero => simp [splitUnary, splitUnaryBy]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [List.cons_append, splitUnary, splitUnaryBy, id_eq, ↓reduceIte]
    have h : splitUnaryBy id (List.replicate n true ++ [false] ++ rest) = (n, rest) := ih
    rw [h]

def splitUnaryStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src dst : K) (toB : Γ src → Bool) (fromB : Bool → Γ dst)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (selfL nextL : Λ) : Stmt Γ Λ σ :=
  pop src (fun v o => setB v (o.map toB))
    (branch (fun v => getB v == some true)
      (push dst (fun _ => fromB true)
        (load (fun v => setB v none) (goto (fun _ => selfL))))
      (load (fun v => setB v none) (goto (fun _ => nextL))))

def evals_splitUnary {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (src dst : K) (hne : src ≠ dst)
    (toB : Γ src → Bool) (fromB : Bool → Γ dst)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (hgs : ∀ v o, getB (setB v o) = o)
    (hss : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hsn : ∀ v, getB v = none → setB v none = v)
    (selfL nextL : Λ)
    (hM : M selfL = splitUnaryStmt src dst toB fromB getB setB selfL nextL)
    (v : σ) (hv : getB v = none)
    (L : List (Γ src)) (R : List (Γ dst)) (S : ∀ k, List (Γ k))
    (hSsrc : S src = L) (hSdst : S dst = R) :
    EvalsToInTime (TM2.step M)
      ⟨some selfL, v, S⟩
      (some ⟨some nextL, v,
        Function.update (Function.update S src (splitUnaryBy toB L).2) dst
          (List.replicate (splitUnaryBy toB L).1 (fromB true) ++ R)⟩)
      (L.length + 1) := by
  induction L generalizing R S with
  | nil =>
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some nextL, v, S⟩ := by
      simp [TM2.step, hM, splitUnaryStmt, hSsrc, hsn v hv, hv,
        Function.update_eq_self_iff]
    have hupd : Function.update (Function.update S src (splitUnaryBy toB []).2) dst
        (List.replicate (splitUnaryBy toB []).1 (fromB true) ++ R) = S := by
      funext k
      by_cases hd : k = dst
      · subst hd; simp [splitUnaryBy, hSdst]
      · rw [Function.update_of_ne hd]
        by_cases hs : k = src
        · subst hs; simp [splitUnaryBy, hSsrc]
        · rw [Function.update_of_ne hs]
    rw [hupd]
    exact evals_step_one _ _ _ hstep
  | cons a t ih =>
    cases hta : toB a with
    | false =>
      let S1 := Function.update S src t
      have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some nextL, v, S1⟩ := by
        have ha : (S src).head? = some a := by simp [hSsrc]
        have ht : (S src).tail = t := by simp [hSsrc]
        simp [TM2.step, hM, splitUnaryStmt, ha, ht, hta, hgs, hss, hsn v hv, S1]
      have hupd : Function.update (Function.update S src (splitUnaryBy toB (a :: t)).2) dst
          (List.replicate (splitUnaryBy toB (a :: t)).1 (fromB true) ++ R) = S1 := by
        funext k
        by_cases hd : k = dst
        · subst hd
          simp [splitUnaryBy, hta, S1, Function.update_of_ne hne.symm, hSdst]
        · rw [Function.update_of_ne hd]
          by_cases hs : k = src
          · subst hs; simp [splitUnaryBy, hta, S1]
          · simp [S1, Function.update_of_ne hs]
      rw [hupd]
      exact evals_weaken (evals_step_one _ _ _ hstep) (by simp)
    | true =>
      let S1 := Function.update (Function.update S src t) dst (fromB true :: R)
      have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some selfL, v, S1⟩ := by
        have ha : (S src).head? = some a := by simp [hSsrc]
        have ht : (S src).tail = t := by simp [hSsrc]
        have hd : Function.update S src t dst = R := by
          rw [Function.update_of_ne hne.symm, hSdst]
        simp [TM2.step, hM, splitUnaryStmt, ha, ht, hta, hgs, hss, hsn v hv, hd, S1]
      have hS1src : S1 src = t := by simp [S1, Function.update_of_ne hne]
      have hS1dst : S1 dst = fromB true :: R := by simp [S1]
      have hrest := ih (fromB true :: R) S1 hS1src hS1dst
      have hfin :
          Function.update (Function.update S1 src (splitUnaryBy toB t).2) dst
            (List.replicate (splitUnaryBy toB t).1 (fromB true) ++ (fromB true :: R)) =
          Function.update (Function.update S src (splitUnaryBy toB (a :: t)).2) dst
            (List.replicate (splitUnaryBy toB (a :: t)).1 (fromB true) ++ R) := by
        funext k
        by_cases hd : k = dst
        · subst hd
          simp only [Function.update_self, splitUnaryBy, hta, ↓reduceIte]
          rw [List.replicate_succ']
          simp [List.append_assoc]
        · rw [Function.update_of_ne hd, Function.update_of_ne hd]
          by_cases hs : k = src
          · subst hs; simp [splitUnaryBy, hta]
          · simp [S1, Function.update_of_ne hs, Function.update_of_ne hd]
      rw [hfin] at hrest
      exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hrest)
        (by simp only [List.length_cons]; omega)

def revTakeStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src dst capSrc capDst : K) (toB : Γ src → Bool) (fromB : Bool → Γ dst)
    (fromCap : Bool → Γ capDst)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (selfL nextL : Λ) : Stmt Γ Λ σ :=
  peek capSrc (fun v o => setB v (o.map (fun _ => true)))
    (branch (fun v => (getB v).isSome)
      (pop src (fun v o => setB v (o.map toB))
        (branch (fun v => (getB v).isSome)
          (pop capSrc (fun v _ => v)
            (push capDst (fun _ => fromCap true)
              (push dst (fun v => fromB ((getB v).getD false))
                (load (fun v => setB v none) (goto (fun _ => selfL))))))
          (load (fun v => setB v none) (goto (fun _ => nextL)))))
      (load (fun v => setB v none) (goto (fun _ => nextL))))

def evals_revTake {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (src dst capSrc capDst : K)
    (h01 : src ≠ dst) (h02 : src ≠ capSrc) (h03 : src ≠ capDst)
    (h12 : dst ≠ capSrc) (h13 : dst ≠ capDst) (h23 : capSrc ≠ capDst)
    (toB : Γ src → Bool) (fromB : Bool → Γ dst)
    (fromCapS : Bool → Γ capSrc) (fromCapD : Bool → Γ capDst)
    (getB : σ → Option Bool) (setB : σ → Option Bool → σ)
    (hgs : ∀ v o, getB (setB v o) = o)
    (hss : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hsn : ∀ v, getB v = none → setB v none = v)
    (selfL nextL : Λ)
    (hM : M selfL = revTakeStmt src dst capSrc capDst toB fromB fromCapD getB setB selfL nextL)
    (v : σ) (hv : getB v = none)
    (m : ℕ) (L : List (Γ src)) (R : List (Γ dst)) (c : ℕ) (S : ∀ k, List (Γ k))
    (hS0 : S src = L) (hS1 : S dst = R)
    (hS2 : S capSrc = List.replicate m (fromCapS true))
    (hS3 : S capDst = List.replicate c (fromCapD true)) :
    EvalsToInTime (TM2.step M)
      ⟨some selfL, v, S⟩
      (some ⟨some nextL, v,
        Function.update
          (Function.update
            (Function.update
              (Function.update S src (L.drop m))
              dst (((L.take m).map (fun x => fromB (toB x))).reverse ++ R))
            capSrc (List.replicate (m - min L.length m) (fromCapS true)))
          capDst (List.replicate (c + min L.length m) (fromCapD true))⟩)
      (m + 1) := by
  induction m generalizing L R c S with
  | zero =>
    have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some nextL, v, S⟩ := by
      simp [TM2.step, hM, revTakeStmt, hS2, hgs, hss, hsn v hv, hv]
    have hupd :
        Function.update
          (Function.update
            (Function.update
              (Function.update S src (L.drop 0))
              dst (((L.take 0).map (fun x => fromB (toB x))).reverse ++ R))
            capSrc (List.replicate (0 - min L.length 0) (fromCapS true)))
          capDst (List.replicate (c + min L.length 0) (fromCapD true)) = S := by
      funext k
      by_cases h3 : k = capDst
      · subst h3; simp [hS3]
      · rw [Function.update_of_ne h3]
        by_cases h2 : k = capSrc
        · subst h2; simp [hS2]
        · rw [Function.update_of_ne h2]
          by_cases h1 : k = dst
          · subst h1; simp [hS1]
          · rw [Function.update_of_ne h1]
            by_cases h0 : k = src
            · subst h0; simp [hS0]
            · rw [Function.update_of_ne h0]
    rw [hupd]
    exact evals_step_one _ _ _ hstep
  | succ m ih =>
    cases L with
    | nil =>
      have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some nextL, v, S⟩ := by
        have hcs : (S capSrc).head? = some (fromCapS true) := by
          simp [hS2, List.replicate_succ]
        simp [TM2.step, hM, revTakeStmt, hcs, hS0, hgs, hss, hsn v hv, hv,
          Function.update_eq_self_iff]
      have hupd :
          Function.update
            (Function.update
              (Function.update
                (Function.update S src (([] : List (Γ src)).drop (m + 1)))
                dst (((([] : List (Γ src)).take (m + 1)).map (fun x => fromB (toB x))).reverse ++ R))
              capSrc (List.replicate (m + 1 - min ([] : List (Γ src)).length (m + 1)) (fromCapS true)))
            capDst (List.replicate (c + min ([] : List (Γ src)).length (m + 1)) (fromCapD true)) = S := by
        funext k
        by_cases h3 : k = capDst
        · subst h3; simp [hS3]
        · rw [Function.update_of_ne h3]
          by_cases h2 : k = capSrc
          · subst h2; simp [hS2]
          · rw [Function.update_of_ne h2]
            by_cases h1 : k = dst
            · subst h1; simp [hS1]
            · rw [Function.update_of_ne h1]
              by_cases h0 : k = src
              · subst h0; simp [hS0]
              · rw [Function.update_of_ne h0]
      rw [hupd]
      exact evals_weaken (evals_step_one _ _ _ hstep) (by omega)
    | cons a t =>
      let S1 :=
        Function.update
          (Function.update
            (Function.update
              (Function.update S src t)
              capSrc (List.replicate m (fromCapS true)))
            capDst (List.replicate (c + 1) (fromCapD true)))
          dst (fromB (toB a) :: R)
      have hstep : TM2.step M ⟨some selfL, v, S⟩ = some ⟨some selfL, v, S1⟩ := by
        have hcs : (S capSrc).head? = some (fromCapS true) := by
          simp [hS2, List.replicate_succ]
        have ha : (S src).head? = some a := by simp [hS0]
        have ht : (S src).tail = t := by simp [hS0]
        have hct : (Function.update S src t capSrc).tail = List.replicate m (fromCapS true) := by
          rw [Function.update_of_ne h02.symm, hS2, List.replicate_succ]; rfl
        have hcd : Function.update (Function.update S src t) capSrc (List.replicate m (fromCapS true)) capDst =
            List.replicate c (fromCapD true) := by
          rw [Function.update_of_ne h23.symm, Function.update_of_ne h03.symm, hS3]
        have hd : Function.update (Function.update (Function.update S src t) capSrc
            (List.replicate m (fromCapS true))) capDst (fromCapD true :: List.replicate c (fromCapD true)) dst = R := by
          rw [Function.update_of_ne h13, Function.update_of_ne h12, Function.update_of_ne h01.symm, hS1]
        simp only [TM2.step, hM, revTakeStmt, stepAux, hcs, Option.map_some, hgs, Option.isSome_some,
          Bool.cond_true, ha, ht, hss, Option.getD_some, hct, hcd, hd, hsn v hv]
        congr 1
      have hS10 : S1 src = t := by
        simp [S1, Function.update_of_ne h01, Function.update_of_ne h03, Function.update_of_ne h02]
      have hS11 : S1 dst = fromB (toB a) :: R := by simp [S1]
      have hS12 : S1 capSrc = List.replicate m (fromCapS true) := by
        simp [S1, Function.update_of_ne h12.symm, Function.update_of_ne h23]
      have hS13 : S1 capDst = List.replicate (c + 1) (fromCapD true) := by
        simp [S1, Function.update_of_ne h13.symm]
      have hrest := ih t (fromB (toB a) :: R) (c + 1) S1 hS10 hS11 hS12 hS13
      have hmin : min (a :: t).length (m + 1) = min t.length m + 1 := by
        simp only [List.length_cons]
        omega
      have hsub : m + 1 - min (a :: t).length (m + 1) = m - min t.length m := by
        rw [hmin]; omega
      have hadd : c + min (a :: t).length (m + 1) = c + 1 + min t.length m := by
        rw [hmin]; omega
      have hfin :
          Function.update
            (Function.update
              (Function.update
                (Function.update S1 src (t.drop m))
                dst (((t.take m).map (fun x => fromB (toB x))).reverse ++ (fromB (toB a) :: R)))
              capSrc (List.replicate (m - min t.length m) (fromCapS true)))
            capDst (List.replicate (c + 1 + min t.length m) (fromCapD true)) =
          Function.update
            (Function.update
              (Function.update
                (Function.update S src ((a :: t).drop (m + 1)))
                dst ((((a :: t).take (m + 1)).map (fun x => fromB (toB x))).reverse ++ R))
              capSrc (List.replicate (m + 1 - min (a :: t).length (m + 1)) (fromCapS true)))
            capDst (List.replicate (c + min (a :: t).length (m + 1)) (fromCapD true)) := by
        funext k
        by_cases h3 : k = capDst
        · subst h3; rw [Function.update_self, Function.update_self, hadd]
        · rw [Function.update_of_ne h3, Function.update_of_ne h3]
          by_cases h2 : k = capSrc
          · subst h2; simp
          · rw [Function.update_of_ne h2, Function.update_of_ne h2]
            by_cases h1 : k = dst
            · subst h1
              simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
            · rw [Function.update_of_ne h1, Function.update_of_ne h1]
              by_cases h0 : k = src
              · subst h0; simp
              · simp [S1, Function.update_of_ne h0, Function.update_of_ne h1,
                  Function.update_of_ne h2, Function.update_of_ne h3]
      rw [hfin] at hrest
      exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hrest)
        (by omega)

def iterCappedAux (step : List Bool → List Bool) (m : ℕ) : ℕ → List Bool → List Bool
  | 0, st => st
  | k + 1, st => iterCappedAux step m k ((step st).take m)

def iterCapped (step : List Bool → List Bool) (k m : ℕ) (init : List Bool) : List Bool :=
  iterCappedAux step m k (init.take m)

def polyIterFn (step : List Bool → List Bool) (s : List Bool) : List Bool :=
  let p1 := splitUnary s
  let p2 := splitUnary p1.2
  iterCapped step p1.1 p2.1 p2.2

lemma iterCappedAux_eq_iterate (step : List Bool → List Bool) (m : ℕ) :
    ∀ (k : ℕ) (st : List Bool), (∀ i ≤ k, (step^[i] st).length ≤ m) →
      iterCappedAux step m k st = step^[k] st
  | 0, st, _ => rfl
  | k + 1, st, h => by
    simp only [iterCappedAux]
    have h1 : (step st).length ≤ m := h 1 (by omega)
    rw [List.take_of_length_le h1, Function.iterate_succ_apply]
    exact iterCappedAux_eq_iterate step m k (step st) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)

lemma iterCapped_eq_iterate {step : List Bool → List Bool} {k m : ℕ} {init : List Bool}
    (h : ∀ i ≤ k, (step^[i] init).length ≤ m) :
    iterCapped step k m init = step^[k] init := by
  unfold iterCapped
  have h0 : init.length ≤ m := h 0 (Nat.zero_le _)
  rw [List.take_of_length_le h0]
  exact iterCappedAux_eq_iterate step m k init h

lemma polyIterFn_eq {step : List Bool → List Bool} {k m : ℕ} {init : List Bool}
    (h : ∀ i ≤ k, (step^[i] init).length ≤ m) :
    polyIterFn step (List.replicate k true ++ [false] ++ List.replicate m true ++ [false] ++ init) =
      step^[k] init := by
  unfold polyIterFn
  dsimp only
  have h1 : splitUnary (List.replicate k true ++ [false] ++ List.replicate m true ++ [false] ++ init) =
      (k, List.replicate m true ++ [false] ++ init) := by
    have := splitUnary_replicate k (List.replicate m true ++ [false] ++ init)
    simpa [List.append_assoc] using this
  rw [h1, splitUnary_replicate]
  exact iterCapped_eq_iterate h

inductive KIter | io | tmp | fuel | cap | cap2 deriving DecidableEq

instance : Fintype KIter :=
  ⟨{KIter.io, KIter.tmp, KIter.fuel, KIter.cap, KIter.cap2}, fun x => by cases x <;> simp⟩

abbrev IterK (K : Type) := KIter ⊕ K

noncomputable def poly_iter_capped {step : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) step) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (polyIterFn step) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  let Γ' : IterK M.tm.K → Type
    | Sum.inl _ => Bool
    | Sum.inr k => M.tm.Γ k
  let vInit : Option Bool × M.tm.σ := (none, M.tm.initialState)
  let getB : Option Bool × M.tm.σ → Option Bool := fun v => v.1
  let setB : Option Bool × M.tm.σ → Option Bool → Option Bool × M.tm.σ := fun v o => (o, v.2)
  let ι : M.tm.K → IterK M.tm.K := Sum.inr
  let pinv : IterK M.tm.K → Option M.tm.K
    | Sum.inr k => some k
    | Sum.inl _ => none
  let prog : Fin 14 ⊕ M.tm.Λ → Stmt Γ' (Fin 14 ⊕ M.tm.Λ) (Option Bool × M.tm.σ)
    | Sum.inl 0 =>
      splitUnaryStmt (Sum.inl KIter.io) (Sum.inl KIter.fuel) id id getB setB (Sum.inl 0) (Sum.inl 1)
    | Sum.inl 1 =>
      splitUnaryStmt (Sum.inl KIter.io) (Sum.inl KIter.cap) id id getB setB (Sum.inl 1) (Sum.inl 2)
    | Sum.inl 2 =>
      revTakeStmt (Sum.inl KIter.io) (Sum.inl KIter.tmp) (Sum.inl KIter.cap) (Sum.inl KIter.cap2)
        id id id getB setB (Sum.inl 2) (Sum.inl 3)
    | Sum.inl 3 =>
      drainStmt (Sum.inl KIter.io) id getB setB (Sum.inl 3) (Sum.inl 4)
    | Sum.inl 4 =>
      revMoveStmt (Sum.inl KIter.cap2) (Sum.inl KIter.cap) id id getB setB (Sum.inl 4) (Sum.inl 5)
    | Sum.inl 5 =>
      revMoveStmt (Sum.inl KIter.tmp) (Sum.inl KIter.io) id id getB setB (Sum.inl 5) (Sum.inl 6)
    | Sum.inl 6 =>
      pop (Sum.inl KIter.fuel) (fun v o => setB v o)
        (branch (fun v => (getB v).isSome)
          (load (fun v => setB v none) (goto (fun _ => Sum.inl 7)))
          (load (fun v => setB v none) (goto (fun _ => Sum.inl 12))))
    | Sum.inl 7 =>
      revMoveStmt (Sum.inl KIter.io) (Sum.inl KIter.tmp) id id getB setB (Sum.inl 7) (Sum.inl 8)
    | Sum.inl 8 =>
      revMoveStmt (Sum.inl KIter.tmp) (ι M.tm.k₀) id M.inputAlphabet.symm getB setB
        (Sum.inl 8) (Sum.inr M.tm.main)
    | Sum.inl 9 =>
      revTakeStmt (ι M.tm.k₁) (Sum.inl KIter.tmp) (Sum.inl KIter.cap) (Sum.inl KIter.cap2)
        M.outputAlphabet id id getB setB (Sum.inl 9) (Sum.inl 10)
    | Sum.inl 10 =>
      drainStmt (ι M.tm.k₁) M.outputAlphabet getB setB (Sum.inl 10) (Sum.inl 11)
    | Sum.inl 11 =>
      revMoveStmt (Sum.inl KIter.cap2) (Sum.inl KIter.cap) id id getB setB (Sum.inl 11) (Sum.inl 5)
    | Sum.inl 12 =>
      drainStmt (Sum.inl KIter.cap) id getB setB (Sum.inl 12) (Sum.inl 13)
    | Sum.inl 13 => halt
    | Sum.inr l =>
      embedStmtDef (Γ₂ := Γ') ι Sum.inr (Sum.inl 9)
        (fun v => v.2) (fun v s => (v.1, s)) (M.tm.m l)
  let tm' : FinTM2 :=
    { K := IterK M.tm.K
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := Sum.inl KIter.io
      k₁ := Sum.inl KIter.io
      Γ := Γ'
      Λ := Fin 14 ⊕ M.tm.Λ
      main := Sum.inl 0
      ΛFin := inferInstance
      σ := Option Bool × M.tm.σ
      initialState := vInit
      σFin := inferInstance
      Γk₀Fin := inferInstance
      m := prog }
  let Q : Polynomial ℕ := outputLenPoly M
  let T : Polynomial ℕ :=
    Polynomial.X * (M.time + Q + Polynomial.C 5 * Polynomial.X + Polynomial.C 10) +
      Polynomial.C 8 * Polynomial.X + Polynomial.C 16
  refine
    { tm := tm'
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := T
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  let mkLoopS (k m : ℕ) (st : List Bool) : ∀ j : IterK M.tm.K, List (Γ' j) :=
    Function.update
      (Function.update
        (Function.update (fun _ => []) (Sum.inl KIter.io) st)
        (Sum.inl KIter.fuel) (List.replicate k true))
      (Sum.inl KIter.cap) (List.replicate m true)
  -- Loop invariant: starting at label 6 with `mkLoopS k m st` and `st.length ≤ m`,
  -- halts with `iterCappedAux step m k st` in `k * (M.time.eval m + Q.eval m + 5 * m + 10) + m + 3` steps.
  have hloop : ∀ (k m : ℕ) (st : List Bool), st.length ≤ m →
      EvalsToInTime tm'.step
        ⟨some (Sum.inl 6), vInit, mkLoopS k m st⟩
        (some (haltList tm' (iterCappedAux step m k st)))
        (k * (M.time.eval m + Q.eval m + 5 * m + 10) + m + 3) := by
    intro k
    induction k with
    | zero =>
      intro m st _
      let S0 := mkLoopS 0 m st
      have hstep6 : tm'.step ⟨some (Sum.inl 6), vInit, S0⟩ =
          some ⟨some (Sum.inl 12), vInit, S0⟩ := by
        have hf : S0 (Sum.inl KIter.fuel) = [] := by simp [S0, mkLoopS]
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, hf, List.head?_nil, List.tail_nil,
          getB, setB, Option.isSome_none, Bool.cond_false, vInit]
        congr 2; funext j; cases j with
        | inl i => cases i <;> simp [S0, mkLoopS]
        | inr k' => simp [S0, mkLoopS]
      have hev6 := evals_step_one _ _ _ hstep6
      have hev12 := evals_drain prog (Sum.inl KIter.cap) id getB setB
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
        (Sum.inl 12) (Sum.inl 13) rfl vInit rfl (List.replicate m true) S0
        (by simp [S0, mkLoopS])
      have hhalt : (⟨none, vInit, Function.update S0 (Sum.inl KIter.cap) []⟩ : tm'.Cfg) =
          haltList tm' (iterCappedAux step m 0 st) := by
        dsimp only [haltList, tm', vInit, iterCappedAux]
        congr 1; funext j
        cases j with
        | inl i => cases i <;> simp [S0, mkLoopS]
        | inr k' => simp [S0, mkLoopS]
      have hev13 : EvalsToInTime tm'.step
          ⟨some (Sum.inl 13), vInit, Function.update S0 (Sum.inl KIter.cap) []⟩
          (some (haltList tm' (iterCappedAux step m 0 st))) 1 :=
        evals_step_one _ _ _ (by rw [← hhalt]; rfl)
      have hall := EvalsToInTime.trans _ _ _ _ _ _ hev6
        (EvalsToInTime.trans _ _ _ _ _ _ hev12 hev13)
      refine evals_weaken hall ?_
      simp only [List.length_replicate]
      omega
    | succ k ih =>
      intro m st hst
      let S0 := mkLoopS (k + 1) m st
      let S1 := Function.update S0 (Sum.inl KIter.fuel) (List.replicate k true)
      have hstep6 : tm'.step ⟨some (Sum.inl 6), vInit, S0⟩ =
          some ⟨some (Sum.inl 7), vInit, S1⟩ := by
        have hf : S0 (Sum.inl KIter.fuel) = true :: List.replicate k true := by
          simp [S0, mkLoopS, List.replicate_succ]
        have hf1 : (S0 (Sum.inl KIter.fuel)).head? = some true := by simp [hf]
        have hf2 : (S0 (Sum.inl KIter.fuel)).tail = List.replicate k true := by simp [hf]
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, hf1, hf2, getB, setB,
          Option.isSome_some, Bool.cond_true, vInit, S1]
        rfl
      have hev6 := evals_step_one _ _ _ hstep6
      have hev7 := evals_revMove prog (Sum.inl KIter.io) (Sum.inl KIter.tmp) (by simp)
        id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun v hv => by cases v; cases hv; rfl) (Sum.inl 7) (Sum.inl 8) rfl
        vInit rfl st [] S1 (by simp [S1, S0, mkLoopS]) (by simp [S1, S0, mkLoopS])
      let S2 := Function.update (Function.update S1 (Sum.inl KIter.io) [])
        (Sum.inl KIter.tmp) ((st.map (fun x => id (id x))).reverse ++ [])
      have hev8 := evals_revMove prog (Sum.inl KIter.tmp) (ι M.tm.k₀) (by simp [ι])
        id M.inputAlphabet.symm getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun v hv => by cases v; cases hv; rfl) (Sum.inl 8) (Sum.inr M.tm.main) rfl
        vInit rfl st.reverse [] S2 (by simp [S2]) (by simp [S2, S1, S0, mkLoopS, ι])
      let S3 := Function.update (Function.update S2 (Sum.inl KIter.tmp) [])
        (ι M.tm.k₀) ((st.reverse.map (fun x => M.inputAlphabet.symm (id x))).reverse ++ [])
      let S_host : ∀ j : IterK M.tm.K, List (Γ' j) :=
        Function.update
          (Function.update (fun _ => []) (Sum.inl KIter.fuel) (List.replicate k true))
          (Sum.inl KIter.cap) (List.replicate m true)
      have hS3_eq : S3 =
          mergeStk (Γ₂ := Γ') ι pinv S_host (initList M.tm (st.map M.inputAlphabet.invFun)).stk := by
        funext j
        cases j with
        | inl i => cases i <;> simp [S3, S2, S1, S0, S_host, mkLoopS, mergeStk, pinv, ι]
        | inr k' =>
          by_cases hk : k' = M.tm.k₀
          · subst hk
            simp [S3, ι, mergeStk, pinv, initList, List.map_reverse, Equiv.invFun_as_coe]
          · simp [S3, S2, S1, S0, mkLoopS, mergeStk, pinv, initList, ι, hk]
      have hm := M.outputsFun st
      have hrun_raw := iter_embedStmtDef (Γ₂ := Γ') ι pinv (fun _ => rfl)
        (fun j k' hj => by cases j with | inl _ => cases hj | inr k'' => simp [pinv] at hj; subst hj; rfl)
        Sum.inr (Sum.inl 9) (fun v => v.2) (fun v s => (v.1, s))
        (fun _ _ => rfl) (fun _ _ _ => rfl) M.tm.m prog (fun _ => rfl) vInit S_host hm.steps
        (initList M.tm (st.map M.inputAlphabet.invFun))
        (haltList M.tm ((step st).map M.outputAlphabet.invFun))
        hm.evals_in_steps
      let S4 : ∀ j : IterK M.tm.K, List (Γ' j) :=
        mergeStk (Γ₂ := Γ') ι pinv S_host (haltList M.tm ((step st).map M.outputAlphabet.invFun)).stk
      have hevM : EvalsToInTime tm'.step ⟨some (Sum.inr M.tm.main), vInit, S3⟩
          (some ⟨some (Sum.inl 9), vInit, S4⟩) (M.time.eval st.length) :=
        { steps := hm.steps
          evals_in_steps := by rw [hS3_eq]; exact hrun_raw
          steps_le_m := hm.steps_le_m }
      have hev9 := evals_revTake prog (ι M.tm.k₁) (Sum.inl KIter.tmp) (Sum.inl KIter.cap)
        (Sum.inl KIter.cap2) (by simp [ι]) (by simp [ι]) (by simp [ι]) (by simp) (by simp) (by simp)
        M.outputAlphabet id id id getB setB
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
        (Sum.inl 9) (Sum.inl 10) rfl vInit rfl m ((step st).map M.outputAlphabet.invFun) [] 0 S4
        (by simp [S4, mergeStk_apply (Γ₂ := Γ') ι pinv (fun _ => rfl), haltList])
        (by simp [S4, S_host, mergeStk, pinv])
        (by simp [S4, S_host, mergeStk, pinv])
        (by simp [S4, S_host, mergeStk, pinv])
      let d := min ((step st).map M.outputAlphabet.invFun).length m
      let S5 :=
        Function.update
          (Function.update
            (Function.update
              (Function.update S4 (ι M.tm.k₁) (((step st).map M.outputAlphabet.invFun).drop m))
              (Sum.inl KIter.tmp)
              (((((step st).map M.outputAlphabet.invFun).take m).map (fun x => id (M.outputAlphabet x))).reverse ++ []))
            (Sum.inl KIter.cap) (List.replicate (m - d) true))
          (Sum.inl KIter.cap2) (List.replicate (0 + d) true)
      have hev10 := evals_drain prog (ι M.tm.k₁) M.outputAlphabet getB setB
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
        (Sum.inl 10) (Sum.inl 11) rfl vInit rfl
        (((step st).map M.outputAlphabet.invFun).drop m) S5
        (by simp [S5, ι])
      let S6 := Function.update S5 (ι M.tm.k₁) []
      have hev11 := evals_revMove prog (Sum.inl KIter.cap2) (Sum.inl KIter.cap) (by simp)
        id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun v hv => by cases v; cases hv; rfl) (Sum.inl 11) (Sum.inl 5) rfl
        vInit rfl (List.replicate (0 + d) true) (List.replicate (m - d) true) S6
        (by simp [S6, S5, ι]) (by simp [S6, S5, ι])
      let S7 := Function.update (Function.update S6 (Sum.inl KIter.cap2) []) (Sum.inl KIter.cap)
        (((List.replicate (0 + d) true).map (fun x => id (id x))).reverse ++ List.replicate (m - d) true)
      have hS7_tmp : S7 (Sum.inl KIter.tmp) = ((step st).take m).reverse := by
        simp [S7, S6, S5, ι, List.map_take, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
      have hS7_io : S7 (Sum.inl KIter.io) = [] := by
        simp [S7, S6, S5, S4, S_host, mergeStk, pinv, ι]
      have hev5 := evals_revMove prog (Sum.inl KIter.tmp) (Sum.inl KIter.io) (by simp)
        id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun v hv => by cases v; cases hv; rfl) (Sum.inl 5) (Sum.inl 6) rfl
        vInit rfl ((step st).take m).reverse [] S7 hS7_tmp hS7_io
      let S8 := Function.update (Function.update S7 (Sum.inl KIter.tmp) []) (Sum.inl KIter.io)
        ((((step st).take m).reverse.map (fun x => id (id x))).reverse ++ [])
      have hS8_eq : S8 = mkLoopS k m ((step st).take m) := by
        funext j
        cases j with
        | inl i =>
          cases i with
          | io => simp [S8, mkLoopS]
          | tmp => simp [S8, mkLoopS]
          | fuel => simp [S8, S7, S6, S5, S4, S_host, mkLoopS, mergeStk, pinv, ι]
          | cap =>
            have hdle : d ≤ m := Nat.min_le_right _ _
            have hrep : List.replicate d true ++ List.replicate (m - d) true =
                List.replicate m true := by
              rw [← List.replicate_add]
              congr 1; omega
            simp [S8, S7, mkLoopS, hrep]
          | cap2 => simp [S8, S7, mkLoopS]
        | inr k' =>
          by_cases hk : k' = M.tm.k₁
          · subst hk; simp [S8, S7, S6, mkLoopS, ι]
          · simp [S8, S7, S6, S5, S4, S_host, mkLoopS, mergeStk, pinv, haltList, ι, hk]
      have hrest := ih m ((step st).take m) (List.length_take_le m (step st))
      rw [← hS8_eq] at hrest
      have hall :=
        EvalsToInTime.trans _ _ _ _ _ _ hev6
          (EvalsToInTime.trans _ _ _ _ _ _ hev7
            (EvalsToInTime.trans _ _ _ _ _ _ hev8
              (EvalsToInTime.trans _ _ _ _ _ _ hevM
                (EvalsToInTime.trans _ _ _ _ _ _ hev9
                  (EvalsToInTime.trans _ _ _ _ _ _ hev10
                    (EvalsToInTime.trans _ _ _ _ _ _ hev11
                      (EvalsToInTime.trans _ _ _ _ _ _ hev5 hrest)))))))
      refine evals_weaken hall ?_
      have htm : M.time.eval st.length ≤ M.time.eval m := poly_eval_mono M.time hst
      have hqm : (step st).length ≤ Q.eval m :=
        (output_len_le_poly M st).trans (poly_eval_mono Q hst)
      have hdrop : (((step st).map M.outputAlphabet.invFun).drop m).length ≤ (step st).length := by
        simp [List.length_drop]
      have htake : ((step st).take m).length ≤ m := List.length_take_le m (step st)
      have hdle : d ≤ m := Nat.min_le_right _ _
      simp only [List.length_reverse, List.length_replicate, zero_add]
      have hmul : (k + 1) * (M.time.eval m + Q.eval m + 5 * m + 10) =
          k * (M.time.eval m + Q.eval m + 5 * m + 10) + (M.time.eval m + Q.eval m + 5 * m + 10) :=
        Nat.succ_mul k _
      omega
  -- Now run setup labels 0..5 on input `s`
  let p1 := splitUnary s
  let p2 := splitUnary p1.2
  let k := p1.1
  let m := p2.1
  let init := p2.2
  let S0 : ∀ j : IterK M.tm.K, List (Γ' j) := (initList tm' s).stk
  have hev0 := evals_splitUnary prog (Sum.inl KIter.io) (Sum.inl KIter.fuel) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
    (Sum.inl 0) (Sum.inl 1) rfl vInit rfl s [] S0
    (by simp [S0, initList, tm']) (by simp [S0, initList, tm'])
  let S1 := Function.update (Function.update S0 (Sum.inl KIter.io) p1.2) (Sum.inl KIter.fuel)
    (List.replicate k true ++ [])
  have hev1 := evals_splitUnary prog (Sum.inl KIter.io) (Sum.inl KIter.cap) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
    (Sum.inl 1) (Sum.inl 2) rfl vInit rfl p1.2 [] S1
    (by simp [S1]) (by simp [S1, S0, initList, tm'])
  let S2 := Function.update (Function.update S1 (Sum.inl KIter.io) init) (Sum.inl KIter.cap)
    (List.replicate m true ++ [])
  have hev2 := evals_revTake prog (Sum.inl KIter.io) (Sum.inl KIter.tmp) (Sum.inl KIter.cap)
    (Sum.inl KIter.cap2) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    id id id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 2) (Sum.inl 3) rfl
    vInit rfl m init [] 0 S2
    (by simp [S2]) (by simp [S2, S1, S0, initList, tm'])
    (by simp [S2]) (by simp [S2, S1, S0, initList, tm'])
  let d0 := min init.length m
  let S3 :=
    Function.update
      (Function.update
        (Function.update
          (Function.update S2 (Sum.inl KIter.io) (init.drop m))
          (Sum.inl KIter.tmp) (((init.take m).map (fun x => id (id x))).reverse ++ []))
        (Sum.inl KIter.cap) (List.replicate (m - d0) true))
      (Sum.inl KIter.cap2) (List.replicate (0 + d0) true)
  have hev3 := evals_drain prog (Sum.inl KIter.io) id getB setB
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases v; cases hv; rfl)
    (Sum.inl 3) (Sum.inl 4) rfl vInit rfl (init.drop m) S3 (by simp [S3])
  let S4 := Function.update S3 (Sum.inl KIter.io) []
  have hev4 := evals_revMove prog (Sum.inl KIter.cap2) (Sum.inl KIter.cap) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 4) (Sum.inl 5) rfl
    vInit rfl (List.replicate (0 + d0) true) (List.replicate (m - d0) true) S4
    (by simp [S4, S3]) (by simp [S4, S3])
  let S5 := Function.update (Function.update S4 (Sum.inl KIter.cap2) []) (Sum.inl KIter.cap)
    (((List.replicate (0 + d0) true).map (fun x => id (id x))).reverse ++ List.replicate (m - d0) true)
  have hev5 := evals_revMove prog (Sum.inl KIter.tmp) (Sum.inl KIter.io) (by simp)
    id id getB setB (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases v; cases hv; rfl) (Sum.inl 5) (Sum.inl 6) rfl
    vInit rfl (init.take m).reverse [] S5 (by simp [S5, S4, S3]) (by simp [S5, S4])
  let S6 := Function.update (Function.update S5 (Sum.inl KIter.tmp) []) (Sum.inl KIter.io)
    (((init.take m).reverse.map (fun x => id (id x))).reverse ++ [])
  have hS6_eq : S6 = mkLoopS k m (init.take m) := by
    funext j
    cases j with
    | inl i =>
      cases i with
      | io => simp [S6, mkLoopS]
      | tmp => simp [S6, mkLoopS]
      | fuel => simp [S6, S5, S4, S3, S2, S1, mkLoopS]
      | cap =>
        have hdle : d0 ≤ m := Nat.min_le_right _ _
        have hrep : List.replicate d0 true ++ List.replicate (m - d0) true =
            List.replicate m true := by
          rw [← List.replicate_add]
          congr 1; omega
        simp [S6, S5, mkLoopS, hrep]
      | cap2 => simp [S6, S5, mkLoopS]
    | inr k' => simp [S6, S5, S4, S3, S2, S1, S0, initList, tm', mkLoopS]
  have hevLoop := hloop k m (init.take m) (List.length_take_le m init)
  rw [← hS6_eq] at hevLoop
  have hall :=
    EvalsToInTime.trans _ _ _ _ _ _ hev0
      (EvalsToInTime.trans _ _ _ _ _ _ hev1
        (EvalsToInTime.trans _ _ _ _ _ _ hev2
          (EvalsToInTime.trans _ _ _ _ _ _ hev3
            (EvalsToInTime.trans _ _ _ _ _ _ hev4
              (EvalsToInTime.trans _ _ _ _ _ _ hev5 hevLoop)))))
  refine evals_weaken hall ?_
  have hp1 : k + p1.2.length ≤ s.length := splitUnaryBy_len id s
  have hp2 : m + init.length ≤ p1.2.length := splitUnaryBy_len id p1.2
  have hk_le : k ≤ s.length := by omega
  have hm_le : m ≤ s.length := by omega
  have hd0_le : d0 ≤ s.length := (Nat.min_le_right _ _).trans hm_le
  have htake0 : (init.take m).length ≤ s.length := (List.length_take_le m init).trans hm_le
  have hdrop0 : (init.drop m).length ≤ s.length := by simp [List.length_drop]; omega
  have htm_le : M.time.eval m ≤ M.time.eval s.length := poly_eval_mono M.time hm_le
  have hqm_le : Q.eval m ≤ Q.eval s.length := poly_eval_mono Q hm_le
  have hmul_le : k * (M.time.eval m + Q.eval m + 5 * m + 10) ≤
      s.length * (M.time.eval s.length + Q.eval s.length + 5 * s.length + 10) :=
    Nat.mul_le_mul hk_le (by omega)
  simp only [T, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, List.length_replicate, List.length_reverse, zero_add]
  omega

-- Section 8: Elementary linear/quadratic FinTM2 primitives

def pushListStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) : List (Γ k) → Stmt Γ Λ σ → Stmt Γ Λ σ
  | [], q => q
  | a :: as, q => push k (fun _ => a) (pushListStmt k as q)

lemma stepAux_pushListStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (L : List (Γ k)) (q : Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    stepAux (pushListStmt k L q) v S =
      stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushListStmt]
  | cons a as ih =>
    simp only [pushListStmt, stepAux]
    rw [ih (Function.update S k (a :: S k))]
    congr 1; funext j
    by_cases hj : j = k
    · subst hj; simp [List.reverse_cons, List.append_assoc]
    · simp [Function.update_of_ne hj]

noncomputable def poly_id :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) id := by
  let tm' : FinTM2 :=
    { K := Unit, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (), ΛFin := inferInstance
      σ := Unit, initialState := (), σFin := inferInstance, Γk₀Fin := inferInstance
      m := fun _ => halt }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 1
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  refine evals_weaken (evals_step_one _ _ _ ?_) (by simp)
  rfl

noncomputable def poly_const (c : List Bool) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun _ => c) := by
  let prog : Fin 2 → Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool)
    | 0 => drainStmt () id id (fun _ o => o) 0 1
    | 1 => pushListStmt () c.reverse halt
  let tm' : FinTM2 :=
    { K := Unit, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0, ΛFin := inferInstance
      σ := Option Bool, initialState := none, σFin := inferInstance, Γk₀Fin := inferInstance
      m := prog }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.X + Polynomial.C 2
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  let S0 : ∀ _ : Unit, List Bool := (initList tm' s).stk
  have hev0 := evals_drain prog () id id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun v hv => by cases hv; rfl) 0 1 rfl none rfl s S0 (by simp [S0, initList, tm'])
  have hstep1 : tm'.step ⟨some 1, none, Function.update S0 () []⟩ = some (haltList tm' c) := by
    simp only [FinTM2.step, TM2.step, tm', prog, stepAux_pushListStmt, stepAux, haltList]
    congr 2; funext u; cases u; simp
  have hev1 := evals_step_one _ _ _ hstep1
  refine evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ hev0 hev1) ?_
  simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

noncomputable def poly_unaryLen :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun s => List.replicate s.length true) := by
  let prog : Fin 2 → Stmt (fun _ : K2 => Bool) (Fin 2) (Option Bool)
    | 0 =>
      pop K2.k0 (fun _ o => o)
        (branch (fun v => v.isSome)
          (push K2.k1 (fun _ => true) (load (fun _ => none) (goto (fun _ => 0))))
          (goto (fun _ => 1)))
    | 1 => halt
  let tm' : FinTM2 :=
    { K := K2, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := K2.k0, k₁ := K2.k1, Γ := fun _ => Bool, Λ := Fin 2, main := 0, ΛFin := inferInstance
      σ := Option Bool, initialState := none, σFin := inferInstance, Γk₀Fin := inferInstance
      m := prog }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.X + Polynomial.C 2
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  have hloop : ∀ (L R : List Bool) (S : ∀ _ : K2, List Bool),
      S K2.k0 = L → S K2.k1 = R →
      EvalsToInTime tm'.step ⟨some 0, none, S⟩
        (some ⟨some 1, none, Function.update (Function.update S K2.k0 []) K2.k1
          (List.replicate L.length true ++ R)⟩) (L.length + 1) := by
    intro L
    induction L with
    | nil =>
      intro R S h0 h1
      have hst : tm'.step ⟨some 0, none, S⟩ = some ⟨some 1, none, S⟩ := by
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false]
        congr 2; funext k; cases k <;> simp [h0]
      have hupd : Function.update (Function.update S K2.k0 []) K2.k1
          (List.replicate 0 true ++ R) = S := by
        funext k; cases k <;> simp [h0, h1]
      rw [List.length_nil, hupd]
      exact evals_step_one _ _ _ hst
    | cons a t ih =>
      intro R S h0 h1
      let S1 := Function.update (Function.update S K2.k0 t) K2.k1 (true :: R)
      have hst : tm'.step ⟨some 0, none, S⟩ = some ⟨some 0, none, S1⟩ := by
        have ha : (S K2.k0).head? = some a := by simp [h0]
        have ht : (S K2.k0).tail = t := by simp [h0]
        have hk1 : Function.update S K2.k0 t K2.k1 = R := by simp [h1]
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, ha, ht, Option.isSome_some,
          Bool.cond_true, hk1, S1]
        rfl
      have hrest := ih (true :: R) S1 (by simp [S1]) (by simp [S1])
      have hfin : Function.update (Function.update S1 K2.k0 []) K2.k1
          (List.replicate t.length true ++ (true :: R)) =
          Function.update (Function.update S K2.k0 []) K2.k1
          (List.replicate (a :: t).length true ++ R) := by
        funext k; cases k with
        | k0 => simp
        | k1 =>
          simp only [Function.update_self, List.length_cons]
          rw [List.replicate_succ']; simp [List.append_assoc]
      rw [hfin] at hrest
      exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hst) hrest)
        (by simp)
  let S0 : ∀ _ : K2, List Bool := (initList tm' s).stk
  have hev0 := hloop s [] S0 (by simp [S0, initList, tm']) (by simp [S0, initList, tm'])
  have hhalt : (⟨none, none, Function.update (Function.update S0 K2.k0 []) K2.k1
      (List.replicate s.length true ++ [])⟩ : tm'.Cfg) = haltList tm' (List.replicate s.length true) := by
    dsimp only [haltList, tm']; congr 1; funext k; cases k <;> simp
  have hev1 : EvalsToInTime tm'.step
      ⟨some 1, none, Function.update (Function.update S0 K2.k0 []) K2.k1
        (List.replicate s.length true ++ [])⟩
      (some (haltList tm' (List.replicate s.length true))) 1 :=
    evals_step_one _ _ _ (by rw [← hhalt]; rfl)
  refine evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ hev0 hev1) ?_
  simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega

def unaryMulFn (s : List Bool) : List Bool :=
  let p1 := splitUnary s
  let p2 := splitUnary p1.2
  List.replicate (p1.1 * p2.1) true

lemma unaryMulFn_spec (a b : ℕ) :
    unaryMulFn (List.replicate a true ++ [false] ++ List.replicate b true ++ [false]) =
      List.replicate (a * b) true := by
  unfold unaryMulFn
  dsimp only
  have h1 : splitUnary (List.replicate a true ++ [false] ++ List.replicate b true ++ [false]) =
      (a, List.replicate b true ++ [false]) := by
    have := splitUnary_replicate a (List.replicate b true ++ [false])
    simpa [List.append_assoc] using this
  have h2 : splitUnary (List.replicate b true ++ [false]) = (b, []) := by
    simpa using splitUnary_replicate b []
  rw [h1, h2]

inductive K5 | io | a | b | b2 | out deriving DecidableEq

instance : Fintype K5 :=
  ⟨{K5.io, K5.a, K5.b, K5.b2, K5.out}, fun x => by cases x <;> simp⟩

noncomputable def poly_unaryMul :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      unaryMulFn := by
  let prog : Fin 8 → Stmt (fun _ : K5 => Bool) (Fin 8) (Option Bool)
    | 0 => splitUnaryStmt K5.io K5.a id id id (fun _ o => o) 0 1
    | 1 => splitUnaryStmt K5.io K5.b id id id (fun _ o => o) 1 2
    | 2 => drainStmt K5.io id id (fun _ o => o) 2 3
    | 3 =>
      pop K5.a (fun _ o => o)
        (branch (fun v => v.isSome)
          (load (fun _ => none) (goto (fun _ => 4)))
          (goto (fun _ => 6)))
    | 4 => revCopy2Stmt K5.b K5.out K5.b2 id id id id (fun _ o => o) 4 5
    | 5 => revMoveStmt K5.b2 K5.b id id id (fun _ o => o) 5 3
    | 6 => drainStmt K5.b id id (fun _ o => o) 6 7
    | 7 => halt
  let tm' : FinTM2 :=
    { K := K5, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := K5.io, k₁ := K5.out, Γ := fun _ => Bool, Λ := Fin 8, main := 0, ΛFin := inferInstance
      σ := Option Bool, initialState := none, σFin := inferInstance, Γk₀Fin := inferInstance
      m := prog }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 7 * Polynomial.X + Polynomial.C 10
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  let mkMulS (a b c : ℕ) : ∀ _ : K5, List Bool :=
    Function.update
      (Function.update
        (Function.update (fun _ => []) K5.a (List.replicate a true))
        K5.b (List.replicate b true))
      K5.out (List.replicate c true)
  have hloop : ∀ (a b c : ℕ),
      EvalsToInTime tm'.step
        ⟨some 3, none, mkMulS a b c⟩
        (some (haltList tm' (List.replicate (a * b + c) true)))
        (a * (2 * b + 3) + b + 3) := by
    intro a
    induction a with
    | zero =>
      intro b c
      let S0 := mkMulS 0 b c
      have hst3 : tm'.step ⟨some 3, none, S0⟩ = some ⟨some 6, none, S0⟩ := by
        have ha : S0 K5.a = [] := by simp [S0, mkMulS]
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, ha, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false]
        congr 2; funext k; cases k <;> simp [S0, mkMulS]
      have hev3 := evals_step_one _ _ _ hst3
      have hev6 := evals_drain prog K5.b id id (fun _ o => o)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases hv; rfl)
        6 7 rfl none rfl (List.replicate b true) S0 (by simp [S0, mkMulS])
      have hhalt : (⟨none, none, Function.update S0 K5.b []⟩ : tm'.Cfg) =
          haltList tm' (List.replicate (0 * b + c) true) := by
        dsimp only [haltList, tm']; congr 1; funext k; cases k <;> simp [S0, mkMulS]
      have hev7 : EvalsToInTime tm'.step ⟨some 7, none, Function.update S0 K5.b []⟩
          (some (haltList tm' (List.replicate (0 * b + c) true))) 1 :=
        evals_step_one _ _ _ (by rw [← hhalt]; rfl)
      refine evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ hev3
        (EvalsToInTime.trans _ _ _ _ _ _ hev6 hev7)) ?_
      simp; omega
    | succ a ih =>
      intro b c
      let S0 := mkMulS (a + 1) b c
      let S1 := Function.update S0 K5.a (List.replicate a true)
      have hst3 : tm'.step ⟨some 3, none, S0⟩ = some ⟨some 4, none, S1⟩ := by
        have ha : S0 K5.a = true :: List.replicate a true := by
          simp [S0, mkMulS, List.replicate_succ]
        have ha1 : (S0 K5.a).head? = some true := by simp [ha]
        have ha2 : (S0 K5.a).tail = List.replicate a true := by simp [ha]
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, ha1, ha2, Option.isSome_some,
          Bool.cond_true, S1]
        rfl
      have hev3 := evals_step_one _ _ _ hst3
      have hev4 := evals_revCopy2 prog K5.b K5.out K5.b2 (by simp) (by simp) (by simp)
        id id id id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun v hv => by cases hv; rfl) 4 5 rfl none rfl
        (List.replicate b true) (List.replicate c true) [] S1
        (by simp [S1, S0, mkMulS]) (by simp [S1, S0, mkMulS]) (by simp [S1, S0, mkMulS])
      let S2 := Function.update
        (Function.update (Function.update S1 K5.b []) K5.out
          (((List.replicate b true).map (fun x => id (id x))).reverse ++ List.replicate c true))
        K5.b2 (((List.replicate b true).map (fun x => id (id x))).reverse ++ [])
      have hev5 := evals_revMove prog K5.b2 K5.b (by simp) id id id (fun _ o => o)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases hv; rfl)
        5 3 rfl none rfl (List.replicate b true) [] S2 (by simp [S2]) (by simp [S2])
      let S3 := Function.update (Function.update S2 K5.b2 []) K5.b
        (((List.replicate b true).map (fun x => id (id x))).reverse ++ [])
      have hS3_eq : S3 = mkMulS a b (b + c) := by
        funext k
        cases k with
        | out =>
          simp [S3, S2, mkMulS]
        | _ => simp [S3, S2, S1, S0, mkMulS]
      have hrest := ih b (b + c)
      rw [← hS3_eq, show a * b + (b + c) = (a + 1) * b + c by ring] at hrest
      have hall := EvalsToInTime.trans _ _ _ _ _ _ hev3
        (EvalsToInTime.trans _ _ _ _ _ _ hev4
          (EvalsToInTime.trans _ _ _ _ _ _ hev5 hrest))
      refine evals_weaken hall ?_
      simp only [List.length_replicate]
      have hmul : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) := Nat.succ_mul a _
      omega
  let p1 := splitUnary s
  let p2 := splitUnary p1.2
  let S0 : ∀ _ : K5, List Bool := (initList tm' s).stk
  have hev0 := evals_splitUnary prog K5.io K5.a (by simp) id id id (fun _ o => o)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases hv; rfl) 0 1 rfl
    none rfl s [] S0 (by simp [S0, initList, tm']) (by simp [S0, initList, tm'])
  let S1 := Function.update (Function.update S0 K5.io p1.2) K5.a (List.replicate p1.1 true ++ [])
  have hev1 := evals_splitUnary prog K5.io K5.b (by simp) id id id (fun _ o => o)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases hv; rfl) 1 2 rfl
    none rfl p1.2 [] S1 (by simp [S1]) (by simp [S1, S0, initList, tm'])
  let S2 := Function.update (Function.update S1 K5.io p2.2) K5.b (List.replicate p2.1 true ++ [])
  have hev2 := evals_drain prog K5.io id id (fun _ o => o)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by cases hv; rfl) 2 3 rfl
    none rfl p2.2 S2 (by simp [S2])
  let S3 := Function.update S2 K5.io []
  have hS3_eq : S3 = mkMulS p1.1 p2.1 0 := by
    funext k; cases k <;> simp [S3, S2, S1, S0, initList, tm', mkMulS]
  have hevLoop := hloop p1.1 p2.1 0
  rw [← hS3_eq, add_zero] at hevLoop
  have hall := EvalsToInTime.trans _ _ _ _ _ _ hev0
    (EvalsToInTime.trans _ _ _ _ _ _ hev1
      (EvalsToInTime.trans _ _ _ _ _ _ hev2 hevLoop))
  refine evals_weaken hall ?_
  have hp1 : p1.1 + p1.2.length ≤ s.length := splitUnaryBy_len id s
  have hp2 : p2.1 + p2.2.length ≤ p1.2.length := splitUnaryBy_len id p1.2
  have hmul : p1.1 * (2 * p2.1 + 3) ≤ s.length * (2 * s.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

noncomputable def poly_drop2 :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun s => s.drop 2) := by
  let prog : Unit → Stmt (fun _ : Unit => Bool) Unit Unit :=
    fun _ => pop () (fun _ _ => ()) (pop () (fun _ _ => ()) halt)
  let tm' : FinTM2 :=
    { K := Unit, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (), ΛFin := inferInstance
      σ := Unit, initialState := (), σFin := inferInstance, Γk₀Fin := inferInstance
      m := prog }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 1
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  refine evals_weaken (evals_step_one _ _ _ ?_) (by simp)
  have htail2 : s.tail.tail = s.drop 2 := by
    rcases s with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
  simp only [FinTM2.step, TM2.step, tm', prog, initList, haltList, stepAux, Function.update_self]
  congr 2; funext u; cases u; simp [htail2]

noncomputable def poly_head2 :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun s => s.take 2) := by
  let prog2 : Fin 3 → Stmt (fun _ : Unit => Bool) (Fin 3) (Option Bool × Option Bool × Option Bool)
    | 0 =>
      pop () (fun _ o => (o, none, none))
        (pop () (fun v o => (v.1, o, none)) (goto (fun _ => 1)))
    | 1 =>
      drainStmt () id (fun v => v.2.2) (fun v o => (v.1, v.2.1, o)) 1 2
    | 2 =>
      branch (fun v => v.2.1.isSome)
        (push () (fun v => v.2.1.getD false)
          (branch (fun v => v.1.isSome)
            (push () (fun v => v.1.getD false) (load (fun _ => (none, none, none)) halt))
            (load (fun _ => (none, none, none)) halt)))
        (branch (fun v => v.1.isSome)
          (push () (fun v => v.1.getD false) (load (fun _ => (none, none, none)) halt))
          (load (fun _ => (none, none, none)) halt))
  let tm' : FinTM2 :=
    { K := Unit, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 3, main := 0, ΛFin := inferInstance
      σ := Option Bool × Option Bool × Option Bool
      initialState := (none, none, none), σFin := inferInstance, Γk₀Fin := inferInstance
      m := prog2 }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.X + Polynomial.C 4
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  rcases s with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have h0 : tm'.step (initList tm' []) = some ⟨some 1, (none, none, none), fun _ => []⟩ := by
      simp only [FinTM2.step, TM2.step, tm', prog2, initList, stepAux]
      apply congrArg some; congr 1
    have h1 : tm'.step ⟨some 1, (none, none, none), fun _ => []⟩ =
        some ⟨some 2, (none, none, none), fun _ => []⟩ := by
      simp only [FinTM2.step, TM2.step, tm', prog2, drainStmt, stepAux]
      apply congrArg some; congr 1
    have h2 : tm'.step ⟨some 2, (none, none, none), fun _ => []⟩ = some (haltList tm' []) := by
      simp only [FinTM2.step, TM2.step, tm', prog2, haltList, stepAux]
      apply congrArg some; congr 1
    exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ h0)
      (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ h1) (evals_step_one _ _ _ h2)))
      (by simp)
  · have h0 : tm'.step (initList tm' [a]) = some ⟨some 1, (some a, none, none), fun _ => []⟩ := by
      simp only [FinTM2.step, TM2.step, tm', prog2, initList, stepAux]
      apply congrArg some; congr 1
    have h1 : tm'.step ⟨some 1, (some a, none, none), fun _ => []⟩ =
        some ⟨some 2, (some a, none, none), fun _ => []⟩ := by
      simp only [FinTM2.step, TM2.step, tm', prog2, drainStmt, stepAux]
      apply congrArg some; congr 1
    have h2 : tm'.step ⟨some 2, (some a, none, none), fun _ => []⟩ = some (haltList tm' [a]) := by
      simp only [FinTM2.step, TM2.step, tm', prog2, haltList, stepAux, Option.isSome_none,
        Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some]
      apply congrArg some; congr 1
    exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ h0)
      (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ h1) (evals_step_one _ _ _ h2)))
      (by simp)
  · have h0 : tm'.step (initList tm' (a :: b :: t)) =
        some ⟨some 1, (some a, some b, none), fun _ => t⟩ := by
      simp only [FinTM2.step, TM2.step, tm', prog2, initList, stepAux]
      apply congrArg some; congr 1
    have hev1 := evals_drain prog2 () id (fun v => v.2.2) (fun v o => (v.1, v.2.1, o))
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v hv => by rcases v with ⟨x, y, z⟩; cases hv; rfl)
      1 2 rfl (some a, some b, none) rfl t (fun _ => t) rfl
    have h2 : tm'.step ⟨some 2, (some a, some b, none), Function.update (fun _ => t) () []⟩ =
        some (haltList tm' [a, b]) := by
      simp only [FinTM2.step, TM2.step, tm', prog2, haltList, stepAux, Option.isSome_some,
        Bool.cond_true, Option.getD_some]
      apply congrArg some; congr 1
    refine evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ h0)
      (EvalsToInTime.trans _ _ _ _ _ _ hev1 (evals_step_one _ _ _ h2))) ?_
    simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, List.length_cons]
    omega

def takeUntilPair (d₁ d₂ : Bool) : List Bool → List Bool
  | a :: b :: rest =>
    if a = d₁ ∧ b = d₂ then [a, b]
    else a :: b :: takeUntilPair d₁ d₂ rest
  | s => s

def dropUntilPair (d₁ d₂ : Bool) : List Bool → List Bool
  | a :: b :: rest =>
    if a = d₁ ∧ b = d₂ then rest
    else dropUntilPair d₁ d₂ rest
  | _ => []

lemma takeUntilPair_length_le (d₁ d₂ : Bool) (s : List Bool) :
    (takeUntilPair d₁ d₂ s).length ≤ s.length := by
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | h n ih =>
    subst hlen
    rcases s with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [takeUntilPair]
    · simp [takeUntilPair]
    · simp only [takeUntilPair]
      split_ifs
      · simp
      · have h1 := ih rest.length (by simp) rest rfl
        simp only [List.length_cons]; omega

noncomputable def poly_dropUntilPair (d₁ d₂ : Bool) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (dropUntilPair d₁ d₂) := by
  let prog : Fin 2 → Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool × Option Bool)
    | 0 =>
      pop () (fun _ o => (o, none))
        (branch (fun v => v.1.isSome)
          (pop () (fun v o => (v.1, o))
            (branch (fun v => v.2.isSome)
              (branch (fun v => (v.1 == some d₁) && (v.2 == some d₂))
                (load (fun _ => (none, none)) (goto (fun _ => 1)))
                (load (fun _ => (none, none)) (goto (fun _ => 0))))
              (load (fun _ => (none, none)) (goto (fun _ => 1)))))
          (goto (fun _ => 1)))
    | 1 => halt
  let tm' : FinTM2 :=
    { K := Unit, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0, ΛFin := inferInstance
      σ := Option Bool × Option Bool, initialState := (none, none), σFin := inferInstance
      Γk₀Fin := inferInstance, m := prog }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.X + Polynomial.C 2
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  have hscan : ∀ (n : ℕ) (L : List Bool), L.length = n →
      EvalsToInTime tm'.step
        ⟨some 0, (none, none), fun _ => L⟩
        (some ⟨some 1, (none, none), fun _ => dropUntilPair d₁ d₂ L⟩) (L.length + 1) := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ (L : List Bool), L.length = n →
      EvalsToInTime tm'.step
        ⟨some 0, (none, none), fun _ => L⟩
        (some ⟨some 1, (none, none), fun _ => dropUntilPair d₁ d₂ L⟩) (L.length + 1)) n ?_
    intro n ih L hL
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · refine evals_step_one _ _ _ ?_
      simp only [FinTM2.step, TM2.step, tm', prog, stepAux, dropUntilPair, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false]
      apply congrArg some; congr 1
    · refine evals_weaken (evals_step_one _ _ _ ?_) (by simp)
      simp only [FinTM2.step, TM2.step, tm', prog, stepAux, dropUntilPair]
      apply congrArg some; congr 1
    · by_cases hmatch : a = d₁ ∧ b = d₂
      · rcases hmatch with ⟨rfl, rfl⟩
        refine evals_weaken (evals_step_one _ _ _ ?_) (by simp)
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, dropUntilPair,
          List.head?_cons, List.tail_cons, Function.update_self,
          Option.isSome_some, Bool.cond_true, beq_self_eq_true, Bool.and_self]
        apply congrArg some; congr 1
      · have hcond : ((some a == some d₁) && (some b == some d₂)) = false := by
          cases a <;> cases b <;> cases d₁ <;> cases d₂ <;> simp_all
        have hstep : tm'.step ⟨some 0, (none, none), fun _ => a :: b :: rest⟩ =
            some ⟨some 0, (none, none), fun _ => rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm', prog, stepAux,
            List.head?_cons, List.tail_cons, Function.update_self,
            Option.isSome_some, Bool.cond_true, hcond, Bool.cond_false]
          apply congrArg some; congr 1
        have hrest := ih rest.length (by simp [← hL]) rest rfl
        have hdrop : dropUntilPair d₁ d₂ (a :: b :: rest) = dropUntilPair d₁ d₂ rest := by
          simp [dropUntilPair, hmatch]
        rw [hdrop]
        exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hstep) hrest)
          (by simp)
  have hev0 := hscan s.length s rfl
  have hinit : initList tm' s = ⟨some 0, (none, none), fun _ => s⟩ := by
    dsimp only [initList, tm']; congr 1
  have hev1 : EvalsToInTime tm'.step
      ⟨some 1, (none, none), fun _ => dropUntilPair d₁ d₂ s⟩
      (some (haltList tm' (dropUntilPair d₁ d₂ s))) 1 :=
    evals_step_one _ _ _ (by
      simp only [FinTM2.step, TM2.step, tm', prog, stepAux, haltList]
      apply congrArg some; congr 1)
  change EvalsToInTime tm'.step (initList tm' s) (some (haltList tm' (dropUntilPair d₁ d₂ s))) _
  rw [hinit]
  refine evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ hev0 hev1) ?_
  simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega

noncomputable def poly_takeUntilPair (d₁ d₂ : Bool) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (takeUntilPair d₁ d₂) := by
  let prog : Fin 4 → Stmt (fun _ : K2 => Bool) (Fin 4) (Option Bool × Option Bool)
    | 0 =>
      pop K2.k0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome)
          (pop K2.k0 (fun v o => (v.1, o))
            (branch (fun v => v.2.isSome)
              (push K2.k1 (fun v => v.1.getD false)
                (push K2.k1 (fun v => v.2.getD false)
                  (branch (fun v => (v.1 == some d₁) && (v.2 == some d₂))
                    (load (fun _ => (none, none)) (goto (fun _ => 1)))
                    (load (fun _ => (none, none)) (goto (fun _ => 0))))))
              (push K2.k1 (fun v => v.1.getD false)
                (load (fun _ => (none, none)) (goto (fun _ => 2))))))
          (goto (fun _ => 2)))
    | 1 => drainStmt K2.k0 id (fun v => v.1) (fun v o => (o, v.2)) 1 2
    | 2 => revMoveStmt K2.k1 K2.k0 id id (fun v => v.1) (fun v o => (o, v.2)) 2 3
    | 3 => halt
  let tm' : FinTM2 :=
    { K := K2, kDecidableEq := inferInstance, kFin := inferInstance
      k₀ := K2.k0, k₁ := K2.k0, Γ := fun _ => Bool, Λ := Fin 4, main := 0, ΛFin := inferInstance
      σ := Option Bool × Option Bool, initialState := (none, none), σFin := inferInstance
      Γk₀Fin := inferInstance, m := prog }
  refine
    { tm := tm', inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
      outputsFun := fun s => ?_ }
  have hmap_id : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
  rw [hmap_id, hmap_id]
  have hscan : ∀ (n : ℕ) (L R : List Bool) (S : ∀ _ : K2, List Bool),
      L.length = n → S K2.k0 = L → S K2.k1 = R →
      EvalsToInTime tm'.step
        ⟨some 0, (none, none), S⟩
        (some ⟨some 2, (none, none),
          Function.update (Function.update S K2.k0 []) K2.k1
            ((takeUntilPair d₁ d₂ L).reverse ++ R)⟩) (L.length + 2) := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ (L R : List Bool) (S : ∀ _ : K2, List Bool),
      L.length = n → S K2.k0 = L → S K2.k1 = R →
      EvalsToInTime tm'.step
        ⟨some 0, (none, none), S⟩
        (some ⟨some 2, (none, none),
          Function.update (Function.update S K2.k0 []) K2.k1
            ((takeUntilPair d₁ d₂ L).reverse ++ R)⟩) (L.length + 2)) n ?_
    intro n ih L R S hL h0 h1
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · have hst : tm'.step ⟨some 0, (none, none), S⟩ = some ⟨some 2, (none, none), S⟩ := by
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false]
        congr 2; funext k; cases k <;> simp [h0]
      have hupd : Function.update (Function.update S K2.k0 []) K2.k1
          ((takeUntilPair d₁ d₂ []).reverse ++ R) = S := by
        funext k; cases k <;> simp [takeUntilPair, h0, h1]
      rw [hupd]
      exact evals_weaken (evals_step_one _ _ _ hst) (by simp)
    · have hst : tm'.step ⟨some 0, (none, none), S⟩ =
          some ⟨some 2, (none, none),
            Function.update (Function.update S K2.k0 []) K2.k1 (a :: R)⟩ := by
        have ha : (S K2.k0).head? = some a := by simp [h0]
        have ht : (S K2.k0).tail = [] := by simp [h0]
        have hk1 : Function.update S K2.k0 [] K2.k1 = R := by simp [h1]
        simp only [FinTM2.step, TM2.step, tm', prog, stepAux, ha, ht, Option.isSome_some,
          Bool.cond_true, Function.update_self, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, Option.getD_some]
        apply congrArg some; congr 1; funext k; cases k <;> simp [h1]
      have hupd : Function.update (Function.update S K2.k0 []) K2.k1
          ((takeUntilPair d₁ d₂ [a]).reverse ++ R) =
          Function.update (Function.update S K2.k0 []) K2.k1 (a :: R) := by
        simp [takeUntilPair]
      rw [hupd]
      exact evals_weaken (evals_step_one _ _ _ hst) (by simp)
    · by_cases hmatch : a = d₁ ∧ b = d₂
      · rcases hmatch with ⟨rfl, rfl⟩
        let S1 := Function.update (Function.update S K2.k0 rest) K2.k1 (b :: a :: R)
        have hst : tm'.step ⟨some 0, (none, none), S⟩ = some ⟨some 1, (none, none), S1⟩ := by
          have ha : (S K2.k0).head? = some a := by simp [h0]
          have ht : (S K2.k0).tail = b :: rest := by simp [h0]
          simp only [FinTM2.step, TM2.step, tm', prog, stepAux, ha, ht, Option.isSome_some,
            Bool.cond_true, Function.update_self, List.head?_cons, List.tail_cons,
            Option.getD_some, beq_self_eq_true, Bool.and_self]
          congr 2; funext k; cases k <;> simp [S1, h1]
        have hev1 := evals_drain prog K2.k0 id (fun v => v.1) (fun v o => (o, v.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl)
          (fun v hv => by rcases v with ⟨x, y⟩; cases hv; rfl)
          1 2 rfl (none, none) rfl rest S1 (by simp [S1])
        have hfin : Function.update S1 K2.k0 [] =
            Function.update (Function.update S K2.k0 []) K2.k1
              ((takeUntilPair a b (a :: b :: rest)).reverse ++ R) := by
          funext k; cases k <;> simp [S1, takeUntilPair]
        rw [hfin] at hev1
        exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hst) hev1)
          (by simp)
      · have hcond : ((some a == some d₁) && (some b == some d₂)) = false := by
          cases a <;> cases b <;> cases d₁ <;> cases d₂ <;> simp_all
        let S1 := Function.update (Function.update S K2.k0 rest) K2.k1 (b :: a :: R)
        have hst : tm'.step ⟨some 0, (none, none), S⟩ = some ⟨some 0, (none, none), S1⟩ := by
          have ha : (S K2.k0).head? = some a := by simp [h0]
          have ht : (S K2.k0).tail = b :: rest := by simp [h0]
          simp only [FinTM2.step, TM2.step, tm', prog, stepAux, ha, ht, Option.isSome_some,
            Bool.cond_true, Function.update_self, List.head?_cons, List.tail_cons,
            Option.getD_some, hcond, Bool.cond_false]
          congr 2; funext k; cases k <;> simp [S1, h1]
        have hrest := ih rest.length (by simp [← hL]) rest (b :: a :: R) S1 rfl
          (by simp [S1]) (by simp [S1])
        have hfin : Function.update (Function.update S1 K2.k0 []) K2.k1
            ((takeUntilPair d₁ d₂ rest).reverse ++ (b :: a :: R)) =
            Function.update (Function.update S K2.k0 []) K2.k1
              ((takeUntilPair d₁ d₂ (a :: b :: rest)).reverse ++ R) := by
          funext k; cases k with
          | k0 => simp
          | k1 =>
            simp [takeUntilPair, hmatch, List.reverse_cons, List.append_assoc]
        rw [hfin] at hrest
        exact evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ (evals_step_one _ _ _ hst) hrest)
          (by simp)
  let S0 : ∀ _ : K2, List Bool := (initList tm' s).stk
  have hev0 := hscan s.length s [] S0 rfl (by simp [S0, initList, tm']) (by simp [S0, initList, tm'])
  let S1 := Function.update (Function.update S0 K2.k0 []) K2.k1 ((takeUntilPair d₁ d₂ s).reverse ++ [])
  have hev1 := evals_revMove prog K2.k1 K2.k0 (by simp) id id (fun v => v.1) (fun v o => (o, v.2))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v hv => by rcases v with ⟨x, y⟩; cases hv; rfl)
    2 3 rfl (none, none) rfl (takeUntilPair d₁ d₂ s).reverse [] S1 (by simp [S1]) (by simp [S1])
  let S2 := Function.update (Function.update S1 K2.k1 []) K2.k0
    ((((takeUntilPair d₁ d₂ s).reverse).map (fun x => id (id x))).reverse ++ [])
  have hhalt : (⟨none, (none, none), S2⟩ : tm'.Cfg) = haltList tm' (takeUntilPair d₁ d₂ s) := by
    dsimp only [haltList, tm']; congr 1; funext k; cases k <;> simp [S2]
  have hev2 : EvalsToInTime tm'.step ⟨some 3, (none, none), S2⟩
      (some (haltList tm' (takeUntilPair d₁ d₂ s))) 1 :=
    evals_step_one _ _ _ (by rw [← hhalt]; rfl)
  refine evals_weaken (EvalsToInTime.trans _ _ _ _ _ _ hev0
    (EvalsToInTime.trans _ _ _ _ _ _ hev1 hev2)) ?_
  have hlen := takeUntilPair_length_le d₁ d₂ s
  simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    List.length_reverse]
  omega

-- Section 9: Opaque `InP` Prop API + `inP_unaryPoly` + `inP_iterPoly`

def InP (f : List Bool → List Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)

lemma inP_id : InP id := ⟨poly_id⟩
lemma inP_const (c : List Bool) : InP (fun _ => c) := ⟨poly_const c⟩
lemma inP_comp {f g : List Bool → List Bool} (hf : InP f) (hg : InP g) :
    InP (fun s => g (f s)) := by
  rcases hf with ⟨Mf⟩; rcases hg with ⟨Mg⟩; exact ⟨poly_comp Mf Mg⟩
lemma inP_append {f g : List Bool → List Bool} (hf : InP f) (hg : InP g) :
    InP (fun s => f s ++ g s) := by
  rcases hf with ⟨Mf⟩; rcases hg with ⟨Mg⟩; exact ⟨poly_append Mf Mg⟩
lemma inP_ite_eq (c : List Bool) {fc ft fe : List Bool → List Bool}
    (hc : InP fc) (ht : InP ft) (he : InP fe) :
    InP (fun s => if fc s = c then ft s else fe s) := by
  rcases hc with ⟨Mc⟩; rcases ht with ⟨Mt⟩; rcases he with ⟨Me⟩
  exact ⟨poly_ite_eq_const c Mc Mt Me⟩
lemma inP_iter {step : List Bool → List Bool} (hs : InP step) :
    InP (polyIterFn step) := by
  rcases hs with ⟨Ms⟩; exact ⟨poly_iter_capped Ms⟩
lemma inP_unaryLen : InP (fun s => List.replicate s.length true) := ⟨poly_unaryLen⟩
lemma inP_unaryMul : InP unaryMulFn := ⟨poly_unaryMul⟩
lemma inP_drop2 : InP (fun s => s.drop 2) := ⟨poly_drop2⟩
lemma inP_head2 : InP (fun s => s.take 2) := ⟨poly_head2⟩
lemma inP_dropUntilPair (d₁ d₂ : Bool) : InP (dropUntilPair d₁ d₂) := ⟨poly_dropUntilPair d₁ d₂⟩
lemma inP_takeUntilPair (d₁ d₂ : Bool) : InP (takeUntilPair d₁ d₂) := ⟨poly_takeUntilPair d₁ d₂⟩

lemma inP_congr {f g : List Bool → List Bool} (h : ∀ s, f s = g s) (hf : InP f) : InP g := by
  have : f = g := funext h
  rwa [← this]

lemma inP_unaryMul_of {f g : List Bool → ℕ}
    (hf : InP (fun s => List.replicate (f s) true))
    (hg : InP (fun s => List.replicate (g s) true)) :
    InP (fun s => List.replicate (f s * g s) true) := by
  have h1 := inP_append (inP_append hf (inP_const [false])) (inP_append hg (inP_const [false]))
  have h2 := inP_comp h1 inP_unaryMul
  refine inP_congr (fun s => ?_) h2
  simpa [List.append_assoc] using unaryMulFn_spec (f s) (g s)

lemma inP_unaryAdd_of {f g : List Bool → ℕ}
    (hf : InP (fun s => List.replicate (f s) true))
    (hg : InP (fun s => List.replicate (g s) true)) :
    InP (fun s => List.replicate (f s + g s) true) := by
  refine inP_congr (fun s => ?_) (inP_append hf hg)
  exact (List.replicate_add (f s) (g s) true).symm

lemma inP_unaryPowLen (d : ℕ) : InP (fun s => List.replicate (s.length ^ d) true) := by
  induction d with
  | zero =>
    simpa using inP_const [true]
  | succ d ih =>
    refine inP_congr (fun s => ?_) (inP_unaryMul_of ih inP_unaryLen)
    simp [pow_succ]

lemma inP_unaryPoly (p : Polynomial ℕ) :
    InP (fun s => List.replicate (p.eval s.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    refine inP_congr (fun s => ?_) (inP_unaryAdd_of ihp ihq)
    simp [Polynomial.eval_add]
  | monomial n a =>
    have hc : InP (fun _ => List.replicate a true) := inP_const (List.replicate a true)
    refine inP_congr (fun s => ?_) (inP_unaryMul_of hc (inP_unaryPowLen n))
    simp [Polynomial.eval_monomial]

lemma inP_iterPoly (K M : Polynomial ℕ) {step : List Bool → List Bool} (hs : InP step) :
    InP (fun s => iterCapped step (K.eval s.length) (M.eval s.length) s) := by
  have hprep : InP (fun s =>
      List.replicate (K.eval s.length) true ++ [false] ++
        List.replicate (M.eval s.length) true ++ [false] ++ s) :=
    inP_append
      (inP_append
        (inP_append
          (inP_append (inP_unaryPoly K) (inP_const [false]))
          (inP_unaryPoly M))
        (inP_const [false]))
      inP_id
  refine inP_congr (fun s => ?_) (inP_comp hprep (inP_iter hs))
  dsimp only [polyIterFn]
  have h1 : splitUnary (List.replicate (K.eval s.length) true ++ [false] ++
      List.replicate (M.eval s.length) true ++ [false] ++ s) =
      (K.eval s.length, List.replicate (M.eval s.length) true ++ [false] ++ s) := by
    have := splitUnary_replicate (K.eval s.length)
      (List.replicate (M.eval s.length) true ++ [false] ++ s)
    simpa [List.append_assoc] using this
  rw [h1, splitUnary_replicate]

end AKSTM2

namespace AKSPolyCompile

open Polynomial
open scoped Classical

noncomputable section

open AKSTM2 (iterCapped iterCapped_eq_iterate takeUntilPair dropUntilPair)

/-- Abstract polynomial-time closure interface instantiated by `AKSTM2`. -/
structure PolyLib where
  InP : (List Bool → List Bool) → Prop
  inP_id : InP id
  inP_const : ∀ c, InP (fun _ => c)
  inP_comp : ∀ {f g}, InP f → InP g → InP (fun s => g (f s))
  inP_append : ∀ {f g}, InP f → InP g → InP (fun s => f s ++ g s)
  inP_ite_eq : ∀ c {fc ft fe}, InP fc → InP ft → InP fe →
    InP (fun s => if fc s = c then ft s else fe s)
  inP_iterPoly : ∀ (K M : Polynomial ℕ) {step}, InP step →
    InP (fun s => iterCapped step (K.eval s.length) (M.eval s.length) s)
  inP_drop2 : InP (fun s => s.drop 2)
  inP_head2 : InP (fun s => s.take 2)
  inP_dropUntilPair : ∀ d₁ d₂, InP (dropUntilPair d₁ d₂)
  inP_takeUntilPair : ∀ d₁ d₂, InP (takeUntilPair d₁ d₂)

lemma PolyLib.inP_congr (L : PolyLib) {f g : List Bool → List Bool}
    (h : ∀ s, f s = g s) (hf : L.InP f) : L.InP g := by
  have : f = g := funext h
  rwa [← this]

lemma PolyLib.of_eq (L : PolyLib) {f g : List Bool → List Bool}
    (hf : L.InP f) (h : ∀ s, f s = g s) : L.InP g :=
  L.inP_congr h hf

-- Section 1: Self-delimiting encodings `encBits`, `encNat`, `encList` and tuple projections

def encBits (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false, false]

def encNat (n : ℕ) : List Bool :=
  OMA.S_wpc_factoring_in_p.enc n

def encList (l : List ℕ) : List Bool :=
  l.flatMap encNat ++ [false, true]

lemma encBits_nil : encBits [] = [false, false] := rfl
lemma encBits_cons (b : Bool) (bs : List Bool) : encBits (b :: bs) = true :: b :: encBits bs := rfl
lemma encList_nil : encList [] = [false, true] := rfl
lemma encList_cons (a : ℕ) (as : List ℕ) : encList (a :: as) = encNat a ++ encList as := by
  simp [encList, List.append_assoc]

abbrev encBool (b : Bool) : List Bool :=
  if b then encNat 1 else encNat 0

def ofBitsList : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBitsList bs)

lemma ofBitsList_bits (n : ℕ) : ofBitsList (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBitsList]
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp [ofBitsList]
    · have hbits : Nat.bits (Nat.bit b m) = b :: Nat.bits m :=
        Nat.bits_append_bit m b (fun hm => by subst hm; cases b <;> simp_all)
      rw [hbits, ofBitsList, ih]

lemma ofBitsList_lt (bs : List Bool) : ofBitsList bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsList]
  | cons b bs ih =>
    simp only [ofBitsList, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

lemma ofBitsList_append_singleton (bs : List Bool) (b : Bool) :
    ofBitsList (bs ++ [b]) = ofBitsList bs + if b then 2 ^ bs.length else 0 := by
  induction bs with
  | nil => cases b <;> simp [ofBitsList, Nat.bit]
  | cons a t ih =>
    simp only [List.cons_append, ofBitsList, ih, List.length_cons, pow_succ]
    cases a <;> cases b <;> simp [Nat.bit] <;> omega

lemma bits_ofBitsList_append_true (bs : List Bool) :
    Nat.bits (ofBitsList (bs ++ [true])) = bs ++ [true] := by
  induction bs with
  | nil => decide
  | cons a t ih =>
    have hpos : ofBitsList (t ++ [true]) ≠ 0 := by
      rw [ofBitsList_append_singleton]
      have : 0 < 2 ^ t.length := pow_pos (by decide) _
      simp only [↓reduceIte]; omega
    simp only [List.cons_append, ofBitsList]
    rw [Nat.bits_append_bit _ a (fun h => absurd h hpos), ih]

lemma bits_length_eq_size (n : ℕ) : (Nat.bits n).length = n.size := by
  apply le_antisymm
  · induction n using Nat.binaryRec with
    | zero => simp
    | bit b m ih =>
      by_cases h : b = false ∧ m = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hbits : Nat.bits (Nat.bit b m) = b :: Nat.bits m :=
          Nat.bits_append_bit m b (fun hm => by subst hm; cases b <;> simp_all)
        rw [hbits, List.length_cons]
        have hpos : 0 < Nat.bit b m := by
          cases b
          · have hm0 : m ≠ 0 := fun hm => h ⟨rfl, hm⟩
            simp [Nat.bit]; omega
          · simp [Nat.bit]
        have hsize_pos : 1 ≤ (Nat.bit b m).size := by
          by_contra h0
          have hsz0 : (Nat.bit b m).size = 0 := by omega
          have hlt := Nat.lt_size_self (Nat.bit b m)
          rw [hsz0, pow_zero] at hlt; omega
        have hmlt : m < 2 ^ ((Nat.bit b m).size - 1) := by
          have hlt := Nat.lt_size_self (Nat.bit b m)
          have h2 : 2 ^ (Nat.bit b m).size = 2 * 2 ^ ((Nat.bit b m).size - 1) := by
            rw [← pow_succ', show (Nat.bit b m).size - 1 + 1 = (Nat.bit b m).size by omega]
          rw [h2] at hlt
          generalize 2 ^ ((Nat.bit b m).size - 1) = K at hlt ⊢
          cases b <;> (simp only [Nat.bit_false, Nat.bit_true] at hlt; omega)
        have hms : m.size ≤ (Nat.bit b m).size - 1 := Nat.size_le.mpr hmlt
        omega
  · exact Nat.size_le.mpr (by have h := ofBitsList_lt (Nat.bits n); rwa [ofBitsList_bits] at h)

lemma encNat_eq_encBits (n : ℕ) : encNat n = encBits (Nat.bits n) := rfl

lemma encNat_inj {a b : ℕ} (h : encNat a = encNat b) : a = b := by
  have hbits : ∀ xs ys : List Bool, encBits xs = encBits ys → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys hxy
      cases ys with
      | nil => rfl
      | cons y yt => simp [encBits_nil, encBits_cons] at hxy
    | cons x xt ih =>
      intro ys hxy
      cases ys with
      | nil => simp [encBits_nil, encBits_cons] at hxy
      | cons y yt =>
        simp [encBits_cons] at hxy
        exact congrArg₂ List.cons hxy.1 (ih yt hxy.2)
  have hb := hbits (Nat.bits a) (Nat.bits b) h
  rw [← ofBitsList_bits a, ← ofBitsList_bits b, hb]

lemma encNat_eq_iff (a b : ℕ) : (encNat a = encNat b) ↔ a = b :=
  ⟨encNat_inj, fun h => h ▸ rfl⟩

lemma encBits_length (bs : List Bool) : (encBits bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [encBits, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

lemma encNat_length (n : ℕ) : (encNat n).length = 2 * n.size + 2 := by
  rw [encNat_eq_encBits, encBits_length, bits_length_eq_size]

lemma encNat_length_ge (n : ℕ) : 2 ≤ (encNat n).length := by
  rw [encNat_length]; omega

lemma encNat_length_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_length, encNat_length]
  have hs : a.size ≤ b.size := Nat.size_le_size h
  omega

lemma encList_length_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) :
    (encList l).length ≤ l.length * (2 * B.size + 2) + 2 := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    have ha : a ≤ B := h a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≤ B := fun x hx => h x (List.mem_cons_of_mem a hx)
    have h1 := ih ht
    have h2 : (encNat a).length ≤ 2 * B.size + 2 := by
      rw [← encNat_length B]; exact encNat_length_mono ha
    simp only [encList, List.flatMap_cons, List.append_assoc, List.length_append,
      List.length_cons] at h1 ⊢
    have hmul : (t.length + 1) * (2 * B.size + 2) = t.length * (2 * B.size + 2) + (2 * B.size + 2) :=
      Nat.succ_mul _ _
    omega

lemma encList_length_ge (l : List ℕ) : 2 * l.length + 2 ≤ (encList l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    have h2 := encNat_length_ge a
    simp only [encList, List.flatMap_cons, List.append_assoc, List.length_append,
      List.length_cons] at ih ⊢
    omega

lemma takeUntilPair_encBits (bs rest : List Bool) :
    takeUntilPair false false (encBits bs ++ rest) = encBits bs := by
  induction bs with
  | nil => simp [encBits_nil, takeUntilPair]
  | cons b bs ih =>
    rw [encBits_cons, List.cons_append, List.cons_append, takeUntilPair]
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, ih]

lemma takeUntilPair_encBits_self (bs : List Bool) :
    takeUntilPair false false (encBits bs) = encBits bs := by
  simpa using takeUntilPair_encBits bs []

lemma dropUntilPair_encBits (bs rest : List Bool) :
    dropUntilPair false false (encBits bs ++ rest) = rest := by
  induction bs with
  | nil => simp [encBits_nil, dropUntilPair]
  | cons b bs ih =>
    rw [encBits_cons, List.cons_append, List.cons_append, dropUntilPair]
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, ih]

lemma takeUntilPair_encNat (n : ℕ) (rest : List Bool) :
    takeUntilPair false false (encNat n ++ rest) = encNat n :=
  takeUntilPair_encBits (Nat.bits n) rest

lemma takeUntilPair_encNat_self (n : ℕ) :
    takeUntilPair false false (encNat n) = encNat n :=
  takeUntilPair_encBits_self (Nat.bits n)

lemma dropUntilPair_encNat (n : ℕ) (rest : List Bool) :
    dropUntilPair false false (encNat n ++ rest) = rest :=
  dropUntilPair_encBits (Nat.bits n) rest

lemma takeUntilPair_ft_encBits (bs rest : List Bool) :
    takeUntilPair false true (encBits bs ++ rest) = encBits bs ++ takeUntilPair false true rest := by
  induction bs with
  | nil => simp [encBits_nil, takeUntilPair]
  | cons b bs ih =>
    rw [encBits_cons, List.cons_append, List.cons_append, takeUntilPair]
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, ih, List.cons_append]

lemma dropUntilPair_ft_encBits (bs rest : List Bool) :
    dropUntilPair false true (encBits bs ++ rest) = dropUntilPair false true rest := by
  induction bs with
  | nil => simp [encBits_nil, dropUntilPair]
  | cons b bs ih =>
    rw [encBits_cons, List.cons_append, List.cons_append, dropUntilPair]
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, ih]

lemma takeUntilPair_encList (l : List ℕ) (rest : List Bool) :
    takeUntilPair false true (encList l ++ rest) = encList l := by
  induction l with
  | nil => simp [encList_nil, takeUntilPair]
  | cons a t ih =>
    rw [encList_cons, List.append_assoc, encNat_eq_encBits, takeUntilPair_ft_encBits, ih,
      ← encNat_eq_encBits]

lemma takeUntilPair_encList_self (l : List ℕ) :
    takeUntilPair false true (encList l) = encList l := by
  simpa using takeUntilPair_encList l []

lemma dropUntilPair_encList (l : List ℕ) (rest : List Bool) :
    dropUntilPair false true (encList l ++ rest) = rest := by
  induction l with
  | nil => simp [encList_nil, dropUntilPair]
  | cons a t ih =>
    rw [encList_cons, List.append_assoc, encNat_eq_encBits, dropUntilPair_ft_encBits, ih]

abbrev fstB : List Bool → List Bool := takeUntilPair false false
abbrev rstB : List Bool → List Bool := dropUntilPair false false
abbrev fstL : List Bool → List Bool := takeUntilPair false true
abbrev rstL : List Bool → List Bool := dropUntilPair false true
abbrev hd2 : List Bool → List Bool := fun s => s.take 2
abbrev tl2 : List Bool → List Bool := fun s => s.drop 2

lemma hd2_encBits_nil : hd2 (encBits []) = [false, false] := rfl
lemma hd2_encBits_cons (b : Bool) (bs : List Bool) : hd2 (encBits (b :: bs)) = [true, b] := rfl
lemma tl2_encBits_cons (b : Bool) (bs : List Bool) : tl2 (encBits (b :: bs)) = encBits bs := rfl
lemma cons_encBits (b : Bool) (bs : List Bool) : [true, b] ++ encBits bs = encBits (b :: bs) := rfl
lemma cons2_encBits (b : Bool) (bs : List Bool) : true :: b :: encBits bs = encBits (b :: bs) := rfl

def dropN : ℕ → List Bool → List Bool
  | 0, s => s
  | i + 1, s => dropN i (rstB s)

def fieldN (i : ℕ) (s : List Bool) : List Bool :=
  fstB (dropN i s)

lemma inP_dropN (L : PolyLib) (i : ℕ) : L.InP (dropN i) := by
  induction i with
  | zero => exact L.of_eq L.inP_id (fun _ => rfl)
  | succ i ih => exact L.of_eq (L.inP_comp (L.inP_dropUntilPair false false) ih) (fun _ => rfl)

lemma inP_fieldN (L : PolyLib) (i : ℕ) : L.InP (fieldN i) :=
  L.of_eq (L.inP_comp (inP_dropN L i) (L.inP_takeUntilPair false false)) (fun _ => rfl)

lemma iterP_spec {α : Type*} (encSt : α → List Bool)
    (K M : Polynomial ℕ) (step : List Bool → List Bool) (next : α → α)
    (hstep : ∀ x, step (encSt x) = encSt (next x))
    (x₀ : α) (k : ℕ)
    (hk : k ≤ K.eval (encSt x₀).length)
    (hfix : ∀ j, k ≤ j → next^[j] x₀ = next^[k] x₀)
    (hlen : ∀ i ≤ K.eval (encSt x₀).length,
      (encSt (next^[i] x₀)).length ≤ M.eval (encSt x₀).length) :
    iterCapped step (K.eval (encSt x₀).length) (M.eval (encSt x₀).length) (encSt x₀) =
      encSt (next^[k] x₀) := by
  have hiter : ∀ i, step^[i] (encSt x₀) = encSt (next^[i] x₀) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  rw [iterCapped_eq_iterate (fun i hi => by rw [hiter]; exact hlen i hi), hiter, hfix _ hk]

/-- Helper for 3-bit truth tables on the leading bits of 3 `encBits` fields. -/
def ite3Bool (f₁ f₂ f₃ : List Bool → List Bool)
    (tbl : Bool → Bool → Bool → List Bool) (s : List Bool) : List Bool :=
  if hd2 (f₁ s) = [true, true] then
    if hd2 (f₂ s) = [true, true] then
      if hd2 (f₃ s) = [true, true] then tbl true true true else tbl true true false
    else
      if hd2 (f₃ s) = [true, true] then tbl true false true else tbl true false false
  else
    if hd2 (f₂ s) = [true, true] then
      if hd2 (f₃ s) = [true, true] then tbl false true true else tbl false true false
    else
      if hd2 (f₃ s) = [true, true] then tbl false false true else tbl false false false

lemma inP_ite3Bool (L : PolyLib) {f₁ f₂ f₃ : List Bool → List Bool}
    (h₁ : L.InP f₁) (h₂ : L.InP f₂) (h₃ : L.InP f₃)
    (tbl : Bool → Bool → Bool → List Bool) :
    L.InP (ite3Bool f₁ f₂ f₃ tbl) := by
  have hc1 := L.inP_comp h₁ L.inP_head2
  have hc2 := L.inP_comp h₂ L.inP_head2
  have hc3 := L.inP_comp h₃ L.inP_head2
  exact L.inP_ite_eq [true, true] hc1
    (L.inP_ite_eq [true, true] hc2
      (L.inP_ite_eq [true, true] hc3 (L.inP_const _) (L.inP_const _))
      (L.inP_ite_eq [true, true] hc3 (L.inP_const _) (L.inP_const _)))
    (L.inP_ite_eq [true, true] hc2
      (L.inP_ite_eq [true, true] hc3 (L.inP_const _) (L.inP_const _))
      (L.inP_ite_eq [true, true] hc3 (L.inP_const _) (L.inP_const _)))

lemma hd2_encBits_eq_tt (bs : List Bool) :
    (hd2 (encBits bs) = [true, true]) ↔ bs.headD false = true := by
  rcases bs with _ | ⟨b, t⟩
  · simp [hd2_encBits_nil, hd2_encBits_cons]
  · cases b <;> simp [hd2_encBits_nil, hd2_encBits_cons]

lemma ite3Bool_encBits {f₁ f₂ f₃ : List Bool → List Bool} {s : List Bool}
    {bs₁ bs₂ bs₃ : List Bool}
    (h₁ : f₁ s = encBits bs₁) (h₂ : f₂ s = encBits bs₂) (h₃ : f₃ s = encBits bs₃)
    (tbl : Bool → Bool → Bool → List Bool) :
    ite3Bool f₁ f₂ f₃ tbl s = tbl (bs₁.headD false) (bs₂.headD false) (bs₃.headD false) := by
  unfold ite3Bool
  rw [h₁, h₂, h₃]
  simp only [hd2_encBits_eq_tt]
  cases bs₁.headD false <;> cases bs₂.headD false <;> cases bs₃.headD false <;> simp

-- Section 2: Bit-list ops (`revBits`, `stripFalse`, `canonBits`) and Binary arithmetic

def revBitsStep (s : List Bool) : List Bool :=
  if hd2 (fieldN 1 s) = [false, false] then s
  else (hd2 (fieldN 1 s) ++ fieldN 0 s) ++ tl2 (fieldN 1 s)

lemma inP_revBitsStep (L : PolyLib) : L.InP revBitsStep := by
  have hres :=
    L.inP_ite_eq [false, false]
      (L.inP_comp (inP_fieldN L 1) L.inP_head2)
      L.inP_id
      (L.inP_append
        (L.inP_append (L.inP_comp (inP_fieldN L 1) L.inP_head2) (inP_fieldN L 0))
        (L.inP_comp (inP_fieldN L 1) L.inP_drop2))
  exact L.of_eq hres (fun _ => rfl)

def revBitsFn (s : List Bool) : List Bool :=
  fieldN 0 (iterCapped revBitsStep (Polynomial.X.eval (encBits [] ++ s).length)
    ((Polynomial.X + Polynomial.C 4).eval (encBits [] ++ s).length) (encBits [] ++ s))

lemma inP_revBitsFn (L : PolyLib) : L.InP revBitsFn := by
  have hres :=
    L.inP_comp
      (L.inP_comp (L.inP_append (L.inP_const (encBits [])) L.inP_id)
        (L.inP_iterPoly Polynomial.X (Polynomial.X + Polynomial.C 4) (inP_revBitsStep L)))
      (inP_fieldN L 0)
  exact L.of_eq hres (fun _ => rfl)

def revBitsNext : List Bool × List Bool → List Bool × List Bool
  | (acc, []) => (acc, [])
  | (acc, b :: rem) => (b :: acc, rem)

lemma revBitsNext_iter (acc rem : List Bool) :
    ∀ j, rem.length ≤ j → revBitsNext^[j] (acc, rem) = (rem.reverse ++ acc, []) := by
  induction rem generalizing acc with
  | nil =>
    intro j _
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply]; change revBitsNext^[j] (acc, []) = _; exact ih (by simp)
  | cons b t ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [revBitsNext]
      have h1 := ih (b :: acc) j (by simp at hj; omega)
      simpa [List.reverse_cons, List.append_assoc] using h1

lemma revBitsNext_len (acc rem : List Bool) (i : ℕ) :
    (revBitsNext^[i] (acc, rem)).1.length + (revBitsNext^[i] (acc, rem)).2.length =
      acc.length + rem.length := by
  induction i generalizing acc rem with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil => exact ih acc []
    | cons b t =>
      simp only [revBitsNext]
      rw [ih (b :: acc) t]
      simp; omega

lemma revBitsFn_spec (bs : List Bool) : revBitsFn (encBits bs) = encBits bs.reverse := by
  unfold revBitsFn
  let encSt : List Bool × List Bool → List Bool := fun p => encBits p.1 ++ encBits p.2
  have hstep : ∀ p, revBitsStep (encSt p) = encSt (revBitsNext p) := by
    rintro ⟨acc, rem⟩
    cases rem with
    | nil =>
      simp [revBitsStep, revBitsNext, encSt, fieldN, dropN, takeUntilPair_encBits, takeUntilPair_encBits_self,
        dropUntilPair_encBits, hd2_encBits_nil, hd2_encBits_cons]
    | cons b t =>
      simp [revBitsStep, revBitsNext, encSt, fieldN, dropN, takeUntilPair_encBits, takeUntilPair_encBits_self,
        dropUntilPair_encBits, hd2_encBits_cons, tl2_encBits_cons, cons2_encBits]
  have hrun := iterP_spec encSt Polynomial.X (Polynomial.X + Polynomial.C 4)
    revBitsStep revBitsNext hstep ([], bs) bs.length
    (by simp [encSt, encBits_length]; omega)
    (fun j hj => by rw [revBitsNext_iter [] bs j hj, revBitsNext_iter [] bs bs.length le_rfl])
    (fun i _ => by
      have hlen := revBitsNext_len [] bs i
      simp only [encSt, List.length_append, encBits_length, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, List.length_nil, zero_add] at hlen ⊢
      omega)
  change fieldN 0 (iterCapped revBitsStep _ _ (encSt ([], bs))) = encBits bs.reverse
  rw [hrun, revBitsNext_iter [] bs bs.length le_rfl]
  simp [encSt, fieldN, dropN, takeUntilPair_encBits, takeUntilPair_encBits_self]

def dropLeadingFalse : List Bool → List Bool
  | false :: rest => dropLeadingFalse rest
  | bs => bs

def stripFalseStep (s : List Bool) : List Bool :=
  if hd2 s = [true, false] then tl2 s else s

lemma inP_stripFalseStep (L : PolyLib) : L.InP stripFalseStep := by
  have hres :=
    L.inP_ite_eq [true, false] L.inP_head2 L.inP_drop2 L.inP_id
  exact L.of_eq hres (fun _ => rfl)

def stripFalseFn (s : List Bool) : List Bool :=
  iterCapped stripFalseStep (Polynomial.X.eval s.length)
    ((Polynomial.X + Polynomial.C 2).eval s.length) s

lemma inP_stripFalseFn (L : PolyLib) : L.InP stripFalseFn := by
  have hres :=
    L.inP_iterPoly Polynomial.X (Polynomial.X + Polynomial.C 2) (inP_stripFalseStep L)
  exact L.of_eq hres (fun _ => rfl)

def stripFalseNext : List Bool → List Bool
  | false :: rest => rest
  | bs => bs

lemma stripFalseNext_iter (bs : List Bool) :
    ∀ j, bs.length ≤ j → stripFalseNext^[j] bs = dropLeadingFalse bs := by
  induction bs with
  | nil =>
    intro j _
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply]; change stripFalseNext^[j] [] = _; exact ih (by simp)
  | cons b t ih =>
    cases b with
    | true =>
      intro j _
      have hfix : ∀ m, stripFalseNext^[m] (true :: t) = true :: t := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hfix]; rfl
    | false =>
      intro j hj
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [Function.iterate_succ_apply, stripFalseNext, dropLeadingFalse]
        exact ih j (by simp at hj; omega)

lemma stripFalseNext_len_le (bs : List Bool) (i : ℕ) :
    (stripFalseNext^[i] bs).length ≤ bs.length := by
  induction i generalizing bs with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    rcases bs with _ | ⟨b, t⟩
    · exact ih []
    · cases b with
      | true => exact ih (true :: t)
      | false =>
        have := ih t
        simp only [stripFalseNext, List.length_cons] at this ⊢; omega

lemma stripFalseFn_spec (bs : List Bool) :
    stripFalseFn (encBits bs) = encBits (dropLeadingFalse bs) := by
  unfold stripFalseFn
  have hstep : ∀ x, stripFalseStep (encBits x) = encBits (stripFalseNext x) := by
    intro x
    rcases x with _ | ⟨b, t⟩
    · simp [stripFalseStep, stripFalseNext, hd2_encBits_nil, hd2_encBits_cons]
    · cases b <;> simp [stripFalseStep, stripFalseNext, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons, cons_encBits]
  have hrun := iterP_spec encBits Polynomial.X (Polynomial.X + Polynomial.C 2)
    stripFalseStep stripFalseNext hstep bs bs.length
    (by simp [encBits_length]; omega)
    (fun j hj => by rw [stripFalseNext_iter bs j hj, stripFalseNext_iter bs bs.length le_rfl])
    (fun i _ => by
      have hlen := stripFalseNext_len_le bs i
      simp only [encBits_length, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega)
  rw [hrun, stripFalseNext_iter bs bs.length le_rfl]

lemma dropLeadingFalse_reverse_eq_bits (bs : List Bool) :
    (dropLeadingFalse bs.reverse).reverse = Nat.bits (ofBitsList bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp [dropLeadingFalse, ofBitsList]
  | append_singleton bs b ih =>
    cases b with
    | false =>
      rw [ofBitsList_append_singleton, if_neg (by decide), add_zero]
      simpa [List.reverse_append, dropLeadingFalse] using ih
    | true =>
      rw [bits_ofBitsList_append_true]
      simp [List.reverse_append, dropLeadingFalse]

def canonBitsFn (s : List Bool) : List Bool :=
  revBitsFn (stripFalseFn (revBitsFn s))

lemma inP_canonBitsFn (L : PolyLib) : L.InP canonBitsFn := by
  have hres :=
    L.inP_comp (L.inP_comp (inP_revBitsFn L) (inP_stripFalseFn L)) (inP_revBitsFn L)
  exact L.of_eq hres (fun _ => rfl)

lemma canonBitsFn_spec (bs : List Bool) : canonBitsFn (encBits bs) = encNat (ofBitsList bs) := by
  unfold canonBitsFn
  rw [revBitsFn_spec, stripFalseFn_spec, revBitsFn_spec, dropLeadingFalse_reverse_eq_bits,
    encNat_eq_encBits]

-- Section 2b: Binary Addition `binAddFn`

abbrev encFlag (b : Bool) : List Bool :=
  encBits (if b then [true] else [])

def binAddStep (s : List Bool) : List Bool :=
  if hd2 (fieldN 2 s) = [false, false] then
    if hd2 (fieldN 3 s) = [false, false] then
      if hd2 (fieldN 0 s) = [false, false] then s
      else encFlag false ++ ([true, true] ++ fieldN 1 s) ++ fieldN 2 s ++ fieldN 3 s
    else
      let nc := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
        (fun c a b => encFlag ((a && b) || (c && (a || b)))) s
      let sb := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
        (fun c a b => [true, xor (xor a b) c]) s
      nc ++ (sb ++ fieldN 1 s) ++ fieldN 2 s ++ tl2 (fieldN 3 s)
  else
    let nc := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
      (fun c a b => encFlag ((a && b) || (c && (a || b)))) s
    let sb := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
      (fun c a b => [true, xor (xor a b) c]) s
    let rb := if hd2 (fieldN 3 s) = [false, false] then fieldN 3 s else tl2 (fieldN 3 s)
    nc ++ (sb ++ fieldN 1 s) ++ tl2 (fieldN 2 s) ++ rb

lemma inP_binAddStep (L : PolyLib) : L.InP binAddStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hnc := inP_ite3Bool L hf0 hf2 hf3 (fun c a b => encFlag ((a && b) || (c && (a || b))))
  have hsb := inP_ite3Bool L hf0 hf2 hf3 (fun c a b => [true, xor (xor a b) c])
  have hrb := L.inP_ite_eq [false, false] (L.inP_comp hf3 L.inP_head2) hf3
    (L.inP_comp hf3 L.inP_drop2)
  have hbranchB := L.inP_append (L.inP_append (L.inP_append hnc (L.inP_append hsb hf1)) hf2)
    (L.inP_comp hf3 L.inP_drop2)
  have hbranchA := L.inP_append
    (L.inP_append (L.inP_append hnc (L.inP_append hsb hf1)) (L.inP_comp hf2 L.inP_drop2)) hrb
  have hcarry := L.inP_append
    (L.inP_append (L.inP_append (L.inP_const (encFlag false))
      (L.inP_append (L.inP_const [true, true]) hf1)) hf2) hf3
  have hres := L.inP_ite_eq [false, false] (L.inP_comp hf2 L.inP_head2)
    (L.inP_ite_eq [false, false] (L.inP_comp hf3 L.inP_head2)
      (L.inP_ite_eq [false, false] (L.inP_comp hf0 L.inP_head2) L.inP_id hcarry)
      hbranchB)
    hbranchA

  exact L.of_eq hres (fun _ => rfl)
def binAddPrep (s : List Bool) : List Bool :=
  encFlag false ++ encBits [] ++ s

def binAddFn (s : List Bool) : List Bool :=
  let p := binAddPrep s
  canonBitsFn (revBitsFn (fieldN 1
    (iterCapped binAddStep (Polynomial.X.eval p.length)
      ((Polynomial.C 2 * Polynomial.X + Polynomial.C 12).eval p.length) p)))

lemma inP_binAddFn (L : PolyLib) : L.InP binAddFn := by
  have hres :=
    L.inP_comp
      (L.inP_comp
        (L.inP_comp
          (L.inP_append (L.inP_const (encFlag false ++ encBits [])) L.inP_id)
          (L.inP_iterPoly Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
            (inP_binAddStep L)))
        (inP_fieldN L 1))
      (L.inP_comp (inP_revBitsFn L) (inP_canonBitsFn L))
  exact L.of_eq hres (fun _ => rfl)

structure AddSt where
  carry : Bool
  acc : List Bool
  as : List Bool
  bs : List Bool

def encAddSt (st : AddSt) : List Bool :=
  encFlag st.carry ++ encBits st.acc ++ encBits st.as ++ encBits st.bs

def addNext (st : AddSt) : AddSt :=
  match st.as, st.bs, st.carry with
  | [], [], false => st
  | [], [], true => ⟨false, true :: st.acc, [], []⟩
  | a :: at_, b :: bt, c =>
    ⟨(a && b) || (c && (a || b)), xor (xor a b) c :: st.acc, at_, bt⟩
  | a :: at_, [], c =>
    ⟨c && a, xor a c :: st.acc, at_, []⟩
  | [], b :: bt, c =>
    ⟨c && b, xor b c :: st.acc, [], bt⟩

lemma addNext_step_enc (st : AddSt) : binAddStep (encAddSt st) = encAddSt (addNext st) := by
  rcases st with ⟨c, acc, as, bs⟩
  have hf0 : fieldN 0 (encAddSt ⟨c, acc, as, bs⟩) = encFlag c := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc, takeUntilPair_encBits, takeUntilPair_encBits_self]
  have hf1 : fieldN 1 (encAddSt ⟨c, acc, as, bs⟩) = encBits acc := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  have hf2 : fieldN 2 (encAddSt ⟨c, acc, as, bs⟩) = encBits as := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  have hf3 : fieldN 3 (encAddSt ⟨c, acc, as, bs⟩) = encBits bs := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  have hnc := ite3Bool_encBits hf0 hf2 hf3
    (fun c' a' b' => encFlag ((a' && b') || (c' && (a' || b'))))
  have hsb := ite3Bool_encBits hf0 hf2 hf3
    (fun c' a' b' => [true, xor (xor a' b') c'])
  unfold binAddStep
  dsimp only
  rw [hnc, hsb, hf0, hf1, hf2, hf3]
  cases as with
  | nil =>
    cases bs with
    | nil =>
      cases c <;> simp [addNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons,
        encBits_cons, encBits_nil, List.append_assoc]
    | cons b bt =>
      cases c <;> cases b <;>
        simp [addNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons,
          encBits_cons, encBits_nil, List.append_assoc]
  | cons a at_ =>
    cases bs with
    | nil =>
      cases c <;> cases a <;>
        simp [addNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons,
          encBits_cons, encBits_nil, List.append_assoc]
    | cons b bt =>
      cases c <;> cases a <;> cases b <;>
        simp [addNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons,
          encBits_cons, encBits_nil, List.append_assoc]

lemma ofBitsList_append (l₁ l₂ : List Bool) :
    ofBitsList (l₁ ++ l₂) = ofBitsList l₁ + 2 ^ l₁.length * ofBitsList l₂ := by
  induction l₁ with
  | nil => simp [ofBitsList]
  | cons b t ih =>
    simp only [List.cons_append, ofBitsList, ih, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> ring

def addVal (st : AddSt) : ℕ :=
  ofBitsList st.acc.reverse +
    2 ^ st.acc.length * (ofBitsList st.as + ofBitsList st.bs + if st.carry then 1 else 0)

lemma addVal_next (st : AddSt) : addVal (addNext st) = addVal st := by
  rcases st with ⟨c, acc, as, bs⟩
  unfold addVal
  cases as with
  | nil =>
    cases bs with
    | nil =>
      cases c
      · rfl
      · simp only [addNext, List.reverse_cons, ofBitsList_append, List.length_reverse,
          ofBitsList, Nat.bit, cond_true, mul_zero, List.length_cons, zero_add, add_zero,
          Bool.false_eq_true, ↓reduceIte, mul_one]
    | cons b bt =>
      cases c <;> cases b <;>
        simp only [addNext, List.reverse_cons, ofBitsList_append, List.length_reverse,
          ofBitsList, Nat.bit, cond_false, cond_true, List.length_cons, pow_succ,
          Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and,
          Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] <;> ring
  | cons a at_ =>
    cases bs with
    | nil =>
      cases c <;> cases a <;>
        simp only [addNext, List.reverse_cons, ofBitsList_append, List.length_reverse,
          ofBitsList, Nat.bit, cond_false, cond_true, List.length_cons, pow_succ,
          Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and,
          Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] <;> ring
    | cons b bt =>
      cases c <;> cases a <;> cases b <;>
        simp only [addNext, List.reverse_cons, ofBitsList_append, List.length_reverse,
          ofBitsList, Nat.bit, cond_false, cond_true, List.length_cons, pow_succ,
          Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.or_false,
          Bool.or_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] <;> ring

lemma addNext_done (st : AddSt) :
    ∀ j, max st.as.length st.bs.length + 1 ≤ j →
      (addNext^[j] st).as = [] ∧ (addNext^[j] st).bs = [] ∧ (addNext^[j] st).carry = false := by
  intro j
  induction j generalizing st with
  | zero => intro h; omega
  | succ j ih =>
    intro h
    rw [Function.iterate_succ_apply]
    rcases st with ⟨c, acc, as, bs⟩
    cases as with
    | nil =>
      cases bs with
      | nil =>
        cases c with
        | false =>
          have hfix : ∀ m, addNext^[m] ⟨false, acc, [], []⟩ = ⟨false, acc, [], []⟩ := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply]; dsimp only [addNext]; exact ihm
          rw [addNext, hfix]; exact ⟨rfl, rfl, rfl⟩
        | true =>
          have hfix : ∀ m, addNext^[m] ⟨false, true :: acc, [], []⟩ = ⟨false, true :: acc, [], []⟩ := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply]; dsimp only [addNext]; exact ihm
          rw [addNext, hfix]; exact ⟨rfl, rfl, rfl⟩
      | cons b bt =>
        exact ih _ (by simp [addNext] at h ⊢; omega)
    | cons a at_ =>
      cases bs with
      | nil => exact ih _ (by simp [addNext] at h ⊢; omega)
      | cons b bt => exact ih _ (by simp [addNext] at h ⊢; omega)

lemma addNext_fix (st : AddSt) (h1 : st.as = []) (h2 : st.bs = []) (h3 : st.carry = false) :
    ∀ m, addNext^[m] st = st := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : addNext st = st := by
      rcases st with ⟨c, acc, as, bs⟩
      subst h1; subst h2; subst h3; rfl
    rw [hst, ih]

lemma addNext_len_le (st : AddSt) (i : ℕ) :
    (addNext^[i] st).acc.length + (addNext^[i] st).as.length + (addNext^[i] st).bs.length +
      (if (addNext^[i] st).carry then 1 else 0) ≤
      st.acc.length + st.as.length + st.bs.length + (if st.carry then 1 else 0) := by
  induction i generalizing st with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (addNext st)
    rcases st with ⟨c, acc, as, bs⟩
    cases as with
    | nil =>
      cases bs with
      | nil =>
        cases c <;> simp [addNext] at h1 ⊢ <;> omega
      | cons b bt =>
        cases c <;> cases b <;> simp [addNext] at h1 ⊢ <;> omega
    | cons a at_ =>
      cases bs with
      | nil =>
        cases c <;> cases a <;> simp [addNext] at h1 ⊢ <;> omega
      | cons b bt =>
        cases c <;> cases a <;> cases b <;> simp [addNext] at h1 ⊢ <;> omega

lemma binAddFn_spec (a b : ℕ) : binAddFn (encNat a ++ encNat b) = encNat (a + b) := by
  unfold binAddFn binAddPrep
  let st0 : AddSt := ⟨false, [], Nat.bits a, Nat.bits b⟩
  have hprep : encFlag false ++ encBits [] ++ (encNat a ++ encNat b) = encAddSt st0 := by
    simp [encAddSt, st0, encNat_eq_encBits, List.append_assoc]
  dsimp only
  rw [hprep]
  let k := max (Nat.bits a).length (Nat.bits b).length + 1
  have hk : k ≤ Polynomial.X.eval (encAddSt st0).length := by
    simp only [k, Polynomial.eval_X, encAddSt, st0, encFlag, List.length_append, encBits_length]
    omega
  have hdone := addNext_done st0 k le_rfl
  have hfix : ∀ j, k ≤ j → addNext^[j] st0 = addNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact addNext_fix _ hdone.1 hdone.2.1 hdone.2.2 (j - k)
  have hlen0 : (encAddSt st0).length = 8 + 2 * (Nat.bits a).length + 2 * (Nat.bits b).length := by
    simp [encAddSt, st0, encFlag, encBits_length]; ring
  have hlen : ∀ i ≤ Polynomial.X.eval (encAddSt st0).length,
      (encAddSt (addNext^[i] st0)).length ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 12).eval (encAddSt st0).length := by
    intro i _
    have hl := addNext_len_le st0 i
    have hst0_sum : st0.acc.length + st0.as.length + st0.bs.length + (if st0.carry then 1 else 0) =
        (Nat.bits a).length + (Nat.bits b).length := by simp [st0]
    rw [hst0_sum] at hl
    rw [hlen0]
    simp only [encAddSt, encFlag, List.length_append, encBits_length, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    cases (addNext^[i] st0).carry <;> simp at hl ⊢ <;> omega
  have hrun := iterP_spec encAddSt Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
    binAddStep addNext addNext_step_enc st0 k hk hfix hlen
  rw [hrun]
  have hf1 : fieldN 1 (encAddSt (addNext^[k] st0)) = encBits (addNext^[k] st0).acc := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  rw [hf1, revBitsFn_spec, canonBitsFn_spec]
  have hval : ∀ i, addVal (addNext^[i] st0) = addVal st0 := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', addVal_next, ih]
  have hv := hval k
  simp only [addVal, hdone.1, hdone.2.1, hdone.2.2, ofBitsList, Bool.false_eq_true,
    ↓reduceIte, add_zero, zero_add, mul_zero, st0, List.reverse_nil, List.length_nil, pow_zero,
    one_mul, ofBitsList_bits] at hv
  rw [hv]

-- Section 2c: Binary Subtraction & Comparison `binSubCmpFn`

def binSubStep (s : List Bool) : List Bool :=
  if hd2 (fieldN 2 s) = [false, false] then
    if hd2 (fieldN 3 s) = [false, false] then s
    else
      let nb := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
        (fun bw a b => encFlag ((!a && (b || bw)) || (b && bw))) s
      let db := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
        (fun bw a b => [true, xor (xor a b) bw]) s
      nb ++ (db ++ fieldN 1 s) ++ fieldN 2 s ++ tl2 (fieldN 3 s)
  else
    let nb := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
      (fun bw a b => encFlag ((!a && (b || bw)) || (b && bw))) s
    let db := ite3Bool (fieldN 0) (fieldN 2) (fieldN 3)
      (fun bw a b => [true, xor (xor a b) bw]) s
    let rb := if hd2 (fieldN 3 s) = [false, false] then fieldN 3 s else tl2 (fieldN 3 s)
    nb ++ (db ++ fieldN 1 s) ++ tl2 (fieldN 2 s) ++ rb

lemma inP_binSubStep (L : PolyLib) : L.InP binSubStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hnb := inP_ite3Bool L hf0 hf2 hf3
    (fun bw a b => encFlag ((!a && (b || bw)) || (b && bw)))
  have hdb := inP_ite3Bool L hf0 hf2 hf3
    (fun bw a b => [true, xor (xor a b) bw])
  have hrb := L.inP_ite_eq [false, false] (L.inP_comp hf3 L.inP_head2) hf3
    (L.inP_comp hf3 L.inP_drop2)
  have hbranchB := L.inP_append (L.inP_append (L.inP_append hnb (L.inP_append hdb hf1)) hf2)
    (L.inP_comp hf3 L.inP_drop2)
  have hbranchA := L.inP_append
    (L.inP_append (L.inP_append hnb (L.inP_append hdb hf1)) (L.inP_comp hf2 L.inP_drop2)) hrb
  have hres := L.inP_ite_eq [false, false] (L.inP_comp hf2 L.inP_head2)
    (L.inP_ite_eq [false, false] (L.inP_comp hf3 L.inP_head2) L.inP_id hbranchB)
    hbranchA

  exact L.of_eq hres (fun _ => rfl)
def binSubCmpFn (s : List Bool) : List Bool :=
  let p := encFlag false ++ encBits [] ++ s
  let res := iterCapped binSubStep (Polynomial.X.eval p.length)
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 12).eval p.length) p
  if hd2 (fieldN 0 res) = [false, false] then
    encNat 1 ++ canonBitsFn (revBitsFn (fieldN 1 res))
  else
    encNat 0 ++ encNat 0

lemma inP_binSubCmpFn (L : PolyLib) : L.InP binSubCmpFn := by
  have h1 := L.inP_comp (L.inP_append (L.inP_const (encFlag false ++ encBits [])) L.inP_id)
    (L.inP_iterPoly Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
      (inP_binSubStep L))
  have h2 := L.inP_ite_eq [false, false]
    (L.inP_comp (inP_fieldN L 0) L.inP_head2)
    (L.inP_append (L.inP_const (encNat 1))
      (L.inP_comp (inP_fieldN L 1) (L.inP_comp (inP_revBitsFn L) (inP_canonBitsFn L))))
    (L.inP_const (encNat 0 ++ encNat 0))
  exact L.of_eq (L.inP_comp h1 h2) (fun _ => rfl)
def subNext (st : AddSt) : AddSt :=
  match st.as, st.bs with
  | [], [] => st
  | a :: at_, b :: bt =>
    ⟨(!a && (b || st.carry)) || (b && st.carry), xor (xor a b) st.carry :: st.acc, at_, bt⟩
  | a :: at_, [] =>
    ⟨!a && st.carry, xor a st.carry :: st.acc, at_, []⟩
  | [], b :: bt =>
    ⟨b || st.carry, xor b st.carry :: st.acc, [], bt⟩

lemma subNext_step_enc (st : AddSt) : binSubStep (encAddSt st) = encAddSt (subNext st) := by
  rcases st with ⟨c, acc, as, bs⟩
  have hf0 : fieldN 0 (encAddSt ⟨c, acc, as, bs⟩) = encFlag c := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc, takeUntilPair_encBits, takeUntilPair_encBits_self]
  have hf1 : fieldN 1 (encAddSt ⟨c, acc, as, bs⟩) = encBits acc := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  have hf2 : fieldN 2 (encAddSt ⟨c, acc, as, bs⟩) = encBits as := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  have hf3 : fieldN 3 (encAddSt ⟨c, acc, as, bs⟩) = encBits bs := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  have hnb := ite3Bool_encBits hf0 hf2 hf3
    (fun bw a' b' => encFlag ((!a' && (b' || bw)) || (b' && bw)))
  have hdb := ite3Bool_encBits hf0 hf2 hf3
    (fun bw a' b' => [true, xor (xor a' b') bw])
  unfold binSubStep
  dsimp only
  rw [hnb, hdb, hf1, hf2, hf3]
  cases as with
  | nil =>
    cases bs with
    | nil =>
      cases c <;> simp [subNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons,
        encBits_cons, encBits_nil, List.append_assoc]
    | cons b bt =>
      cases c <;> cases b <;>
        simp [subNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons,
          encBits_cons, encBits_nil, List.append_assoc]
  | cons a at_ =>
    cases bs with
    | nil =>
      cases c <;> cases a <;>
        simp [subNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons,
          encBits_cons, encBits_nil, List.append_assoc]
    | cons b bt =>
      cases c <;> cases a <;> cases b <;>
        simp [subNext, encAddSt, encFlag, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons,
          encBits_cons, encBits_nil, List.append_assoc]

lemma subNext_inv (st : AddSt) :
    let st' := subNext st
    2 ^ st.acc.length * ofBitsList st.as + 2 ^ st'.acc.length * ofBitsList st'.bs +
      2 ^ st'.acc.length * (if st'.carry then 1 else 0) + ofBitsList st.acc.reverse =
    2 ^ st'.acc.length * ofBitsList st'.as + 2 ^ st.acc.length * ofBitsList st.bs +
      2 ^ st.acc.length * (if st.carry then 1 else 0) + ofBitsList st'.acc.reverse := by
  rcases st with ⟨c, acc, as, bs⟩
  dsimp only
  cases as with
  | nil =>
    cases bs with
    | nil => cases c <;> simp [subNext] <;> ring
    | cons b bt =>
      cases c <;> cases b <;>
        simp only [subNext, List.reverse_cons, ofBitsList_append, List.length_reverse,
          ofBitsList, Nat.bit_false, Nat.bit_true, List.length_cons, pow_succ,
          Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and,
          Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] <;> ring
  | cons a at_ =>
    cases bs with
    | nil =>
      cases c <;> cases a <;>
        simp only [subNext, List.reverse_cons, ofBitsList_append, List.length_reverse,
          ofBitsList, Nat.bit_false, Nat.bit_true, List.length_cons, pow_succ,
          Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and,
          Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] <;> ring
    | cons b bt =>
      cases c <;> cases a <;> cases b <;>
        simp only [subNext, List.reverse_cons, ofBitsList_append, List.length_reverse,
          ofBitsList, Nat.bit_false, Nat.bit_true, List.length_cons, pow_succ,
          Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.or_false,
          Bool.or_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] <;> ring

lemma subNext_iter_inv (st0 : AddSt) (i : ℕ) :
    let st := subNext^[i] st0
    2 ^ st0.acc.length * ofBitsList st0.as + 2 ^ st.acc.length * ofBitsList st.bs +
      2 ^ st.acc.length * (if st.carry then 1 else 0) + ofBitsList st0.acc.reverse =
    2 ^ st.acc.length * ofBitsList st.as + 2 ^ st0.acc.length * ofBitsList st0.bs +
      2 ^ st0.acc.length * (if st0.carry then 1 else 0) + ofBitsList st.acc.reverse := by
  induction i with
  | zero => rcases st0 with ⟨c, acc, as, bs⟩; dsimp only; simp only [Function.iterate_zero, id_eq]; cases c <;> simp <;> ring
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    have hstep := subNext_inv (subNext^[i] st0)
    dsimp only at hstep
    linarith

lemma subNext_done (st : AddSt) :
    ∀ j, max st.as.length st.bs.length ≤ j →
      (subNext^[j] st).as = [] ∧ (subNext^[j] st).bs = [] := by
  intro j
  induction j generalizing st with
  | zero =>
    intro h
    have ha : st.as.length = 0 := by omega
    have hb : st.bs.length = 0 := by omega
    exact ⟨List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb⟩
  | succ j ih =>
    intro h
    rw [Function.iterate_succ_apply]
    rcases st with ⟨c, acc, as, bs⟩
    cases as with
    | nil =>
      cases bs with
      | nil => exact ih _ (by simp [subNext])
      | cons b bt => exact ih _ (by simp [subNext] at h ⊢; omega)
    | cons a at_ =>
      cases bs with
      | nil => exact ih _ (by simp [subNext] at h ⊢; omega)
      | cons b bt => exact ih _ (by simp [subNext] at h ⊢; omega)

lemma subNext_fix (st : AddSt) (h1 : st.as = []) (h2 : st.bs = []) :
    ∀ m, subNext^[m] st = st := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : subNext st = st := by
      rcases st with ⟨c, acc, as, bs⟩; subst h1; subst h2; rfl
    rw [hst, ih]

lemma subNext_len_le (st : AddSt) (i : ℕ) :
    (subNext^[i] st).acc.length + (subNext^[i] st).as.length + (subNext^[i] st).bs.length ≤
      st.acc.length + st.as.length + st.bs.length := by
  induction i generalizing st with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (subNext st)
    rcases st with ⟨c, acc, as, bs⟩
    cases as with
    | nil =>
      cases bs with
      | nil => simpa [subNext] using h1
      | cons b bt => simp [subNext] at h1 ⊢; omega
    | cons a at_ =>
      cases bs with
      | nil => simp [subNext] at h1 ⊢; omega
      | cons b bt => simp [subNext] at h1 ⊢; omega

lemma binSubCmpFn_spec (a b : ℕ) :
    binSubCmpFn (encNat a ++ encNat b) = encNat (if b ≤ a then 1 else 0) ++ encNat (a - b) := by
  unfold binSubCmpFn
  let st0 : AddSt := ⟨false, [], Nat.bits a, Nat.bits b⟩
  have hprep : encFlag false ++ encBits [] ++ (encNat a ++ encNat b) = encAddSt st0 := by
    simp [encAddSt, st0, encNat_eq_encBits, List.append_assoc]
  dsimp only
  rw [hprep]
  let k := max (Nat.bits a).length (Nat.bits b).length
  have hk : k ≤ Polynomial.X.eval (encAddSt st0).length := by
    simp only [k, Polynomial.eval_X, encAddSt, st0, encFlag, List.length_append, encBits_length]
    omega
  have hdone := subNext_done st0 k le_rfl
  have hfix : ∀ j, k ≤ j → subNext^[j] st0 = subNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact subNext_fix _ hdone.1 hdone.2 (j - k)
  have hlen0 : (encAddSt st0).length = 8 + 2 * (Nat.bits a).length + 2 * (Nat.bits b).length := by
    simp [encAddSt, st0, encFlag, encBits_length]; omega
  have hlen : ∀ i ≤ Polynomial.X.eval (encAddSt st0).length,
      (encAddSt (subNext^[i] st0)).length ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 12).eval (encAddSt st0).length := by
    intro i _
    have hl := subNext_len_le st0 i
    have hst0_sum : st0.acc.length + st0.as.length + st0.bs.length =
        (Nat.bits a).length + (Nat.bits b).length := by simp [st0]
    rw [hst0_sum] at hl
    rw [hlen0]
    simp only [encAddSt, encFlag, List.length_append, encBits_length, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    cases (subNext^[i] st0).carry <;> simp <;> omega
  have hrun := iterP_spec encAddSt Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
    binSubStep subNext subNext_step_enc st0 k hk hfix hlen
  rw [hrun]
  let stf := subNext^[k] st0
  have hf0 : fieldN 0 (encAddSt stf) = encFlag stf.carry := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc, takeUntilPair_encBits, takeUntilPair_encBits_self]
  have hf1 : fieldN 1 (encAddSt stf) = encBits stf.acc := by
    simp [encAddSt, encFlag, fieldN, dropN, List.append_assoc,
      takeUntilPair_encBits, takeUntilPair_encBits_self, dropUntilPair_encBits]
  have hinv := subNext_iter_inv st0 k
  dsimp only at hinv
  change 2 ^ st0.acc.length * ofBitsList st0.as + 2 ^ stf.acc.length * ofBitsList stf.bs +
      2 ^ stf.acc.length * (if stf.carry then 1 else 0) + ofBitsList st0.acc.reverse =
    2 ^ stf.acc.length * ofBitsList stf.as + 2 ^ st0.acc.length * ofBitsList st0.bs +
      2 ^ st0.acc.length * (if st0.carry then 1 else 0) + ofBitsList stf.acc.reverse at hinv
  have hasf : stf.as = [] := hdone.1
  have hbsf : stf.bs = [] := hdone.2
  simp only [hasf, hbsf, st0, ofBitsList, List.reverse_nil, List.length_nil, pow_zero,
    one_mul, mul_zero, zero_add, add_zero, Bool.false_eq_true, ↓reduceIte, ofBitsList_bits] at hinv
  have hlt_acc : ofBitsList stf.acc.reverse < 2 ^ stf.acc.length := by
    have := ofBitsList_lt stf.acc.reverse
    rwa [List.length_reverse] at this
  rw [hf0, hf1]
  cases hc : stf.carry with
  | false =>
    rw [hc] at hinv
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add] at hinv
    have hle : b ≤ a := by omega
    have hdiff : ofBitsList stf.acc.reverse = a - b := by omega
    simp only [encFlag, Bool.false_eq_true, ↓reduceIte, hd2_encBits_nil, if_pos hle,
      revBitsFn_spec, canonBitsFn_spec, hdiff]
  | true =>
    rw [hc] at hinv
    simp only [↓reduceIte, mul_one] at hinv
    have hlt : a < b := by omega
    have hle : ¬ b ≤ a := by omega
    have hdiff : a - b = 0 := by omega
    simp [encFlag, hd2_encBits_cons, hle, hdiff]

-- Derived comparison & arithmetic combinators

def binGeFn (s : List Bool) : List Bool := fieldN 0 (binSubCmpFn s)
def binSubFn (s : List Bool) : List Bool := fieldN 1 (binSubCmpFn s)
def binLeFn (s : List Bool) : List Bool := binGeFn (fieldN 1 s ++ fieldN 0 s)
def binLtFn (s : List Bool) : List Bool :=
  if binGeFn s = encNat 1 then encNat 0 else encNat 1
def binEqFn (s : List Bool) : List Bool :=
  if binLeFn s = encNat 1 then binGeFn s else encNat 0
def binMinFn (s : List Bool) : List Bool :=
  if binLeFn s = encNat 1 then fieldN 0 s else fieldN 1 s

lemma inP_binGeFn (L : PolyLib) : L.InP binGeFn :=
  L.of_eq (L.inP_comp (inP_binSubCmpFn L) (inP_fieldN L 0)) (fun _ => rfl)
lemma inP_binSubFn (L : PolyLib) : L.InP binSubFn :=
  L.of_eq (L.inP_comp (inP_binSubCmpFn L) (inP_fieldN L 1)) (fun _ => rfl)
lemma inP_binLeFn (L : PolyLib) : L.InP binLeFn := by
  have hres :=
    L.inP_comp (L.inP_append (inP_fieldN L 1) (inP_fieldN L 0)) (inP_binGeFn L)
  exact L.of_eq hres (fun _ => rfl)
lemma inP_binLtFn (L : PolyLib) : L.InP binLtFn := by
  have hres :=
    L.inP_ite_eq (encNat 1) (inP_binGeFn L) (L.inP_const (encNat 0)) (L.inP_const (encNat 1))
  exact L.of_eq hres (fun _ => rfl)
lemma inP_binEqFn (L : PolyLib) : L.InP binEqFn := by
  have hres :=
    L.inP_ite_eq (encNat 1) (inP_binLeFn L) (inP_binGeFn L) (L.inP_const (encNat 0))
  exact L.of_eq hres (fun _ => rfl)
lemma inP_binMinFn (L : PolyLib) : L.InP binMinFn := by
  have hres :=
    L.inP_ite_eq (encNat 1) (inP_binLeFn L) (inP_fieldN L 0) (inP_fieldN L 1)
  exact L.of_eq hres (fun _ => rfl)

lemma binGeFn_spec (a b : ℕ) : binGeFn (encNat a ++ encNat b) = encNat (if b ≤ a then 1 else 0) := by
  simp [binGeFn, binSubCmpFn_spec, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self]
lemma binSubFn_spec (a b : ℕ) : binSubFn (encNat a ++ encNat b) = encNat (a - b) := by
  simp [binSubFn, binSubCmpFn_spec, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
lemma binLeFn_spec (a b : ℕ) : binLeFn (encNat a ++ encNat b) = encNat (if a ≤ b then 1 else 0) := by
  simp [binLeFn, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat, binGeFn_spec]
lemma binLtFn_spec (a b : ℕ) : binLtFn (encNat a ++ encNat b) = encNat (if a < b then 1 else 0) := by
  unfold binLtFn; rw [binGeFn_spec]
  by_cases h : b ≤ a
  · rw [if_pos h, if_pos rfl, if_neg (by omega)]
  · have hne : encNat 0 ≠ encNat 1 := by decide
    rw [if_neg h, if_neg hne, if_pos (by omega)]
lemma binEqFn_spec (a b : ℕ) : binEqFn (encNat a ++ encNat b) = encNat (if a = b then 1 else 0) := by
  unfold binEqFn; rw [binLeFn_spec, binGeFn_spec]
  by_cases h1 : a ≤ b
  · rw [if_pos h1, if_pos rfl]
    by_cases h2 : b ≤ a
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
  · have hne : encNat 0 ≠ encNat 1 := by decide
    rw [if_neg h1, if_neg hne, if_neg (by omega)]
lemma binMinFn_spec (a b : ℕ) : binMinFn (encNat a ++ encNat b) = encNat (min a b) := by
  unfold binMinFn; rw [binLeFn_spec]
  simp only [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos rfl, min_eq_left h]
  · rw [if_neg h, min_eq_right (le_of_not_ge h)]
    have hne : encNat 0 ≠ encNat 1 := by decide
    rw [if_neg hne]

-- Section 2d: `binDiv2Fn`, `binBitFn`, `natSizeFn`, `binMulFn`, `binDivModFn`, `natPowCappedFn`

def binDiv2Fn (s : List Bool) : List Bool :=
  if hd2 s = [false, false] then encNat 0 else tl2 s

lemma inP_binDiv2Fn (L : PolyLib) : L.InP binDiv2Fn := by
  have hres :=
    L.inP_ite_eq [false, false] L.inP_head2 (L.inP_const (encNat 0)) L.inP_drop2
  exact L.of_eq hres (fun _ => rfl)

lemma binDiv2Fn_spec (n : ℕ) : binDiv2Fn (encNat n) = encNat (n / 2) := by
  unfold binDiv2Fn
  cases n with
  | zero => simp [encNat, OMA.S_wpc_factoring_in_p.enc, hd2]
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hbits : Nat.bits (m + 1) = decide ((m + 1) % 2 = 1) :: Nat.bits ((m + 1) / 2) := by
      have hb : Nat.bit (decide ((m + 1) % 2 = 1)) ((m + 1) / 2) = m + 1 := by
        by_cases h : (m + 1) % 2 = 1
        · simp [h, Nat.bit_true]; omega
        · simp [h, Nat.bit_false]; omega
      have h2 := Nat.bits_append_bit ((m + 1) / 2) (decide ((m + 1) % 2 = 1)) (fun h => by
        by_cases hmod : (m + 1) % 2 = 1 <;> simp [hmod] <;> omega)
      rwa [hb] at h2
    rw [encNat_eq_encBits (m + 1), encNat_eq_encBits ((m + 1) / 2), hbits]
    simp [hd2_encBits_cons, tl2_encBits_cons]

def binBitFn (b : Bool) (s : List Bool) : List Bool :=
  if b = false ∧ hd2 s = [false, false] then encNat 0 else [true, b] ++ s

def binDoubleFn (s : List Bool) : List Bool :=
  if hd2 s = [false, false] then encNat 0 else [true, false] ++ s

def binDouble1Fn (s : List Bool) : List Bool :=
  [true, true] ++ s

lemma inP_binDoubleFn (L : PolyLib) : L.InP binDoubleFn := by
  have hres :=
    L.inP_ite_eq [false, false] L.inP_head2 (L.inP_const (encNat 0))
      (L.inP_append (L.inP_const [true, false]) L.inP_id)
  exact L.of_eq hres (fun _ => rfl)

lemma inP_binDouble1Fn (L : PolyLib) : L.InP binDouble1Fn := by
  have hres :=
    L.inP_append (L.inP_const [true, true]) L.inP_id
  exact L.of_eq hres (fun _ => rfl)

lemma binDoubleFn_spec (n : ℕ) : binDoubleFn (encNat n) = encNat (Nat.bit false n) := by
  unfold binDoubleFn
  cases n with
  | zero => simp [encNat, OMA.S_wpc_factoring_in_p.enc, hd2, Nat.bit]
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hbits : Nat.bits (Nat.bit false (m + 1)) = false :: Nat.bits (m + 1) :=
      Nat.bits_append_bit (m + 1) false (fun h => absurd h hne)
    have hnz : Nat.bits (m + 1) ≠ [] := by
      intro h; have := ofBitsList_bits (m + 1); rw [h] at this; simp [ofBitsList] at this
    rw [encNat_eq_encBits (m + 1), encNat_eq_encBits (Nat.bit false (m + 1)), hbits]
    cases hb : Nat.bits (m + 1) with
    | nil => exact absurd hb hnz
    | cons x xs => simp [hd2_encBits_cons]; rfl

lemma binDouble1Fn_spec (n : ℕ) : binDouble1Fn (encNat n) = encNat (Nat.bit true n) := by
  unfold binDouble1Fn
  have hbits : Nat.bits (Nat.bit true n) = true :: Nat.bits n :=
    Nat.bits_append_bit n true (by simp)
  rw [encNat_eq_encBits, encNat_eq_encBits, hbits]
  simp [encBits]

-- `natSizeFn`: count bits in `encNat n`
def natSizeStep (s : List Bool) : List Bool :=
  if hd2 (fieldN 1 s) = [false, false] then s
  else binAddFn (fieldN 0 s ++ encNat 1) ++ tl2 (fieldN 1 s)

lemma inP_natSizeStep (L : PolyLib) : L.InP natSizeStep := by
  have hres :=
    L.inP_ite_eq [false, false] (L.inP_comp (inP_fieldN L 1) L.inP_head2) L.inP_id
      (L.inP_append
        (L.inP_comp (L.inP_append (inP_fieldN L 0) (L.inP_const (encNat 1))) (inP_binAddFn L))
        (L.inP_comp (inP_fieldN L 1) L.inP_drop2))
  exact L.of_eq hres (fun _ => rfl)

def natSizeFn (s : List Bool) : List Bool :=
  let p := encNat 0 ++ s
  fieldN 0 (iterCapped natSizeStep (Polynomial.X.eval p.length)
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 12).eval p.length) p)

lemma inP_natSizeFn (L : PolyLib) : L.InP natSizeFn := by
  have hres :=
    L.inP_comp
      (L.inP_comp (L.inP_append (L.inP_const (encNat 0)) L.inP_id)
        (L.inP_iterPoly Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
          (inP_natSizeStep L)))
      (inP_fieldN L 0)
  exact L.of_eq hres (fun _ => rfl)

def natSizeNext : ℕ × List Bool → ℕ × List Bool
  | (c, []) => (c, [])
  | (c, _ :: bs) => (c + 1, bs)

lemma natSizeNext_iter (c : ℕ) (bs : List Bool) :
    ∀ j, bs.length ≤ j → natSizeNext^[j] (c, bs) = (c + bs.length, []) := by
  induction bs generalizing c with
  | nil =>
    intro j _; induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply]; simpa [natSizeNext] using ih
  | cons b t ih =>
    intro j hj; cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [natSizeNext]
      have := ih (c + 1) j (by simp at hj; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

lemma natSizeNext_sum (c : ℕ) (bs : List Bool) (i : ℕ) :
    (natSizeNext^[i] (c, bs)).1 + (natSizeNext^[i] (c, bs)).2.length = c + bs.length := by
  induction i generalizing c bs with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil => exact ih c []
    | cons _ t => rw [natSizeNext, ih (c + 1) t]; simp; omega

lemma natSizeFn_spec (n : ℕ) : natSizeFn (encNat n) = encNat n.size := by
  unfold natSizeFn
  let encSt : ℕ × List Bool → List Bool := fun p => encNat p.1 ++ encBits p.2
  have hstep : ∀ p, natSizeStep (encSt p) = encSt (natSizeNext p) := by
    rintro ⟨c, bs⟩
    cases bs with
    | nil =>
      simp [natSizeStep, natSizeNext, encSt, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self,
        dropUntilPair_encNat, takeUntilPair_encBits, takeUntilPair_encBits_self, hd2_encBits_nil, hd2_encBits_cons]
    | cons b t =>
      simp [natSizeStep, natSizeNext, encSt, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self,
        dropUntilPair_encNat, takeUntilPair_encBits, takeUntilPair_encBits_self, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons, cons_encBits, binAddFn_spec]
  have hprep : encNat 0 ++ encNat n = encSt (0, Nat.bits n) := rfl
  dsimp only
  rw [hprep]
  have hrun := iterP_spec encSt Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
    natSizeStep natSizeNext hstep (0, Nat.bits n) (Nat.bits n).length
    (by simp [encSt, encNat_length, encBits_length]; omega)
    (fun j hj => by
      rw [natSizeNext_iter 0 _ j hj, natSizeNext_iter 0 _ _ le_rfl])
    (fun i _ => by
      have hsum := natSizeNext_sum 0 (Nat.bits n) i
      have hsz : (natSizeNext^[i] (0, Nat.bits n)).1.size ≤ (natSizeNext^[i] (0, Nat.bits n)).1 :=
        Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [encSt, List.length_append, encNat_length, encBits_length, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_add] at hsum ⊢
      omega)
  rw [hrun, natSizeNext_iter 0 _ _ le_rfl]
  simp [encSt, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, bits_length_eq_size]

-- `binMulFn`: Russian peasant binary multiplication
def binMulStep (s : List Bool) : List Bool :=
  if hd2 (fieldN 2 s) = [false, false] then s
  else
    let acc' := if hd2 (fieldN 2 s) = [true, true] then binAddFn (fieldN 0 s ++ fieldN 1 s)
                else fieldN 0 s
    acc' ++ binDoubleFn (fieldN 1 s) ++ tl2 (fieldN 2 s)

lemma inP_binMulStep (L : PolyLib) : L.InP binMulStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hacc := L.inP_ite_eq [true, true] (L.inP_comp hf2 L.inP_head2)
    (L.inP_comp (L.inP_append hf0 hf1) (inP_binAddFn L)) hf0
  have hres := L.inP_ite_eq [false, false] (L.inP_comp hf2 L.inP_head2) L.inP_id
    (L.inP_append (L.inP_append hacc (L.inP_comp hf1 (inP_binDoubleFn L)))
      (L.inP_comp hf2 L.inP_drop2))

  exact L.of_eq hres (fun _ => rfl)
def binMulFn (s : List Bool) : List Bool :=
  let p := encNat 0 ++ s
  fieldN 0 (iterCapped binMulStep (Polynomial.X.eval p.length)
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval p.length) p)

lemma inP_binMulFn (L : PolyLib) : L.InP binMulFn := by
  have hres :=
    L.inP_comp
      (L.inP_comp (L.inP_append (L.inP_const (encNat 0)) L.inP_id)
        (L.inP_iterPoly Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
          (inP_binMulStep L)))
      (inP_fieldN L 0)
  exact L.of_eq hres (fun _ => rfl)

def mulNext : ℕ × ℕ × List Bool → ℕ × ℕ × List Bool
  | (acc, cur, []) => (acc, cur, [])
  | (acc, cur, b :: bs) => (if b then acc + cur else acc, Nat.bit false cur, bs)

lemma mulNext_iter (acc cur : ℕ) (bs : List Bool) :
    ∀ j, bs.length ≤ j →
      (mulNext^[j] (acc, cur, bs)).1 = acc + cur * ofBitsList bs ∧
      (mulNext^[j] (acc, cur, bs)).2.2 = [] := by
  induction bs generalizing acc cur with
  | nil =>
    intro j _
    have hfix : ∀ m, mulNext^[m] (acc, cur, []) = (acc, cur, []) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply]; dsimp only [mulNext]; exact ih
    rw [hfix]; simp [ofBitsList]
  | cons b t ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [mulNext]
      have h1 := ih (if b then acc + cur else acc) (Nat.bit false cur) j (by simp at hj; omega)
      refine ⟨?_, h1.2⟩
      rw [h1.1]
      cases b <;> simp [ofBitsList, Nat.bit] <;> ring

lemma mulNext_fix (acc cur : ℕ) : ∀ m, mulNext^[m] (acc, cur, []) = (acc, cur, []) := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; dsimp only [mulNext]; exact ih

lemma mulNext_size (a : ℕ) (bs : List Bool) (i : ℕ) :
    let st := mulNext^[i] (0, a, bs)
    st.1 ≤ a * ofBitsList bs ∧ st.2.1 ≤ a * 2 ^ bs.length ∧ st.2.2.length ≤ bs.length := by
  have hgen : ∀ (i acc cur : ℕ) (rem : List Bool),
      let st := mulNext^[i] (acc, cur, rem)
      st.1 ≤ acc + cur * ofBitsList rem ∧
      st.2.1 ≤ cur * 2 ^ rem.length ∧
      st.2.2.length ≤ rem.length := by
    intro i
    induction i with
    | zero =>
      intro acc cur rem; dsimp only
      refine ⟨Nat.le_add_right _ _, ?_, le_rfl⟩
      exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    | succ i ih =>
      intro acc cur rem
      rw [Function.iterate_succ_apply]
      cases rem with
      | nil =>
        have hfix := mulNext_fix acc cur i
        simp only [mulNext, hfix]
        exact ⟨le_rfl, by simp, le_rfl⟩
      | cons b t =>
        have h1 := ih (if b then acc + cur else acc) (Nat.bit false cur) t
        dsimp only [mulNext] at h1 ⊢
        have hcur : Nat.bit false cur = 2 * cur := by simp [Nat.bit_false]
        have hbit : cur * ofBitsList (b :: t) =
            (if b then cur else 0) + (Nat.bit false cur) * ofBitsList t := by
          cases b <;> simp [ofBitsList, Nat.bit_false, Nat.bit_true] <;> ring
        refine ⟨?_, ?_, Nat.le_trans h1.2.2 (Nat.le_succ _)⟩
        · have : (if b then acc + cur else acc) + Nat.bit false cur * ofBitsList t =
              acc + cur * ofBitsList (b :: t) := by
            rw [hbit]; cases b <;> simp <;> ring
          omega
        · calc (mulNext^[i] (if b then acc + cur else acc, Nat.bit false cur, t)).2.1
              ≤ Nat.bit false cur * 2 ^ t.length := h1.2.1
            _ = cur * 2 ^ (t.length + 1) := by rw [hcur, pow_succ]; ring
  have h0 := hgen i 0 a bs
  simpa using h0

lemma size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  calc a * b < 2 ^ a.size * 2 ^ b.size :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (a.size + b.size) := (pow_add 2 _ _).symm

lemma binMulFn_spec (a b : ℕ) : binMulFn (encNat a ++ encNat b) = encNat (a * b) := by
  unfold binMulFn
  let encSt : ℕ × ℕ × List Bool → List Bool := fun p => encNat p.1 ++ encNat p.2.1 ++ encBits p.2.2
  have hstep : ∀ p, binMulStep (encSt p) = encSt (mulNext p) := by
    rintro ⟨acc, cur, rem⟩
    cases rem with
    | nil =>
      simp [binMulStep, mulNext, encSt, fieldN, dropN, List.append_assoc,
        takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat, takeUntilPair_encBits, takeUntilPair_encBits_self, hd2_encBits_nil, hd2_encBits_cons]
    | cons bit t =>
      cases bit <;>
        simp [binMulStep, mulNext, encSt, fieldN, dropN, List.append_assoc,
          takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat, takeUntilPair_encBits, takeUntilPair_encBits_self,
          hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons, cons_encBits, binAddFn_spec, binDoubleFn_spec]
  have hprep : encNat 0 ++ (encNat a ++ encNat b) = encSt (0, a, Nat.bits b) := by
    simp [encSt, encNat_eq_encBits, List.append_assoc]
  dsimp only
  rw [hprep]
  let k := (Nat.bits b).length
  have hdone := mulNext_iter 0 a (Nat.bits b) k le_rfl
  have hfix : ∀ j, k ≤ j → mulNext^[j] (0, a, Nat.bits b) = mulNext^[k] (0, a, Nat.bits b) := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    rcases hp : mulNext^[k] (0, a, Nat.bits b) with ⟨u, v, w⟩
    have hw : w = [] := by rw [hp] at hdone; exact hdone.2
    subst hw
    exact mulNext_fix u v (j - k)
  have hlen : ∀ i ≤ Polynomial.X.eval (encSt (0, a, Nat.bits b)).length,
      (encSt (mulNext^[i] (0, a, Nat.bits b))).length ≤
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval (encSt (0, a, Nat.bits b)).length := by
    intro i _
    have hs := mulNext_size a (Nat.bits b) i
    dsimp only at hs
    rw [ofBitsList_bits, bits_length_eq_size] at hs
    have hsz1 : (mulNext^[i] (0, a, Nat.bits b)).1.size ≤ a.size + b.size :=
      (Nat.size_le_size hs.1).trans (size_mul_le a b)
    have hsz2 : (mulNext^[i] (0, a, Nat.bits b)).2.1.size ≤ a.size + b.size + 1 := by
      apply Nat.size_le.mpr
      calc (mulNext^[i] (0, a, Nat.bits b)).2.1
          ≤ a * 2 ^ b.size := hs.2.1
        _ < 2 ^ a.size * 2 ^ b.size := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (pow_pos (by decide) _)
        _ = 2 ^ (a.size + b.size) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (a.size + b.size + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsz3 : (mulNext^[i] (0, a, Nat.bits b)).2.2.length ≤ b.size := hs.2.2
    simp only [encSt, List.length_append, encNat_length, encBits_length, bits_length_eq_size,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encSt Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    binMulStep mulNext hstep (0, a, Nat.bits b) k
    (by simp [k, encSt, encNat_length, encBits_length]; omega)
    hfix hlen
  rw [hrun]
  have hf0 : fieldN 0 (encSt (mulNext^[k] (0, a, Nat.bits b))) =
      encNat (mulNext^[k] (0, a, Nat.bits b)).1 := by
    simp [encSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  rw [hf0, hdone.1, zero_add, ofBitsList_bits]

-- `binDivModFn`: Binary long division `(a, b) ↦ (a / b, a % b)`
def binDivModStep (s : List Bool) : List Bool :=
  if hd2 (fieldN 2 s) = [false, false] then s
  else
    let rem1 := if hd2 (fieldN 2 s) = [true, true] then binDouble1Fn (fieldN 1 s)
                else binDoubleFn (fieldN 1 s)
    let q := fieldN 0 s
    let b := fieldN 3 s
    let rem_a' := tl2 (fieldN 2 s)
    if binGeFn (rem1 ++ b) = encNat 1 then
      binDouble1Fn q ++ binSubFn (rem1 ++ b) ++ rem_a' ++ b
    else
      binDoubleFn q ++ rem1 ++ rem_a' ++ b

lemma inP_binDivModStep (L : PolyLib) : L.InP binDivModStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hrem1 := L.inP_ite_eq [true, true] (L.inP_comp hf2 L.inP_head2)
    (L.inP_comp hf1 (inP_binDouble1Fn L)) (L.inP_comp hf1 (inP_binDoubleFn L))
  have hcond := L.inP_comp (L.inP_append hrem1 hf3) (inP_binGeFn L)
  have hthen := L.inP_append
    (L.inP_append
      (L.inP_append (L.inP_comp hf0 (inP_binDouble1Fn L))
        (L.inP_comp (L.inP_append hrem1 hf3) (inP_binSubFn L)))
      (L.inP_comp hf2 L.inP_drop2))
    hf3
  have helse := L.inP_append
    (L.inP_append
      (L.inP_append (L.inP_comp hf0 (inP_binDoubleFn L)) hrem1)
      (L.inP_comp hf2 L.inP_drop2))
    hf3
  have hres := L.inP_ite_eq [false, false] (L.inP_comp hf2 L.inP_head2) L.inP_id
    (L.inP_ite_eq (encNat 1) hcond hthen helse)

  exact L.of_eq hres (fun _ => rfl)
def binDivModFn (s : List Bool) : List Bool :=
  if hd2 (fieldN 1 s) = [false, false] then
    encNat 0 ++ fieldN 0 s
  else
    let p := encNat 0 ++ encNat 0 ++ revBitsFn (fieldN 0 s) ++ fieldN 1 s
    let res := iterCapped binDivModStep (Polynomial.X.eval p.length)
      ((Polynomial.C 4 * Polynomial.X + Polynomial.C 24).eval p.length) p
    fieldN 0 res ++ fieldN 1 res

lemma inP_binDivModFn (L : PolyLib) : L.InP binDivModFn := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hprep := L.inP_append
    (L.inP_append (L.inP_const (encNat 0 ++ encNat 0)) (L.inP_comp hf0 (inP_revBitsFn L))) hf1
  have hiter := L.inP_comp hprep
    (L.inP_iterPoly Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 24)
      (inP_binDivModStep L))
  have hmain := L.inP_comp hiter (L.inP_append (inP_fieldN L 0) (inP_fieldN L 1))
  have hres := L.inP_ite_eq [false, false] (L.inP_comp hf1 L.inP_head2)
    (L.inP_append (L.inP_const (encNat 0)) hf0) hmain

  exact L.of_eq hres (fun _ => rfl)
structure DivSt where
  q : ℕ
  rem : ℕ
  revA : List Bool
  b : ℕ

def encDivSt (st : DivSt) : List Bool :=
  encNat st.q ++ encNat st.rem ++ encBits st.revA ++ encNat st.b

def divNext (st : DivSt) : DivSt :=
  match st.revA with
  | [] => st
  | bit :: rest =>
    let rem1 := Nat.bit bit st.rem
    if st.b ≤ rem1 then
      ⟨Nat.bit true st.q, rem1 - st.b, rest, st.b⟩
    else
      ⟨Nat.bit false st.q, rem1, rest, st.b⟩

lemma divNext_step_enc (st : DivSt) : binDivModStep (encDivSt st) = encDivSt (divNext st) := by
  rcases st with ⟨q, rem, revA, b⟩
  have hf0 : fieldN 0 (encDivSt ⟨q, rem, revA, b⟩) = encNat q := by
    simp [encDivSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encDivSt ⟨q, rem, revA, b⟩) = encNat rem := by
    simp [encDivSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encDivSt ⟨q, rem, revA, b⟩) = encBits revA := by
    simp [encDivSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat,
      takeUntilPair_encBits, takeUntilPair_encBits_self]
  have hf3 : fieldN 3 (encDivSt ⟨q, rem, revA, b⟩) = encNat b := by
    simp [encDivSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat,
      dropUntilPair_encBits]
  unfold binDivModStep
  rw [hf0, hf1, hf2, hf3]
  cases revA with
  | nil => simp [divNext, encDivSt, hd2_encBits_nil]
  | cons bit rest =>
    simp only [hd2_encBits_cons, tl2_encBits_cons]
    dsimp
    cases bit with
    | false =>
      simp only [List.cons.injEq, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false,
        ↓reduceIte, binDoubleFn_spec, binGeFn_spec, binSubFn_spec, binDouble1Fn_spec, divNext,
        encDivSt]
      by_cases hle : b ≤ Nat.bit false rem <;>
        simp only [hle, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide]
    | true =>
      simp only [List.cons.injEq, Bool.true_eq_false, false_and, and_self,
        ↓reduceIte, binDouble1Fn_spec, binDoubleFn_spec, binGeFn_spec, binSubFn_spec, divNext,
        encDivSt]
      by_cases hle : b ≤ Nat.bit true rem <;>
        simp only [hle, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide]

def divTotal (st : DivSt) : ℕ :=
  (st.q * st.b + st.rem) * 2 ^ st.revA.length + ofBitsList st.revA.reverse

lemma divNext_inv (st : DivSt) (hb : 0 < st.b) (hrem : st.rem < st.b) :
    divTotal (divNext st) = divTotal st ∧ (divNext st).rem < (divNext st).b ∧ (divNext st).b = st.b := by
  rcases st with ⟨q, rem, revA, b⟩
  dsimp only at hb hrem
  cases revA with
  | nil => exact ⟨rfl, hrem, rfl⟩
  | cons bit rest =>
    dsimp only [divNext, divTotal]
    have hrem1 : Nat.bit bit rem = 2 * rem + if bit then 1 else 0 := by
      cases bit <;> simp [Nat.bit_false, Nat.bit_true]
    have hrev : ofBitsList (bit :: rest).reverse =
        ofBitsList rest.reverse + if bit then 2 ^ rest.length else 0 := by
      rw [List.reverse_cons, ofBitsList_append_singleton, List.length_reverse]
    by_cases hle : b ≤ Nat.bit bit rem
    · rw [if_pos hle]
      have hq1 : Nat.bit true q = 2 * q + 1 := by simp [Nat.bit_true]
      have hrem' : Nat.bit bit rem - b < b := by rw [hrem1] at hle ⊢; cases bit <;> simp at hle ⊢ <;> omega
      refine ⟨?_, hrem', rfl⟩
      rw [hq1, hrev, List.length_cons, pow_succ]
      have hqb : (2 * q + 1) * b + (Nat.bit bit rem - b) = 2 * (q * b + rem) + if bit then 1 else 0 := by
        have hmul : (2 * q + 1) * b = 2 * (q * b) + b := by ring
        rw [hmul, hrem1]
        rw [hrem1] at hle
        cases bit <;> simp at hle ⊢ <;> omega
      rw [hqb]
      cases bit <;> simp <;> ring
    · rw [if_neg hle]
      have hq0 : Nat.bit false q = 2 * q := by simp [Nat.bit_false]
      have hrem' : Nat.bit bit rem < b := by omega
      refine ⟨?_, hrem', rfl⟩
      rw [hq0, hrev, List.length_cons, pow_succ, hrem1]
      cases bit <;> simp <;> ring

lemma divNext_iter_inv (st0 : DivSt) (hb : 0 < st0.b) (hrem : st0.rem < st0.b) (i : ℕ) :
    divTotal (divNext^[i] st0) = divTotal st0 ∧
      (divNext^[i] st0).rem < (divNext^[i] st0).b ∧
      (divNext^[i] st0).b = st0.b ∧
      (divNext^[i] st0).revA.length ≤ st0.revA.length := by
  induction i with
  | zero => exact ⟨rfl, hrem, rfl, le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hb_i : 0 < (divNext^[i] st0).b := by omega
    have hstep := divNext_inv (divNext^[i] st0) hb_i ih.2.1
    have hlen : (divNext (divNext^[i] st0)).revA.length ≤ (divNext^[i] st0).revA.length := by
      cases h : (divNext^[i] st0).revA with
      | nil => simp [divNext, h]
      | cons bit rest =>
        simp only [divNext, h]
        split_ifs <;> simp
    exact ⟨hstep.1.trans ih.1, hstep.2.1, hstep.2.2.trans ih.2.2.1, hlen.trans ih.2.2.2⟩

lemma divNext_done (st : DivSt) :
    ∀ j, st.revA.length ≤ j → (divNext^[j] st).revA = [] := by
  intro j
  induction j generalizing st with
  | zero => intro h; simp only [Function.iterate_zero, id_eq]; exact List.eq_nil_of_length_eq_zero (by omega)
  | succ j ih =>
    intro h
    rw [Function.iterate_succ_apply]
    rcases st with ⟨q, rem, revA, b⟩
    cases revA with
    | nil => exact ih _ (by simp [divNext])
    | cons bit rest =>
      simp only [divNext]
      split_ifs <;> exact ih _ (by simp at h ⊢; omega)

lemma divNext_fix (st : DivSt) (h : st.revA = []) : ∀ m, divNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : divNext st = st := by rcases st with ⟨q, rem, revA, b⟩; subst h; rfl
    rw [hst, ih]

lemma binDivModFn_spec (a b : ℕ) :
    binDivModFn (encNat a ++ encNat b) = encNat (a / b) ++ encNat (a % b) := by
  unfold binDivModFn
  have hf0_in : fieldN 0 (encNat a ++ encNat b) = encNat a := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1_in : fieldN 1 (encNat a ++ encNat b) = encNat b := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  rw [hf0_in, hf1_in]
  cases b with
  | zero =>
    simp [encNat, OMA.S_wpc_factoring_in_p.enc, hd2]
  | succ b' =>
    have hb_pos : 0 < b' + 1 := Nat.succ_pos b'
    have hnz : hd2 (encNat (b' + 1)) ≠ [false, false] := by
      have hne : Nat.bits (b' + 1) ≠ [] := by
        intro h; have := ofBitsList_bits (b' + 1); rw [h] at this; simp [ofBitsList] at this
      rw [encNat_eq_encBits]
      cases h : Nat.bits (b' + 1) with
      | nil => exact absurd h hne
      | cons x xs => simp [hd2_encBits_cons]
    rw [if_neg hnz]
    dsimp only
    rw [encNat_eq_encBits a, revBitsFn_spec]
    let st0 : DivSt := ⟨0, 0, (Nat.bits a).reverse, b' + 1⟩
    have hprep : encNat 0 ++ encNat 0 ++ encBits (Nat.bits a).reverse ++ encNat (b' + 1) = encDivSt st0 := rfl
    rw [hprep]
    let k := (Nat.bits a).length
    have hdone := divNext_done st0 k (by simp [st0, k])
    have hfix : ∀ j, k ≤ j → divNext^[j] st0 = divNext^[k] st0 := by
      intro j hj
      have hsplit : j = (j - k) + k := by omega
      rw [hsplit, Function.iterate_add_apply]
      exact divNext_fix _ hdone (j - k)
    have htot0 : divTotal st0 = a := by
      simp [divTotal, st0, ofBitsList_bits]
    have hlen : ∀ i ≤ Polynomial.X.eval (encDivSt st0).length,
        (encDivSt (divNext^[i] st0)).length ≤
          (Polynomial.C 4 * Polynomial.X + Polynomial.C 24).eval (encDivSt st0).length := by
      intro i _
      have hinv := divNext_iter_inv st0 hb_pos hb_pos i
      have hq_le : (divNext^[i] st0).q ≤ a := by
        have h1 := hinv.1
        rw [htot0] at h1
        have hpos2 : 1 ≤ 2 ^ (divNext^[i] st0).revA.length := Nat.one_le_pow _ _ (by decide)
        have hb1 : 1 ≤ (divNext^[i] st0).b := by omega
        have hmul1 : (divNext^[i] st0).q ≤ (divNext^[i] st0).q * (divNext^[i] st0).b :=
          Nat.le_mul_of_pos_right _ hb1
        have hmul2 : (divNext^[i] st0).q * (divNext^[i] st0).b ≤
            ((divNext^[i] st0).q * (divNext^[i] st0).b + (divNext^[i] st0).rem) *
              2 ^ (divNext^[i] st0).revA.length := by
          calc (divNext^[i] st0).q * (divNext^[i] st0).b
              ≤ (divNext^[i] st0).q * (divNext^[i] st0).b + (divNext^[i] st0).rem := Nat.le_add_right _ _
            _ ≤ _ := Nat.le_mul_of_pos_right _ hpos2
        dsimp only [divTotal] at h1
        omega
      have hrem_le : (divNext^[i] st0).rem ≤ b' + 1 := by have h1 := hinv.2.1; have h2 : (divNext^[i] st0).b = b' + 1 := hinv.2.2.1; rw [h2] at h1; omega
      have hq_sz : (divNext^[i] st0).q.size ≤ a.size := Nat.size_le_size hq_le
      have hrem_sz : (divNext^[i] st0).rem.size ≤ (b' + 1).size := Nat.size_le_size hrem_le
      have hb_sz : (divNext^[i] st0).b.size = (b' + 1).size := by rw [hinv.2.2.1]
      have hrev_le : (divNext^[i] st0).revA.length ≤ a.size := by
        have := hinv.2.2.2
        simpa [st0, bits_length_eq_size] using this
      have hlen0 : (encDivSt st0).length = 2 * (Nat.size 0) + 2 + (2 * (Nat.size 0) + 2) +
          (2 * a.size + 2) + (2 * (b' + 1).size + 2) := by
        simp [encDivSt, st0, encNat_length, encBits_length, bits_length_eq_size]; ring
      rw [hlen0]
      simp only [encDivSt, List.length_append, encNat_length, encBits_length,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have hrun := iterP_spec encDivSt Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 24)
      binDivModStep divNext divNext_step_enc st0 k
      (by simp [k, encDivSt, st0, encNat_length, encBits_length]; omega)
      hfix hlen
    rw [hrun]
    let stf := divNext^[k] st0
    have hinv := divNext_iter_inv st0 hb_pos hb_pos k
    have htotf : stf.q * (b' + 1) + stf.rem = a := by
      have h1 := hinv.1
      rw [htot0] at h1
      dsimp only [divTotal] at h1
      rw [hdone, hinv.2.2.1] at h1
      simpa [ofBitsList, stf] using h1
    have hremf : stf.rem < b' + 1 := by
      have h2 := hinv.2.1; rw [hinv.2.2.1] at h2; exact h2
    have hq_eq : stf.q = a / (b' + 1) := by
      have hdiv := Nat.div_add_mod a (b' + 1)
      have hmod := Nat.mod_lt a hb_pos
      have h1 : (b' + 1) * stf.q + stf.rem = (b' + 1) * (a / (b' + 1)) + a % (b' + 1) := by
        linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (b' + 1) * (stf.q + 1) ≤ (b' + 1) * (a / (b' + 1)) := Nat.mul_le_mul_left _ hlt
        have hexp : (b' + 1) * (stf.q + 1) = (b' + 1) * stf.q + (b' + 1) := by ring
        omega
      · have hle : (b' + 1) * (a / (b' + 1) + 1) ≤ (b' + 1) * stf.q := Nat.mul_le_mul_left _ hgt
        have hexp : (b' + 1) * (a / (b' + 1) + 1) = (b' + 1) * (a / (b' + 1)) + (b' + 1) := by ring
        omega
    have hrem_eq : stf.rem = a % (b' + 1) := by
      have hdiv := Nat.div_add_mod a (b' + 1)
      rw [hq_eq] at htotf
      linarith
    have hf0_out : fieldN 0 (encDivSt stf) = encNat stf.q := by
      simp [encDivSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
    have hf1_out : fieldN 1 (encDivSt stf) = encNat stf.rem := by
      simp [encDivSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
    rw [hf0_out, hf1_out, hq_eq, hrem_eq]

def binDivFn (s : List Bool) : List Bool := fieldN 0 (binDivModFn s)
def binModFn (s : List Bool) : List Bool := fieldN 1 (binDivModFn s)

lemma inP_binDivFn (L : PolyLib) : L.InP binDivFn :=
  L.of_eq (L.inP_comp (inP_binDivModFn L) (inP_fieldN L 0)) (fun _ => rfl)
lemma inP_binModFn (L : PolyLib) : L.InP binModFn :=
  L.of_eq (L.inP_comp (inP_binDivModFn L) (inP_fieldN L 1)) (fun _ => rfl)

lemma binDivFn_spec (a b : ℕ) : binDivFn (encNat a ++ encNat b) = encNat (a / b) := by
  simp [binDivFn, binDivModFn_spec, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self]

lemma binModFn_spec (a b : ℕ) : binModFn (encNat a ++ encNat b) = encNat (a % b) := by
  simp [binModFn, binDivModFn_spec, fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]

-- Section 3: Capped exponentiation `natPowCappedFn`, `hasPowInRangeFn`, `isPerfectPowerFn`

lemma min_mul_min (x y cap : ℕ) : min (min x cap * min y cap) cap = min (x * y) cap := by
  rcases Nat.eq_zero_or_pos cap with rfl | hcap
  · simp
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  by_cases h1 : x ≤ cap
  · by_cases h2 : y ≤ cap
    · rw [min_eq_left h1, min_eq_left h2]
    · have h2' : cap ≤ y := le_of_not_ge h2
      rw [min_eq_left h1, min_eq_right h2']
      have ha : cap ≤ x * cap := Nat.le_mul_of_pos_left cap hx
      have hb : cap ≤ x * y := le_trans ha (Nat.mul_le_mul_left x h2')
      rw [min_eq_right ha, min_eq_right hb]
  · have h1' : cap ≤ x := le_of_not_ge h1
    rw [min_eq_right h1']
    have hmy : 0 < min y cap := lt_min hy hcap
    have ha : cap ≤ cap * min y cap := Nat.le_mul_of_pos_right cap hmy
    have hb : cap ≤ x * y := le_trans h1' (Nat.le_mul_of_pos_right x hy)
    rw [min_eq_right ha, min_eq_right hb]

def powCapStep (s : List Bool) : List Bool :=
  if hd2 (fieldN 3 s) = [false, false] then s
  else
    let acc := fieldN 0 s
    let cap := fieldN 1 s
    let ac := fieldN 2 s
    let sq := binMinFn (binMulFn (acc ++ acc) ++ cap)
    let acc' := if hd2 (fieldN 3 s) = [true, true] then binMinFn (binMulFn (sq ++ ac) ++ cap)
                else sq
    acc' ++ cap ++ ac ++ tl2 (fieldN 3 s)

lemma inP_powCapStep (L : PolyLib) : L.InP powCapStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hsq := L.inP_comp (L.inP_append (L.inP_comp (L.inP_append hf0 hf0) (inP_binMulFn L)) hf1)
    (inP_binMinFn L)
  have hsqac := L.inP_comp (L.inP_append (L.inP_comp (L.inP_append hsq hf2) (inP_binMulFn L)) hf1)
    (inP_binMinFn L)
  have hacc := L.inP_ite_eq [true, true] (L.inP_comp hf3 L.inP_head2) hsqac hsq
  have hres := L.inP_ite_eq [false, false] (L.inP_comp hf3 L.inP_head2) L.inP_id
    (L.inP_append (L.inP_append (L.inP_append hacc hf1) hf2) (L.inP_comp hf3 L.inP_drop2))

  exact L.of_eq hres (fun _ => rfl)
def natPowCappedFn (s : List Bool) : List Bool :=
  let cap := fieldN 0 s
  let a := fieldN 1 s
  let b := fieldN 2 s
  let p := binMinFn (encNat 1 ++ cap) ++ cap ++ binMinFn (a ++ cap) ++ revBitsFn b
  fieldN 0 (iterCapped powCapStep (Polynomial.X.eval p.length)
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 24).eval p.length) p)

lemma inP_natPowCappedFn (L : PolyLib) : L.InP natPowCappedFn := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hprep := L.inP_append
    (L.inP_append
      (L.inP_append
        (L.inP_comp (L.inP_append (L.inP_const (encNat 1)) hf0) (inP_binMinFn L))
        hf0)
      (L.inP_comp (L.inP_append hf1 hf0) (inP_binMinFn L)))
    (L.inP_comp hf2 (inP_revBitsFn L))
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 24)
        (inP_powCapStep L)))
    (inP_fieldN L 0)

  exact L.of_eq hres (fun _ => rfl)
structure PowCapSt where
  acc : ℕ
  cap : ℕ
  ac : ℕ
  revB : List Bool

def encPowCapSt (st : PowCapSt) : List Bool :=
  encNat st.acc ++ encNat st.cap ++ encNat st.ac ++ encBits st.revB

def powCapNext (st : PowCapSt) : PowCapSt :=
  match st.revB with
  | [] => st
  | bit :: rest =>
    let sq := min (st.acc * st.acc) st.cap
    let acc' := if bit then min (sq * st.ac) st.cap else sq
    ⟨acc', st.cap, st.ac, rest⟩

lemma powCapNext_step_enc (st : PowCapSt) :
    powCapStep (encPowCapSt st) = encPowCapSt (powCapNext st) := by
  rcases st with ⟨acc, cap, ac, revB⟩
  have hf0 : fieldN 0 (encPowCapSt ⟨acc, cap, ac, revB⟩) = encNat acc := by
    simp [encPowCapSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encPowCapSt ⟨acc, cap, ac, revB⟩) = encNat cap := by
    simp [encPowCapSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encPowCapSt ⟨acc, cap, ac, revB⟩) = encNat ac := by
    simp [encPowCapSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encPowCapSt ⟨acc, cap, ac, revB⟩) = encBits revB := by
    simp [encPowCapSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat,
      takeUntilPair_encBits, takeUntilPair_encBits_self]
  unfold powCapStep
  rw [hf0, hf1, hf2, hf3]
  cases revB with
  | nil => simp [powCapNext, encPowCapSt, hd2_encBits_nil, hd2_encBits_cons]
  | cons bit rest =>
    cases bit <;>
      simp [powCapNext, encPowCapSt, hd2_encBits_nil, hd2_encBits_cons, tl2_encBits_cons, cons_encBits, binMulFn_spec, binMinFn_spec]

lemma powCapNext_iter (cap a : ℕ) :
    ∀ (revB : List Bool) (e j : ℕ), revB.length ≤ j →
      (powCapNext^[j] ⟨min (a ^ e) cap, cap, min a cap, revB⟩).acc =
        min (a ^ (e * 2 ^ revB.length + ofBitsList revB.reverse)) cap ∧
      (powCapNext^[j] ⟨min (a ^ e) cap, cap, min a cap, revB⟩).revB = [] := by
  intro revB
  induction revB with
  | nil =>
    intro e j _
    have hfix : ∀ m, powCapNext^[m] ⟨min (a ^ e) cap, cap, min a cap, []⟩ =
        ⟨min (a ^ e) cap, cap, min a cap, []⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply]; simpa [powCapNext] using ih
    rw [hfix]; simp [ofBitsList]
  | cons bit rest ih =>
    intro e j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [powCapNext]
      have hsq : min (min (a ^ e) cap * min (a ^ e) cap) cap = min (a ^ (2 * e)) cap := by
        rw [min_mul_min, ← pow_add, show e + e = 2 * e by ring]
      have hrev : ofBitsList (bit :: rest).reverse =
          ofBitsList rest.reverse + if bit then 2 ^ rest.length else 0 := by
        rw [List.reverse_cons, ofBitsList_append_singleton, List.length_reverse]
      cases bit with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hsq]
        have h1 := ih (2 * e) j (by simp at hj; omega)
        refine ⟨?_, h1.2⟩
        rw [h1.1, hrev]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons, pow_succ]
        congr 2; ring
      | true =>
        simp only [↓reduceIte, hsq]
        have hmul : min (min (a ^ (2 * e)) cap * min a cap) cap = min (a ^ (2 * e + 1)) cap := by
          rw [min_mul_min, ← pow_succ]
        rw [hmul]
        have h1 := ih (2 * e + 1) j (by simp at hj; omega)
        refine ⟨?_, h1.2⟩
        rw [h1.1, hrev]
        simp only [↓reduceIte, List.length_cons, pow_succ]
        congr 2; ring

lemma powCapNext_fix (st : PowCapSt) (h : st.revB = []) : ∀ m, powCapNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : powCapNext st = st := by rcases st with ⟨x, y, z, w⟩; subst h; rfl
    rw [hst, ih]

lemma powCapNext_bounds (st0 : PowCapSt) (hacc : st0.acc ≤ st0.cap) (hac : st0.ac ≤ st0.cap) (i : ℕ) :
    (powCapNext^[i] st0).acc ≤ st0.cap ∧ (powCapNext^[i] st0).cap = st0.cap ∧
      (powCapNext^[i] st0).ac ≤ st0.cap ∧ (powCapNext^[i] st0).revB.length ≤ st0.revB.length := by
  induction i with
  | zero => exact ⟨hacc, rfl, hac, le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases hp : powCapNext^[i] st0 with ⟨acc, cap, ac, revB⟩
    rw [hp] at ih
    cases revB with
    | nil => exact ih
    | cons bit rest =>
      simp only [powCapNext]
      refine ⟨?_, ih.2.1, ih.2.2.1, by have := ih.2.2.2; simp at this; omega⟩
      cases bit <;> (rw [← ih.2.1]; exact min_le_right _ _)

lemma natPowCappedFn_spec (cap a b : ℕ) :
    natPowCappedFn (encNat cap ++ encNat a ++ encNat b) = encNat (min (a ^ b) cap) := by
  unfold natPowCappedFn
  have hf0 : fieldN 0 (encNat cap ++ encNat a ++ encNat b) = encNat cap := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encNat cap ++ encNat a ++ encNat b) = encNat a := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encNat cap ++ encNat a ++ encNat b) = encNat b := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  dsimp only
  rw [hf0, hf1, hf2, binMinFn_spec, binMinFn_spec, encNat_eq_encBits b, revBitsFn_spec]
  let st0 : PowCapSt := ⟨min 1 cap, cap, min a cap, (Nat.bits b).reverse⟩
  have hprep : encNat (min 1 cap) ++ encNat cap ++ encNat (min a cap) ++
      encBits (Nat.bits b).reverse = encPowCapSt st0 := rfl
  rw [hprep]
  let k := (Nat.bits b).length
  have hdone := powCapNext_iter cap a (Nat.bits b).reverse 0 k (by simp [k])
  have hst0_eq : (⟨min (a ^ 0) cap, cap, min a cap, (Nat.bits b).reverse⟩ : PowCapSt) = st0 := by
    simp [st0]
  rw [hst0_eq] at hdone
  have hfix : ∀ j, k ≤ j → powCapNext^[j] st0 = powCapNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact powCapNext_fix _ hdone.2 (j - k)
  have hlen : ∀ i ≤ Polynomial.X.eval (encPowCapSt st0).length,
      (encPowCapSt (powCapNext^[i] st0)).length ≤
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 24).eval (encPowCapSt st0).length := by
    intro i _
    have hb := powCapNext_bounds st0 (min_le_right 1 cap) (min_le_right a cap) i
    have h1 : (powCapNext^[i] st0).acc.size ≤ cap.size := Nat.size_le_size hb.1
    have h2 : (powCapNext^[i] st0).cap.size = cap.size := by rw [hb.2.1]
    have h3 : (powCapNext^[i] st0).ac.size ≤ cap.size := Nat.size_le_size hb.2.2.1
    have h4 : (powCapNext^[i] st0).revB.length ≤ (Nat.bits b).length := by
      simpa [st0] using hb.2.2.2
    have hlen0 : (encPowCapSt st0).length = 2 * (min 1 cap).size + 2 + (2 * cap.size + 2) +
        (2 * (min a cap).size + 2) + (2 * (Nat.bits b).length + 2) := by
      simp [encPowCapSt, st0, encNat_length, encBits_length]; ring
    rw [hlen0]
    simp only [encPowCapSt, List.length_append, encNat_length, encBits_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encPowCapSt Polynomial.X (Polynomial.C 4 * Polynomial.X + Polynomial.C 24)
    powCapStep powCapNext powCapNext_step_enc st0 k
    (by simp [k, encPowCapSt, st0, encNat_length, encBits_length]; omega)
    hfix hlen
  rw [hrun]
  have hf0_out : fieldN 0 (encPowCapSt (powCapNext^[k] st0)) = encNat (powCapNext^[k] st0).acc := by
    simp [encPowCapSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  rw [hf0_out, hdone.1]
  simp [ofBitsList_bits]

-- Section 3b: `hasPowInRangeFn` and `isPerfectPowerFn`

/-- Concrete capped-power binary search matching `AKS.hasPowInRange`. -/
def hasPowInRangeRef (n b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi < lo then false
    else
      let mid := (lo + hi) / 2
      let v := min (mid ^ b) (n + 1)
      if v = n then true
      else if v < n then hasPowInRangeRef n b fuel (mid + 1) hi
      else if mid = 0 then false
      else hasPowInRangeRef n b fuel lo (mid - 1)

def isPerfectPowerRef (n : ℕ) : Bool :=
  (List.range (n.size + 1)).any (fun b =>
    decide (2 ≤ b) && hasPowInRangeRef n b (n.size + 2) 1 n)

-- State: (found, fuel, n, b, lo, hi)
def powSearchStep (s : List Bool) : List Bool :=
  let found := fieldN 0 s
  let fuel := fieldN 1 s
  let n := fieldN 2 s
  let b := fieldN 3 s
  let lo := fieldN 4 s
  let hi := fieldN 5 s
  if found = encNat 1 then s
  else if fuel = encNat 0 then s
  else if binLtFn (hi ++ lo) = encNat 1 then encNat 0 ++ encNat 0 ++ n ++ b ++ lo ++ hi
  else
    let mid := binDiv2Fn (binAddFn (lo ++ hi))
    let v := natPowCappedFn (binAddFn (n ++ encNat 1) ++ mid ++ b)
    let fuel' := binSubFn (fuel ++ encNat 1)
    if binEqFn (v ++ n) = encNat 1 then
      encNat 1 ++ encNat 0 ++ n ++ b ++ lo ++ hi
    else if binLtFn (v ++ n) = encNat 1 then
      encNat 0 ++ fuel' ++ n ++ b ++ binAddFn (mid ++ encNat 1) ++ hi
    else if mid = encNat 0 then
      encNat 0 ++ encNat 0 ++ n ++ b ++ lo ++ hi
    else
      encNat 0 ++ fuel' ++ n ++ b ++ lo ++ binSubFn (mid ++ encNat 1)

lemma inP_powSearchStep (L : PolyLib) : L.InP powSearchStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hf4 := inP_fieldN L 4
  have hf5 := inP_fieldN L 5
  have hmid := L.inP_comp (L.inP_comp (L.inP_append hf4 hf5) (inP_binAddFn L)) (inP_binDiv2Fn L)
  have hn1 := L.inP_comp (L.inP_append hf2 (L.inP_const (encNat 1))) (inP_binAddFn L)
  have hv := L.inP_comp (L.inP_append (L.inP_append hn1 hmid) hf3) (inP_natPowCappedFn L)
  have hfuel' := L.inP_comp (L.inP_append hf1 (L.inP_const (encNat 1))) (inP_binSubFn L)
  have hzeroStop := L.inP_append
    (L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 0 ++ encNat 0)) hf2) hf3) hf4) hf5
  have hfoundStop := L.inP_append
    (L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 1 ++ encNat 0)) hf2) hf3) hf4) hf5
  have hgoHi := L.inP_append
    (L.inP_append
      (L.inP_append
        (L.inP_append (L.inP_append (L.inP_const (encNat 0)) hfuel') hf2) hf3)
      (L.inP_comp (L.inP_append hmid (L.inP_const (encNat 1))) (inP_binAddFn L)))
    hf5
  have hgoLo := L.inP_append
    (L.inP_append
      (L.inP_append
        (L.inP_append (L.inP_append (L.inP_const (encNat 0)) hfuel') hf2) hf3)
      hf4)
    (L.inP_comp (L.inP_append hmid (L.inP_const (encNat 1))) (inP_binSubFn L))
  have hbody :=
    L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hv hf2) (inP_binEqFn L)) hfoundStop
      (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hv hf2) (inP_binLtFn L)) hgoHi
        (L.inP_ite_eq (encNat 0) hmid hzeroStop hgoLo))
  have hres := L.inP_ite_eq (encNat 1) hf0 L.inP_id
    (L.inP_ite_eq (encNat 0) hf1 L.inP_id
      (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hf5 hf4) (inP_binLtFn L)) hzeroStop hbody))

  exact L.of_eq hres (fun _ => rfl)
def hasPowInRangeFn (s : List Bool) : List Bool :=
  let n := fieldN 0 s
  let b := fieldN 1 s
  let fuel := binAddFn (natSizeFn n ++ encNat 2)
  let p := encNat 0 ++ fuel ++ n ++ b ++ encNat 1 ++ n
  fieldN 0 (iterCapped powSearchStep ((Polynomial.X + Polynomial.C 4).eval p.length)
    ((Polynomial.C 6 * Polynomial.X + Polynomial.C 30).eval p.length) p)

lemma inP_hasPowInRangeFn (L : PolyLib) : L.InP hasPowInRangeFn := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hfuel := L.inP_comp (L.inP_append (L.inP_comp hf0 (inP_natSizeFn L)) (L.inP_const (encNat 2)))
    (inP_binAddFn L)
  have hprep := L.inP_append
    (L.inP_append
      (L.inP_append
        (L.inP_append (L.inP_append (L.inP_const (encNat 0)) hfuel) hf0)
        hf1)
      (L.inP_const (encNat 1)))
    hf0
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly (Polynomial.X + Polynomial.C 4) (Polynomial.C 6 * Polynomial.X + Polynomial.C 30)
        (inP_powSearchStep L)))
    (inP_fieldN L 0)

  exact L.of_eq hres (fun _ => rfl)
structure PowSearchSt where
  found : ℕ
  fuel : ℕ
  n : ℕ
  b : ℕ
  lo : ℕ
  hi : ℕ

def encPowSearchSt (st : PowSearchSt) : List Bool :=
  encNat st.found ++ encNat st.fuel ++ encNat st.n ++ encNat st.b ++ encNat st.lo ++ encNat st.hi

def powSearchNext (st : PowSearchSt) : PowSearchSt :=
  if st.found = 1 then st
  else if st.fuel = 0 then st
  else if st.hi < st.lo then ⟨0, 0, st.n, st.b, st.lo, st.hi⟩
  else
    let mid := (st.lo + st.hi) / 2
    let v := min (mid ^ st.b) (st.n + 1)
    if v = st.n then ⟨1, 0, st.n, st.b, st.lo, st.hi⟩
    else if v < st.n then ⟨0, st.fuel - 1, st.n, st.b, mid + 1, st.hi⟩
    else if mid = 0 then ⟨0, 0, st.n, st.b, st.lo, st.hi⟩
    else ⟨0, st.fuel - 1, st.n, st.b, st.lo, mid - 1⟩

lemma powSearchNext_step_enc (st : PowSearchSt) :
    powSearchStep (encPowSearchSt st) = encPowSearchSt (powSearchNext st) := by
  rcases st with ⟨found, fuel, n, b, lo, hi⟩
  have hf0 : fieldN 0 (encPowSearchSt ⟨found, fuel, n, b, lo, hi⟩) = encNat found := by
    simp [encPowSearchSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encPowSearchSt ⟨found, fuel, n, b, lo, hi⟩) = encNat fuel := by
    simp [encPowSearchSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encPowSearchSt ⟨found, fuel, n, b, lo, hi⟩) = encNat n := by
    simp [encPowSearchSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encPowSearchSt ⟨found, fuel, n, b, lo, hi⟩) = encNat b := by
    simp [encPowSearchSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf4 : fieldN 4 (encPowSearchSt ⟨found, fuel, n, b, lo, hi⟩) = encNat lo := by
    simp [encPowSearchSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf5 : fieldN 5 (encPowSearchSt ⟨found, fuel, n, b, lo, hi⟩) = encNat hi := by
    simp [encPowSearchSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  unfold powSearchStep powSearchNext
  dsimp only
  rw [hf0, hf1, hf2, hf3, hf4, hf5]
  by_cases h1 : found = 1
  · simp [h1]
  · simp only [encNat_eq_iff, h1, ↓reduceIte]
    by_cases h2 : fuel = 0
    · simp [h2]
    · simp only [h2, ↓reduceIte, binLtFn_spec]
      by_cases h3 : hi < lo
      · simp [h3, encPowSearchSt]
      · simp only [h3, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide]
        simp only [binAddFn_spec, binDiv2Fn_spec, natPowCappedFn_spec, binSubFn_spec,
          binEqFn_spec, binLtFn_spec]
        split_ifs <;> simp [encPowSearchSt, encNat_eq_iff] at * <;> omega

lemma powSearchNext_fix (st : PowSearchSt) (h : st.fuel = 0) :
    ∀ m, powSearchNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : powSearchNext st = st := by
      unfold powSearchNext; split_ifs <;> simp_all
    rw [hst, ih]

lemma powSearchNext_iter (n b : ℕ) :
    ∀ fuel lo hi j, fuel ≤ j →
      (powSearchNext^[j] ⟨0, fuel, n, b, lo, hi⟩).found =
        (if hasPowInRangeRef n b fuel lo hi then 1 else 0) ∧
      (powSearchNext^[j] ⟨0, fuel, n, b, lo, hi⟩).fuel = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi j _
    rw [powSearchNext_fix ⟨0, 0, n, b, lo, hi⟩ rfl j]
    simp [hasPowInRangeRef]
  | succ fuel ih =>
    intro lo hi j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      unfold hasPowInRangeRef
      by_cases h1 : hi < lo
      · have hst : powSearchNext ⟨0, fuel + 1, n, b, lo, hi⟩ = ⟨0, 0, n, b, lo, hi⟩ := by
          unfold powSearchNext; simp [h1]
        rw [hst, if_pos h1, powSearchNext_fix ⟨0, 0, n, b, lo, hi⟩ rfl j]
        simp
      · rw [if_neg h1]
        by_cases h2 : min (((lo + hi) / 2) ^ b) (n + 1) = n
        · have hst : powSearchNext ⟨0, fuel + 1, n, b, lo, hi⟩ = ⟨1, 0, n, b, lo, hi⟩ := by
            unfold powSearchNext; simp [h1, h2]
          rw [hst, if_pos h2, powSearchNext_fix ⟨1, 0, n, b, lo, hi⟩ rfl j]
          simp
        · rw [if_neg h2]
          by_cases h3 : min (((lo + hi) / 2) ^ b) (n + 1) < n
          · have hst : powSearchNext ⟨0, fuel + 1, n, b, lo, hi⟩ = ⟨0, fuel, n, b, (lo + hi) / 2 + 1, hi⟩ := by
              unfold powSearchNext; simp [h1, h2, h3]
            rw [hst, if_pos h3]
            exact ih ((lo + hi) / 2 + 1) hi j (by omega)
          · rw [if_neg h3]
            by_cases h4 : (lo + hi) / 2 = 0
            · have hst : powSearchNext ⟨0, fuel + 1, n, b, lo, hi⟩ = ⟨0, 0, n, b, lo, hi⟩ := by
                unfold powSearchNext
                dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, if_neg h3, if_pos h4]
              rw [hst, if_pos h4, powSearchNext_fix ⟨0, 0, n, b, lo, hi⟩ rfl j]
              simp
            · have hst : powSearchNext ⟨0, fuel + 1, n, b, lo, hi⟩ = ⟨0, fuel, n, b, lo, (lo + hi) / 2 - 1⟩ := by
                unfold powSearchNext; simp [h1, h2, h3, h4]
              rw [hst, if_neg h4]
              exact ih lo ((lo + hi) / 2 - 1) j (by omega)

lemma powSearchNext_bounds (st0 : PowSearchSt) (hf : st0.found ≤ 1)
    (hlo : st0.lo ≤ st0.n + 1) (hhi : st0.hi ≤ st0.n) (i : ℕ) :
    let st := powSearchNext^[i] st0
    st.found ≤ 1 ∧ st.fuel ≤ st0.fuel ∧ st.n = st0.n ∧ st.b = st0.b ∧
      st.lo ≤ st0.n + 1 ∧ st.hi ≤ st0.n := by
  induction i with
  | zero => exact ⟨hf, le_rfl, rfl, rfl, hlo, hhi⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : powSearchNext^[i] st0 with ⟨found, fuel, n, b, lo, hi⟩
    rw [hp] at ih
    unfold powSearchNext
    dsimp only
    split_ifs <;> (dsimp only at ih ⊢; refine ⟨by omega, by omega, ih.2.2.1, ih.2.2.2.1, by omega, by omega⟩)

lemma hasPowInRangeFn_spec (n b : ℕ) :
    hasPowInRangeFn (encNat n ++ encNat b) =
      encNat (if hasPowInRangeRef n b (n.size + 2) 1 n then 1 else 0) := by
  unfold hasPowInRangeFn
  have hf0 : fieldN 0 (encNat n ++ encNat b) = encNat n := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encNat n ++ encNat b) = encNat b := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  dsimp only
  rw [hf0, hf1, natSizeFn_spec, binAddFn_spec]
  let st0 : PowSearchSt := ⟨0, n.size + 2, n, b, 1, n⟩
  have hprep : encNat 0 ++ encNat (n.size + 2) ++ encNat n ++ encNat b ++ encNat 1 ++ encNat n =
      encPowSearchSt st0 := rfl
  rw [hprep]
  let k := n.size + 2
  have hdone := powSearchNext_iter n b k 1 n k le_rfl
  have hfix : ∀ j, k ≤ j → powSearchNext^[j] st0 = powSearchNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact powSearchNext_fix _ hdone.2 (j - k)
  have hlen : ∀ i ≤ (Polynomial.X + Polynomial.C 4).eval (encPowSearchSt st0).length,
      (encPowSearchSt (powSearchNext^[i] st0)).length ≤
        (Polynomial.C 6 * Polynomial.X + Polynomial.C 30).eval (encPowSearchSt st0).length := by
    intro i _
    have hb := powSearchNext_bounds st0 (by dsimp [st0]; omega) (by dsimp [st0]; omega) le_rfl i
    dsimp only at hb
    have h1 : (powSearchNext^[i] st0).found.size ≤ 1 := by
      have : (1 : ℕ).size = 1 := by decide
      exact (Nat.size_le_size hb.1).trans this.le
    have h2 : (powSearchNext^[i] st0).fuel.size ≤ (n.size + 2).size := Nat.size_le_size hb.2.1
    have h3 : (powSearchNext^[i] st0).n.size = n.size := by rw [hb.2.2.1]
    have h4 : (powSearchNext^[i] st0).b.size = b.size := by rw [hb.2.2.2.1]
    have h5 : (powSearchNext^[i] st0).lo.size ≤ n.size + 1 := by
      apply (Nat.size_le_size hb.2.2.2.2.1).trans
      apply Nat.size_le.mpr
      have := Nat.lt_size_self n
      have hpow : 2 ^ (n.size + 1) = 2 * 2 ^ n.size := by rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ n.size := Nat.one_le_pow _ _ (by decide)
      dsimp only [st0]; omega
    have h6 : (powSearchNext^[i] st0).hi.size ≤ n.size := Nat.size_le_size hb.2.2.2.2.2
    have hlen0 : (encPowSearchSt st0).length = 2 * (Nat.size 0) + 2 + (2 * (n.size + 2).size + 2) +
        (2 * n.size + 2) + (2 * b.size + 2) + (2 * (Nat.size 1) + 2) + (2 * n.size + 2) := by
      simp [encPowSearchSt, st0, encNat_length]; ring
    rw [hlen0]
    simp only [encPowSearchSt, List.length_append, encNat_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encPowSearchSt (Polynomial.X + Polynomial.C 4)
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 30)
    powSearchStep powSearchNext powSearchNext_step_enc st0 k
    (by simp [k, encPowSearchSt, st0, encNat_length]; omega)
    hfix hlen
  rw [hrun]
  have hf0_out : fieldN 0 (encPowSearchSt (powSearchNext^[k] st0)) = encNat (powSearchNext^[k] st0).found := by
    simp [encPowSearchSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  rw [hf0_out, hdone.1]

-- `isPerfectPowerFn`: loop `b` from `2` to `n.size`
-- State: (found, n, b, bMax)
def isPP_Step (s : List Bool) : List Bool :=
  let found := fieldN 0 s
  let n := fieldN 1 s
  let b := fieldN 2 s
  let bMax := fieldN 3 s
  if found = encNat 1 then s
  else if binLtFn (bMax ++ b) = encNat 1 then s
  else if hasPowInRangeFn (n ++ b) = encNat 1 then
    encNat 1 ++ n ++ b ++ bMax
  else
    encNat 0 ++ n ++ binAddFn (b ++ encNat 1) ++ bMax

lemma inP_isPP_Step (L : PolyLib) : L.InP isPP_Step := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hres := L.inP_ite_eq (encNat 1) hf0 L.inP_id
    (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hf3 hf2) (inP_binLtFn L)) L.inP_id
      (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hf1 hf2) (inP_hasPowInRangeFn L))
        (L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 1)) hf1) hf2) hf3)
        (L.inP_append
          (L.inP_append
            (L.inP_append (L.inP_const (encNat 0)) hf1)
            (L.inP_comp (L.inP_append hf2 (L.inP_const (encNat 1))) (inP_binAddFn L)))
          hf3)))

  exact L.of_eq hres (fun _ => rfl)
def isPerfectPowerFn (s : List Bool) : List Bool :=
  let p := encNat 0 ++ s ++ encNat 2 ++ natSizeFn s
  fieldN 0 (iterCapped isPP_Step ((Polynomial.X + Polynomial.C 4).eval p.length)
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval p.length) p)

lemma inP_isPerfectPowerFn (L : PolyLib) : L.InP isPerfectPowerFn := by
  have hprep := L.inP_append
    (L.inP_append (L.inP_append (L.inP_const (encNat 0)) L.inP_id) (L.inP_const (encNat 2)))
    (inP_natSizeFn L)
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly (Polynomial.X + Polynomial.C 4) (Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
        (inP_isPP_Step L)))
    (inP_fieldN L 0)

  exact L.of_eq hres (fun _ => rfl)
structure Loop4St where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ

def encLoop4 (st : Loop4St) : List Bool :=
  encNat st.f0 ++ encNat st.f1 ++ encNat st.f2 ++ encNat st.f3

def isPPNext (st : Loop4St) : Loop4St :=
  if st.f0 = 1 then st
  else if st.f3 < st.f2 then st
  else if hasPowInRangeRef st.f1 st.f2 (st.f1.size + 2) 1 st.f1 then ⟨1, st.f1, st.f2, st.f3⟩
  else ⟨0, st.f1, st.f2 + 1, st.f3⟩

lemma isPPNext_step_enc (st : Loop4St) : isPP_Step (encLoop4 st) = encLoop4 (isPPNext st) := by
  rcases st with ⟨a, b, c, d⟩
  have hf0 : fieldN 0 (encLoop4 ⟨a, b, c, d⟩) = encNat a := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encLoop4 ⟨a, b, c, d⟩) = encNat b := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encLoop4 ⟨a, b, c, d⟩) = encNat c := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encLoop4 ⟨a, b, c, d⟩) = encNat d := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  unfold isPP_Step isPPNext
  dsimp only
  rw [hf0, hf1, hf2, hf3]
  simp only [encNat_eq_iff, binLtFn_spec, hasPowInRangeFn_spec, binAddFn_spec]
  split_ifs <;> simp [encLoop4] at * <;> omega

lemma isPPNext_iter (n bMax : ℕ) :
    ∀ rem b j, b + rem = bMax + 1 → rem ≤ j →
      (isPPNext^[j] ⟨0, n, b, bMax⟩).f0 =
        (if ∃ k, b ≤ k ∧ k ≤ bMax ∧ hasPowInRangeRef n k (n.size + 2) 1 n = true then 1 else 0) ∧
      ((isPPNext^[j] ⟨0, n, b, bMax⟩).f0 = 1 ∨ bMax < (isPPNext^[j] ⟨0, n, b, bMax⟩).f2) := by
  intro rem
  induction rem with
  | zero =>
    intro b j hsum _
    have hgt : bMax < b := by omega
    have hfix : ∀ m, isPPNext^[m] ⟨0, n, b, bMax⟩ = ⟨0, n, b, bMax⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply]
        have : isPPNext ⟨0, n, b, bMax⟩ = ⟨0, n, b, bMax⟩ := by
          unfold isPPNext; simp [hgt]
        rw [this, ih]
    rw [hfix]
    refine ⟨?_, Or.inr hgt⟩
    have hno : ¬ ∃ k, b ≤ k ∧ k ≤ bMax ∧ hasPowInRangeRef n k (n.size + 2) 1 n = true := by
      rintro ⟨k, h1, h2, _⟩; omega
    simp [hno]
  | succ rem ih =>
    intro b j hsum hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      have hle : ¬ bMax < b := by omega
      by_cases hhit : hasPowInRangeRef n b (n.size + 2) 1 n = true
      · have h1 : isPPNext ⟨0, n, b, bMax⟩ = ⟨1, n, b, bMax⟩ := by
          unfold isPPNext; simp [hle, hhit]
        have hfix : ∀ m, isPPNext^[m] ⟨1, n, b, bMax⟩ = ⟨1, n, b, bMax⟩ := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            have hst : isPPNext ⟨1, n, b, bMax⟩ = ⟨1, n, b, bMax⟩ := by unfold isPPNext; simp
            rw [Function.iterate_succ_apply, hst]; exact ihm
        rw [h1, hfix]
        refine ⟨?_, Or.inl rfl⟩
        have hex : ∃ k, b ≤ k ∧ k ≤ bMax ∧ hasPowInRangeRef n k (n.size + 2) 1 n = true :=
          ⟨b, le_rfl, by omega, hhit⟩
        simp [hex]
      · have h1 : isPPNext ⟨0, n, b, bMax⟩ = ⟨0, n, b + 1, bMax⟩ := by
          unfold isPPNext; simp [hle, hhit]
        rw [h1]
        have hrec := ih (b + 1) j (by omega) (by omega)
        refine ⟨?_, hrec.2⟩
        rw [hrec.1]
        have hiff : (∃ k, b + 1 ≤ k ∧ k ≤ bMax ∧ hasPowInRangeRef n k (n.size + 2) 1 n = true) ↔
            (∃ k, b ≤ k ∧ k ≤ bMax ∧ hasPowInRangeRef n k (n.size + 2) 1 n = true) := by
          constructor
          · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, by omega, hk2, hk3⟩
          · rintro ⟨k, hk1, hk2, hk3⟩
            by_cases heq : k = b
            · subst heq; exact absurd hk3 hhit
            · exact ⟨k, by omega, hk2, hk3⟩
        simp only [hiff]

lemma isPPNext_fix (st : Loop4St) (h : st.f0 = 1 ∨ st.f3 < st.f2) :
    ∀ m, isPPNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : isPPNext st = st := by
      unfold isPPNext
      rcases h with h1 | h2
      · simp [h1]
      · split_ifs <;> simp_all
    rw [hst, ih]

lemma isPPNext_bounds (n : ℕ) (i : ℕ) :
    let st := isPPNext^[i] ⟨0, n, 2, n.size⟩
    st.f0 ≤ 1 ∧ st.f1 = n ∧ st.f2 ≤ n.size + 2 ∧ st.f3 = n.size := by
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : isPPNext^[i] ⟨0, n, 2, n.size⟩ with ⟨a, b, c, d⟩
    rw [hp] at ih
    unfold isPPNext; dsimp only
    split_ifs <;> (dsimp only at ih ⊢; refine ⟨by omega, ih.2.1, by omega, ih.2.2.2⟩)

lemma isPerfectPowerFn_spec (n : ℕ) :
    isPerfectPowerFn (encNat n) = encNat (if isPerfectPowerRef n then 1 else 0) := by
  unfold isPerfectPowerFn
  dsimp only
  rw [natSizeFn_spec]
  let st0 : Loop4St := ⟨0, n, 2, n.size⟩
  have hprep : encNat 0 ++ encNat n ++ encNat 2 ++ encNat n.size = encLoop4 st0 := rfl
  rw [hprep]
  let k := if n.size < 2 then 0 else n.size - 1
  have hdone : (isPPNext^[k] st0).f0 = (if isPerfectPowerRef n then 1 else 0) ∧
      ((isPPNext^[k] st0).f0 = 1 ∨ n.size < (isPPNext^[k] st0).f2) := by
    by_cases hlt : n.size < 2
    · have hk0 : k = 0 := if_pos hlt
      rw [hk0]
      refine ⟨?_, Or.inr hlt⟩
      have hpp : isPerfectPowerRef n = false := by
        unfold isPerfectPowerRef
        rw [Bool.eq_false_iff]
        intro h
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨b, hb1, hb2, _⟩; omega
      simp [st0, hpp]
    · have hk1 : k = n.size - 1 := if_neg hlt
      have hiter := isPPNext_iter n n.size (n.size - 1) 2 k (by omega) (by omega)
      refine ⟨?_, hiter.2⟩
      rw [hiter.1]
      have hiff : (∃ b, 2 ≤ b ∧ b ≤ n.size ∧ hasPowInRangeRef n b (n.size + 2) 1 n = true) ↔
          isPerfectPowerRef n = true := by
        unfold isPerfectPowerRef
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨b, h1, h2, h3⟩; exact ⟨b, by omega, h1, h3⟩
        · rintro ⟨b, h1, h2, h3⟩; exact ⟨b, h2, by omega, h3⟩
      by_cases hp : isPerfectPowerRef n = true
      · rw [if_pos (hiff.mpr hp), hp, if_pos rfl]
      · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]
  have hfix : ∀ j, k ≤ j → isPPNext^[j] st0 = isPPNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    have h3 : (isPPNext^[k] st0).f3 = n.size := (isPPNext_bounds n k).2.2.2
    exact isPPNext_fix _ (by rcases hdone.2 with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)) (j - k)
  have hlen : ∀ i ≤ (Polynomial.X + Polynomial.C 4).eval (encLoop4 st0).length,
      (encLoop4 (isPPNext^[i] st0)).length ≤
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval (encLoop4 st0).length := by
    intro i _
    have hb := isPPNext_bounds n i
    dsimp only at hb
    have h1 : (isPPNext^[i] st0).f0.size ≤ 1 := by
      have : (1 : ℕ).size = 1 := by decide
      exact (Nat.size_le_size hb.1).trans this.le
    have h2 : (isPPNext^[i] st0).f1.size = n.size := by rw [hb.2.1]
    have h3 : (isPPNext^[i] st0).f2.size ≤ n.size + 2 := (Nat.size_le_size hb.2.2.1).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
    have h4 : (isPPNext^[i] st0).f3.size = n.size.size := by rw [hb.2.2.2]
    have hlen0 : (encLoop4 st0).length = 2 * (Nat.size 0) + 2 + (2 * n.size + 2) +
        (2 * (Nat.size 2) + 2) + (2 * n.size.size + 2) := by
      simp [encLoop4, st0, encNat_length]; ring
    rw [hlen0]
    simp only [encLoop4, List.length_append, encNat_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encLoop4 (Polynomial.X + Polynomial.C 4)
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
    isPP_Step isPPNext isPPNext_step_enc st0 k
    (by simp only [k, encLoop4, st0, List.length_append, encNat_length,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; split_ifs <;> omega)
    hfix hlen
  rw [hrun]
  have hf0_out : fieldN 0 (encLoop4 (isPPNext^[k] st0)) = encNat (isPPNext^[k] st0).f0 := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  rw [hf0_out, hdone.1]

-- Section 4: `aksBFn`, `aksRMaxFn`, `orderGtFn`, `findRFn`, `hasSmallDivisorFn`

def aksBRef (s : ℕ) : ℕ := (2 * s + 1) ^ 2
def aksRMaxRef (s : ℕ) : ℕ := s * aksBRef s * (aksBRef s + 1) / 2 + 3

def aksBFn (s : List Bool) : List Bool :=
  let u := binAddFn (binDoubleFn s ++ encNat 1)
  binMulFn (u ++ u)

lemma inP_aksBFn (L : PolyLib) : L.InP aksBFn := by
  have hu := L.inP_comp (L.inP_append (inP_binDoubleFn L) (L.inP_const (encNat 1))) (inP_binAddFn L)
  have hres := L.inP_comp (L.inP_append hu hu) (inP_binMulFn L)

  exact L.of_eq hres (fun _ => rfl)
lemma aksBFn_spec (s : ℕ) : aksBFn (encNat s) = encNat (aksBRef s) := by
  unfold aksBFn aksBRef
  dsimp only
  rw [binDoubleFn_spec, binAddFn_spec, binMulFn_spec]
  have hbit : Nat.bit false s = 2 * s := by simp [Nat.bit_false]
  rw [hbit, sq]

def aksRMaxFn (s : List Bool) : List Bool :=
  let B := aksBFn s
  let B1 := binAddFn (B ++ encNat 1)
  let prod := binMulFn (binMulFn (s ++ B) ++ B1)
  binAddFn (binDiv2Fn prod ++ encNat 3)

lemma inP_aksRMaxFn (L : PolyLib) : L.InP aksRMaxFn := by
  have hB := inP_aksBFn L
  have hB1 := L.inP_comp (L.inP_append hB (L.inP_const (encNat 1))) (inP_binAddFn L)
  have hprod := L.inP_comp (L.inP_append (L.inP_comp (L.inP_append L.inP_id hB) (inP_binMulFn L)) hB1)
    (inP_binMulFn L)
  have hres := L.inP_comp (L.inP_append (L.inP_comp hprod (inP_binDiv2Fn L)) (L.inP_const (encNat 3)))
    (inP_binAddFn L)

  exact L.of_eq hres (fun _ => rfl)
lemma aksRMaxFn_spec (s : ℕ) : aksRMaxFn (encNat s) = encNat (aksRMaxRef s) := by
  unfold aksRMaxFn aksRMaxRef
  dsimp only
  rw [aksBFn_spec, binAddFn_spec, binMulFn_spec, binMulFn_spec, binDiv2Fn_spec, binAddFn_spec]

def orderGtLoopRef (r m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, cur =>
    let nxt := (cur * m) % r
    decide (nxt ≠ 1) && orderGtLoopRef r m k nxt

def orderGtRef (n B r : ℕ) : Bool :=
  orderGtLoopRef r (n % r) B (1 % r)

-- State for orderGt: (ok, n, r, m, cur, remK) — `n` is carried so `p.length ≥ 2 * n.size + 2`!
def orderGtStep (s : List Bool) : List Bool :=
  let ok := fieldN 0 s
  let n := fieldN 1 s
  let r := fieldN 2 s
  let m := fieldN 3 s
  let cur := fieldN 4 s
  let remK := fieldN 5 s
  if ok = encNat 0 then s
  else if remK = encNat 0 then s
  else
    let nxt := binModFn (binMulFn (cur ++ m) ++ r)
    let remK' := binSubFn (remK ++ encNat 1)
    if nxt = encNat 1 then
      encNat 0 ++ n ++ r ++ m ++ nxt ++ encNat 0
    else
      encNat 1 ++ n ++ r ++ m ++ nxt ++ remK'

lemma inP_orderGtStep (L : PolyLib) : L.InP orderGtStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hf4 := inP_fieldN L 4
  have hf5 := inP_fieldN L 5
  have hnxt := L.inP_comp (L.inP_append (L.inP_comp (L.inP_append hf4 hf3) (inP_binMulFn L)) hf2)
    (inP_binModFn L)
  have hrem' := L.inP_comp (L.inP_append hf5 (L.inP_const (encNat 1))) (inP_binSubFn L)
  have hfail := L.inP_append
    (L.inP_append (L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 0)) hf1) hf2) hf3) hnxt)
    (L.inP_const (encNat 0))
  have hcont := L.inP_append
    (L.inP_append (L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 1)) hf1) hf2) hf3) hnxt)
    hrem'
  have hres := L.inP_ite_eq (encNat 0) hf0 L.inP_id
    (L.inP_ite_eq (encNat 0) hf5 L.inP_id
      (L.inP_ite_eq (encNat 1) hnxt hfail hcont))

  exact L.of_eq hres (fun _ => rfl)
def orderGtFn (s : List Bool) : List Bool :=
  let n := fieldN 0 s
  let r := fieldN 1 s
  let m := binModFn (n ++ r)
  let cur0 := binModFn (encNat 1 ++ r)
  let B := aksBFn (natSizeFn n)
  let p := encNat 1 ++ n ++ r ++ m ++ cur0 ++ B
  fieldN 0 (iterCapped orderGtStep
    ((Polynomial.X * Polynomial.X + Polynomial.C 4).eval p.length)
    ((Polynomial.C 6 * Polynomial.X + Polynomial.C 30).eval p.length) p)

lemma inP_orderGtFn (L : PolyLib) : L.InP orderGtFn := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hm := L.inP_comp (L.inP_append hf0 hf1) (inP_binModFn L)
  have hcur0 := L.inP_comp (L.inP_append (L.inP_const (encNat 1)) hf1) (inP_binModFn L)
  have hB := L.inP_comp (L.inP_comp hf0 (inP_natSizeFn L)) (inP_aksBFn L)
  have hprep := L.inP_append
    (L.inP_append (L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 1)) hf0) hf1) hm) hcur0) hB
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly (Polynomial.X * Polynomial.X + Polynomial.C 4)
        (Polynomial.C 6 * Polynomial.X + Polynomial.C 30) (inP_orderGtStep L)))
    (inP_fieldN L 0)

  exact L.of_eq hres (fun _ => rfl)
structure OrdSt where
  ok : ℕ
  n : ℕ
  r : ℕ
  m : ℕ
  cur : ℕ
  remK : ℕ

def encOrdSt (st : OrdSt) : List Bool :=
  encNat st.ok ++ encNat st.n ++ encNat st.r ++ encNat st.m ++ encNat st.cur ++ encNat st.remK

def ordNext (st : OrdSt) : OrdSt :=
  if st.ok = 0 then st
  else if st.remK = 0 then st
  else
    let nxt := (st.cur * st.m) % st.r
    if nxt = 1 then ⟨0, st.n, st.r, st.m, nxt, 0⟩
    else ⟨1, st.n, st.r, st.m, nxt, st.remK - 1⟩

lemma ordNext_step_enc (st : OrdSt) : orderGtStep (encOrdSt st) = encOrdSt (ordNext st) := by
  rcases st with ⟨ok, n, r, m, cur, remK⟩
  have hf0 : fieldN 0 (encOrdSt ⟨ok, n, r, m, cur, remK⟩) = encNat ok := by
    simp [encOrdSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encOrdSt ⟨ok, n, r, m, cur, remK⟩) = encNat n := by
    simp [encOrdSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encOrdSt ⟨ok, n, r, m, cur, remK⟩) = encNat r := by
    simp [encOrdSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encOrdSt ⟨ok, n, r, m, cur, remK⟩) = encNat m := by
    simp [encOrdSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf4 : fieldN 4 (encOrdSt ⟨ok, n, r, m, cur, remK⟩) = encNat cur := by
    simp [encOrdSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf5 : fieldN 5 (encOrdSt ⟨ok, n, r, m, cur, remK⟩) = encNat remK := by
    simp [encOrdSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  unfold orderGtStep ordNext
  dsimp only
  rw [hf0, hf1, hf2, hf3, hf4, hf5]
  simp only [encNat_eq_iff, binMulFn_spec, binModFn_spec, binSubFn_spec]
  split_ifs <;> simp [encOrdSt]

lemma ordNext_fix (st : OrdSt) (h : st.remK = 0) : ∀ j, ordNext^[j] st = st := by
  intro j; induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have : ordNext st = st := by unfold ordNext; split_ifs <;> simp_all
    rw [this, ih]

lemma ordNext_iter (n r m : ℕ) :
    ∀ k cur j, k ≤ j →
      (ordNext^[j] ⟨1, n, r, m, cur, k⟩).ok = (if orderGtLoopRef r m k cur then 1 else 0) ∧
      (ordNext^[j] ⟨1, n, r, m, cur, k⟩).remK = 0 := by
  intro k
  induction k with
  | zero =>
    intro cur j _
    rw [ordNext_fix ⟨1, n, r, m, cur, 0⟩ rfl j]
    simp [orderGtLoopRef]
  | succ k ih =>
    intro cur j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      unfold orderGtLoopRef
      by_cases h1 : (cur * m) % r = 1
      · have hst : ordNext ⟨1, n, r, m, cur, k + 1⟩ = ⟨0, n, r, m, (cur * m) % r, 0⟩ := by
          unfold ordNext; simp [h1]
        rw [hst, ordNext_fix ⟨0, n, r, m, (cur * m) % r, 0⟩ rfl j]
        simp [h1]
      · have hst : ordNext ⟨1, n, r, m, cur, k + 1⟩ = ⟨1, n, r, m, (cur * m) % r, k⟩ := by
          unfold ordNext; simp [h1]
        rw [hst]
        have hrec := ih ((cur * m) % r) j (by omega)
        simp [h1, hrec]

lemma ordNext_bounds (n r : ℕ) (hr : 0 < r) (i : ℕ) :
    let st := ordNext^[i] ⟨1, n, r, n % r, 1 % r, aksBRef n.size⟩
    st.ok ≤ 1 ∧ st.n = n ∧ st.r = r ∧ st.m ≤ r ∧ st.cur ≤ r ∧ st.remK ≤ aksBRef n.size := by
  induction i with
  | zero =>
    exact ⟨le_rfl, rfl, rfl, (Nat.mod_lt n hr).le, (Nat.mod_lt 1 hr).le, le_rfl⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : ordNext^[i] ⟨1, n, r, n % r, 1 % r, aksBRef n.size⟩ with ⟨ok, nn, rr, mm, cc, rk⟩
    rw [hp] at ih
    unfold ordNext; dsimp only at ih ⊢
    split_ifs <;> dsimp only
    · exact ih
    · exact ih
    · refine ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, by omega⟩
      rw [ih.2.2.1]; exact (Nat.mod_lt _ hr).le
    · refine ⟨le_rfl, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, by omega⟩
      rw [ih.2.2.1]; exact (Nat.mod_lt _ hr).le

lemma orderGtFn_spec (n r : ℕ) (hr : 0 < r) :
    orderGtFn (encNat n ++ encNat r) = encNat (if orderGtRef n (aksBRef n.size) r then 1 else 0) := by
  unfold orderGtFn orderGtRef
  have hf0 : fieldN 0 (encNat n ++ encNat r) = encNat n := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encNat n ++ encNat r) = encNat r := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  dsimp only
  rw [hf0, hf1, binModFn_spec, binModFn_spec, natSizeFn_spec, aksBFn_spec]
  let st0 : OrdSt := ⟨1, n, r, n % r, 1 % r, aksBRef n.size⟩
  have hprep : encNat 1 ++ encNat n ++ encNat r ++ encNat (n % r) ++ encNat (1 % r) ++
      encNat (aksBRef n.size) = encOrdSt st0 := rfl
  rw [hprep]
  let k := aksBRef n.size
  have hdone := ordNext_iter n r (n % r) k (1 % r) k le_rfl
  have hfix : ∀ j, k ≤ j → ordNext^[j] st0 = ordNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact ordNext_fix _ hdone.2 (j - k)
  have hk_le : k ≤ (Polynomial.X * Polynomial.X + Polynomial.C 4).eval (encOrdSt st0).length := by
    have hlen_n : 2 * n.size + 1 ≤ (encOrdSt st0).length := by
      simp only [encOrdSt, st0, List.length_append, encNat_length]; omega
    simp only [k, aksBRef, sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    nlinarith
  have hlen : ∀ i ≤ (Polynomial.X * Polynomial.X + Polynomial.C 4).eval (encOrdSt st0).length,
      (encOrdSt (ordNext^[i] st0)).length ≤
        (Polynomial.C 6 * Polynomial.X + Polynomial.C 30).eval (encOrdSt st0).length := by
    intro i _
    have hb := ordNext_bounds n r hr i
    dsimp only at hb
    have h1 : (ordNext^[i] st0).ok.size ≤ 1 := by
      have : (1 : ℕ).size = 1 := by decide
      exact (Nat.size_le_size hb.1).trans this.le
    have h2 : (ordNext^[i] st0).n.size = n.size := by rw [hb.2.1]
    have h3 : (ordNext^[i] st0).r.size = r.size := by rw [hb.2.2.1]
    have h4 : (ordNext^[i] st0).m.size ≤ r.size := Nat.size_le_size hb.2.2.2.1
    have h5 : (ordNext^[i] st0).cur.size ≤ r.size := Nat.size_le_size hb.2.2.2.2.1
    have h6 : (ordNext^[i] st0).remK.size ≤ (aksBRef n.size).size := Nat.size_le_size hb.2.2.2.2.2
    have hlen0 : (encOrdSt st0).length = 2 * (Nat.size 1) + 2 + (2 * n.size + 2) + (2 * r.size + 2) +
        (2 * (n % r).size + 2) + (2 * (1 % r).size + 2) + (2 * (aksBRef n.size).size + 2) := by
      simp [encOrdSt, st0, encNat_length]; ring
    rw [hlen0]
    simp only [encOrdSt, List.length_append, encNat_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encOrdSt (Polynomial.X * Polynomial.X + Polynomial.C 4)
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 30)
    orderGtStep ordNext ordNext_step_enc st0 k hk_le hfix hlen
  rw [hrun]
  have hf0_out : fieldN 0 (encOrdSt (ordNext^[k] st0)) = encNat (ordNext^[k] st0).ok := by
    simp [encOrdSt, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  rw [hf0_out, hdone.1]

-- `findRFn`: search `r = 2, ..., aksRMaxRef n.size`
-- State: (foundR, n, curR, RMax)
def findRRef (n : ℕ) : ℕ :=
  ((List.range ((aksRMaxRef n.size) + 1)).filter
    (fun r => decide (2 ≤ r) && orderGtRef n (aksBRef n.size) r)).headD 0

def polyRMaxBound : Polynomial ℕ :=
  Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.C 10

lemma aksRMaxRef_le_polyRMaxBound (s L : ℕ) (h : 2 * s + 1 ≤ L) :
    aksRMaxRef s + 2 ≤ polyRMaxBound.eval L := by
  unfold aksRMaxRef aksBRef polyRMaxBound
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hB : (2 * s + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left h 2
  have hs : s ≤ L := by omega
  have h1 : s * (2 * s + 1) ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul hs hB
  have h2 : s * (2 * s + 1) ^ 2 * ((2 * s + 1) ^ 2 + 1) ≤ (L * L ^ 2) * (L ^ 2 + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have h3 : (L * L ^ 2) * (L ^ 2 + 1) = L ^ 5 + L ^ 3 := by ring
  have hdiv : s * (2 * s + 1) ^ 2 * ((2 * s + 1) ^ 2 + 1) / 2 ≤
      s * (2 * s + 1) ^ 2 * ((2 * s + 1) ^ 2 + 1) := Nat.div_le_self _ _
  omega

def findRStep (s : List Bool) : List Bool :=
  let foundR := fieldN 0 s
  let n := fieldN 1 s
  let curR := fieldN 2 s
  let rMax := fieldN 3 s
  if foundR = encNat 0 then
    if binLtFn (rMax ++ curR) = encNat 1 then s
    else if orderGtFn (n ++ curR) = encNat 1 then
      curR ++ n ++ curR ++ rMax
    else
      encNat 0 ++ n ++ binAddFn (curR ++ encNat 1) ++ rMax
  else s

lemma inP_findRStep (L : PolyLib) : L.InP findRStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hres := L.inP_ite_eq (encNat 0) hf0
    (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hf3 hf2) (inP_binLtFn L)) L.inP_id
      (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hf1 hf2) (inP_orderGtFn L))
        (L.inP_append (L.inP_append (L.inP_append hf2 hf1) hf2) hf3)
        (L.inP_append
          (L.inP_append
            (L.inP_append (L.inP_const (encNat 0)) hf1)
            (L.inP_comp (L.inP_append hf2 (L.inP_const (encNat 1))) (inP_binAddFn L)))
          hf3)))
    L.inP_id

  exact L.of_eq hres (fun _ => rfl)
def findRFn (s : List Bool) : List Bool :=
  let p := encNat 0 ++ s ++ encNat 2 ++ aksRMaxFn (natSizeFn s)
  fieldN 0 (iterCapped findRStep (polyRMaxBound.eval p.length)
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval p.length) p)

lemma inP_findRFn (L : PolyLib) : L.InP findRFn := by
  have hprep := L.inP_append
    (L.inP_append (L.inP_append (L.inP_const (encNat 0)) L.inP_id) (L.inP_const (encNat 2)))
    (L.inP_comp (inP_natSizeFn L) (inP_aksRMaxFn L))
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly polyRMaxBound (Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
        (inP_findRStep L)))
    (inP_fieldN L 0)

  exact L.of_eq hres (fun _ => rfl)
def findRNext (st : Loop4St) : Loop4St :=
  if st.f0 = 0 then
    if st.f3 < st.f2 then st
    else if orderGtRef st.f1 (aksBRef st.f1.size) st.f2 then ⟨st.f2, st.f1, st.f2, st.f3⟩
    else ⟨0, st.f1, st.f2 + 1, st.f3⟩
  else st

lemma findRNext_step_enc (st : Loop4St) (hpos : 0 < st.f2) :
    findRStep (encLoop4 st) = encLoop4 (findRNext st) := by
  rcases st with ⟨a, b, c, d⟩
  have hf0 : fieldN 0 (encLoop4 ⟨a, b, c, d⟩) = encNat a := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encLoop4 ⟨a, b, c, d⟩) = encNat b := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encLoop4 ⟨a, b, c, d⟩) = encNat c := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encLoop4 ⟨a, b, c, d⟩) = encNat d := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  unfold findRStep findRNext
  dsimp only at hpos ⊢
  rw [hf0, hf1, hf2, hf3]
  simp only [encNat_eq_iff, binLtFn_spec, orderGtFn_spec b c hpos, binAddFn_spec]
  split_ifs <;> simp [encLoop4] at * <;> omega

lemma findRNext_bounds (n : ℕ) (i : ℕ) :
    let st := findRNext^[i] ⟨0, n, 2, aksRMaxRef n.size⟩
    st.f0 ≤ aksRMaxRef n.size ∧ st.f1 = n ∧ 2 ≤ st.f2 ∧ st.f2 ≤ (aksRMaxRef n.size) + 1 ∧
      st.f3 = aksRMaxRef n.size := by
  induction i with
  | zero =>
    have h3 : 3 ≤ aksRMaxRef n.size := by unfold aksRMaxRef; omega
    simp; omega
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : findRNext^[i] ⟨0, n, 2, aksRMaxRef n.size⟩ with ⟨a, b, c, d⟩
    rw [hp] at ih
    unfold findRNext; dsimp only
    split_ifs <;> (dsimp only at ih ⊢; refine ⟨by omega, ih.2.1, by omega, by omega, ih.2.2.2.2⟩)

lemma list_range_from_filter (n : ℕ) (p : ℕ → Bool) :
    ∀ rem a, a + rem = n + 1 →
      ((List.range (n + 1)).filter (fun r => decide (a ≤ r) && p r)).headD 0 =
        if rem = 0 then 0
        else if p a then a
        else ((List.range (n + 1)).filter (fun r => decide (a + 1 ≤ r) && p r)).headD 0 := by
  intro rem a hsum
  cases rem with
  | zero =>
    have hgt : n < a := by omega
    have hemp : (List.range (n + 1)).filter (fun r => decide (a ≤ r) && p r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_range] at hx
      simp [show ¬ a ≤ x by omega]
    simp [hemp]
  | succ rem =>
    have hle : a ≤ n := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsplit : List.range (n + 1) = List.range a ++ a :: (List.range (n + 1 - (a + 1))).map (a + 1 + ·) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      rw [List.getElem_range]
      by_cases hi : i < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        by_cases hia : i = a
        · subst hia; simp
        · obtain ⟨k, hk⟩ : ∃ k, i - a = k + 1 := ⟨i - a - 1, by omega⟩
          simp only [hk, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
    have hpre : (List.range a).filter (fun r => decide (a ≤ r) && p r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; rw [List.mem_range] at hx
      simp [show ¬ a ≤ x by omega]
    have hpre1 : (List.range (a + 1)).filter (fun r => decide (a + 1 ≤ r) && p r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; rw [List.mem_range] at hx
      simp [show ¬ a + 1 ≤ x by omega]
    have htail_eq :
        ((List.range (n + 1 - (a + 1))).map (a + 1 + ·)).filter (fun r => decide (a ≤ r) && p r) =
        ((List.range (n + 1 - (a + 1))).map (a + 1 + ·)).filter (fun r => decide (a + 1 ≤ r) && p r) := by
      refine List.filter_congr fun x hx => ?_
      rw [List.mem_map] at hx
      rcases hx with ⟨y, _, rfl⟩
      simp [show a ≤ a + 1 + y by omega, show a + 1 ≤ a + 1 + y by omega]
    have hsplit1 : List.range (n + 1) = List.range (a + 1) ++ (List.range (n + 1 - (a + 1))).map (a + 1 + ·) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      rw [List.getElem_range]
      by_cases hi : i < a + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]
        omega
    have hfilt1 : (List.range (n + 1)).filter (fun r => decide (a + 1 ≤ r) && p r) =
        ((List.range (n + 1 - (a + 1))).map (a + 1 + ·)).filter (fun r => decide (a + 1 ≤ r) && p r) := by
      rw [hsplit1, List.filter_append, hpre1, List.nil_append]
    conv_lhs => rw [hsplit, List.filter_append, hpre, List.nil_append, List.filter_cons]
    simp only [le_refl, decide_true, Bool.true_and]
    cases hpa : p a with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [htail_eq, ← hfilt1]

lemma findRNext_iter (n rMax : ℕ) :
    ∀ rem a j, 2 ≤ a → a + rem = rMax + 1 → rem ≤ j →
      (findRNext^[j] ⟨0, n, a, rMax⟩).f0 =
        ((List.range (rMax + 1)).filter
          (fun r => decide (a ≤ r) && orderGtRef n (aksBRef n.size) r)).headD 0 ∧
      ((findRNext^[j] ⟨0, n, a, rMax⟩).f0 ≠ 0 ∨ rMax < (findRNext^[j] ⟨0, n, a, rMax⟩).f2) := by
  intro rem
  induction rem with
  | zero =>
    intro a j ha hsum _
    have hgt : rMax < a := by omega
    have hfix : ∀ m, findRNext^[m] ⟨0, n, a, rMax⟩ = ⟨0, n, a, rMax⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply]
        have : findRNext ⟨0, n, a, rMax⟩ = ⟨0, n, a, rMax⟩ := by unfold findRNext; simp [hgt]
        rw [this, ih]
    rw [hfix]
    have hfilt := list_range_from_filter rMax (orderGtRef n (aksBRef n.size)) 0 a hsum
    simp only [↓reduceIte] at hfilt
    exact ⟨hfilt.symm, Or.inr hgt⟩
  | succ rem ih =>
    intro a j ha hsum hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      have hle : ¬ rMax < a := by omega
      have hfilt := list_range_from_filter rMax (orderGtRef n (aksBRef n.size)) (rem + 1) a hsum
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hfilt
      cases hord : orderGtRef n (aksBRef n.size) a with
      | true =>
        have h1 : findRNext ⟨0, n, a, rMax⟩ = ⟨a, n, a, rMax⟩ := by
          unfold findRNext; simp [hle, hord]
        have ha0 : a ≠ 0 := by omega
        have hfix : ∀ m, findRNext^[m] ⟨a, n, a, rMax⟩ = ⟨a, n, a, rMax⟩ := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply]
            have : findRNext ⟨a, n, a, rMax⟩ = ⟨a, n, a, rMax⟩ := by unfold findRNext; simp [ha0]
            rw [this, ihm]
        rw [h1, hfix, hfilt]
        simp [hord, ha0]
      | false =>
        have h1 : findRNext ⟨0, n, a, rMax⟩ = ⟨0, n, a + 1, rMax⟩ := by
          unfold findRNext; simp [hle, hord]
        rw [h1, hfilt]
        simp only [hord, Bool.false_eq_true, ↓reduceIte]
        exact ih (a + 1) j (by omega) (by omega) (by omega)

lemma findRNext_fix (st : Loop4St) (h : st.f0 ≠ 0 ∨ st.f3 < st.f2) :
    ∀ m, findRNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : findRNext st = st := by
      unfold findRNext
      rcases h with h1 | h2
      · simp [h1]
      · split_ifs <;> simp_all
    rw [hst, ih]

lemma findRFn_spec (n : ℕ) : findRFn (encNat n) = encNat (findRRef n) := by
  unfold findRFn findRRef
  dsimp only
  rw [natSizeFn_spec, aksRMaxFn_spec]
  let st0 : Loop4St := ⟨0, n, 2, aksRMaxRef n.size⟩
  have hprep : encNat 0 ++ encNat n ++ encNat 2 ++ encNat (aksRMaxRef n.size) = encLoop4 st0 := rfl
  rw [hprep]
  have hrMax3 : 3 ≤ aksRMaxRef n.size := by unfold aksRMaxRef; omega
  let k := aksRMaxRef n.size - 1
  have hdone : (findRNext^[k] st0).f0 = ((List.range ((aksRMaxRef n.size) + 1)).filter (fun r => decide (2 ≤ r) && orderGtRef n (aksBRef n.size) r)).headD 0 ∧ ((findRNext^[k] st0).f0 ≠ 0 ∨ aksRMaxRef n.size < (findRNext^[k] st0).f2) := findRNext_iter n (aksRMaxRef n.size) k 2 k le_rfl (by omega) le_rfl
  have hfix : ∀ j, k ≤ j → findRNext^[j] st0 = findRNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    have h3 : (findRNext^[k] st0).f3 = aksRMaxRef n.size := (findRNext_bounds n k).2.2.2.2
    exact findRNext_fix _ (by rcases hdone.2 with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)) (j - k)
  have hk_le : k ≤ polyRMaxBound.eval (encLoop4 st0).length := by
    have h1 := aksRMaxRef_le_polyRMaxBound n.size (encLoop4 st0).length
      (by simp [encLoop4, st0, encNat_length]; omega)
    omega
  have hiter : ∀ i, findRStep^[i] (encLoop4 st0) = encLoop4 (findRNext^[i] st0) := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hb : 2 ≤ (findRNext^[i] st0).f2 := (findRNext_bounds n i).2.2.1
      exact findRNext_step_enc _ (by omega)
  have hlen : ∀ i ≤ polyRMaxBound.eval (encLoop4 st0).length,
      (findRStep^[i] (encLoop4 st0)).length ≤
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval (encLoop4 st0).length := by
    intro i _
    rw [hiter i]
    have hb := findRNext_bounds n i
    dsimp only at hb
    have h1 : (findRNext^[i] st0).f0.size ≤ (aksRMaxRef n.size).size := Nat.size_le_size hb.1
    have h2 : (findRNext^[i] st0).f1.size = n.size := by rw [hb.2.1]
    have h3 : (findRNext^[i] st0).f2.size ≤ (aksRMaxRef n.size).size + 1 := by
      apply (Nat.size_le_size hb.2.2.2.1).trans
      apply Nat.size_le.mpr
      have := Nat.lt_size_self (aksRMaxRef n.size)
      have hpow : 2 ^ ((aksRMaxRef n.size).size + 1) = 2 * 2 ^ (aksRMaxRef n.size).size := by rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ (aksRMaxRef n.size).size := Nat.one_le_pow _ _ (by decide)
      omega
    have h4 : (findRNext^[i] st0).f3.size = (aksRMaxRef n.size).size := by rw [hb.2.2.2.2]
    have hlen0 : (encLoop4 st0).length = 2 * (Nat.size 0) + 2 + (2 * n.size + 2) +
        (2 * (Nat.size 2) + 2) + (2 * (aksRMaxRef n.size).size + 2) := by
      simp [encLoop4, st0, encNat_length]; ring
    rw [hlen0]
    simp only [encLoop4, List.length_append, encNat_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  rw [iterCapped_eq_iterate hlen, hiter, hfix _ hk_le]
  have hf0_out : fieldN 0 (encLoop4 (findRNext^[k] st0)) = encNat (findRNext^[k] st0).f0 := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  rw [hf0_out, hdone.1]

-- `hasSmallDivisorFn`: check `∃ d ∈ [2, bound], d ∣ n` (for `bound ≤ aksRMaxRef n.size`)
def hasSmallDivisorRef (n bound : ℕ) : Bool :=
  (List.range (bound + 1)).any (fun d => decide (2 ≤ d ∧ d ∣ n))

-- State: (found, n, d, bound)
def smallDivStep (s : List Bool) : List Bool :=
  let found := fieldN 0 s
  let n := fieldN 1 s
  let d := fieldN 2 s
  let bound := fieldN 3 s
  if found = encNat 1 then s
  else if binLtFn (bound ++ d) = encNat 1 then s
  else if binModFn (n ++ d) = encNat 0 then
    encNat 1 ++ n ++ d ++ bound
  else
    encNat 0 ++ n ++ binAddFn (d ++ encNat 1) ++ bound

lemma inP_smallDivStep (L : PolyLib) : L.InP smallDivStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hf2 := inP_fieldN L 2
  have hf3 := inP_fieldN L 3
  have hres := L.inP_ite_eq (encNat 1) hf0 L.inP_id
    (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hf3 hf2) (inP_binLtFn L)) L.inP_id
      (L.inP_ite_eq (encNat 0) (L.inP_comp (L.inP_append hf1 hf2) (inP_binModFn L))
        (L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 1)) hf1) hf2) hf3)
        (L.inP_append
          (L.inP_append
            (L.inP_append (L.inP_const (encNat 0)) hf1)
            (L.inP_comp (L.inP_append hf2 (L.inP_const (encNat 1))) (inP_binAddFn L)))
          hf3)))

  exact L.of_eq hres (fun _ => rfl)
def hasSmallDivisorFn (s : List Bool) : List Bool :=
  let p := encNat 0 ++ fieldN 0 s ++ encNat 2 ++ fieldN 1 s
  fieldN 0 (iterCapped smallDivStep (polyRMaxBound.eval p.length)
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval p.length) p)

lemma inP_hasSmallDivisorFn (L : PolyLib) : L.InP hasSmallDivisorFn := by
  have hprep := L.inP_append
    (L.inP_append (L.inP_append (L.inP_const (encNat 0)) (inP_fieldN L 0)) (L.inP_const (encNat 2)))
    (inP_fieldN L 1)
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly polyRMaxBound (Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
        (inP_smallDivStep L)))
    (inP_fieldN L 0)

  exact L.of_eq hres (fun _ => rfl)
def smallDivNext (st : Loop4St) : Loop4St :=
  if st.f0 = 1 then st
  else if st.f3 < st.f2 then st
  else if st.f1 % st.f2 = 0 then ⟨1, st.f1, st.f2, st.f3⟩
  else ⟨0, st.f1, st.f2 + 1, st.f3⟩

lemma smallDivNext_step_enc (st : Loop4St) :
    smallDivStep (encLoop4 st) = encLoop4 (smallDivNext st) := by
  rcases st with ⟨a, b, c, d⟩
  have hf0 : fieldN 0 (encLoop4 ⟨a, b, c, d⟩) = encNat a := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encLoop4 ⟨a, b, c, d⟩) = encNat b := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encLoop4 ⟨a, b, c, d⟩) = encNat c := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encLoop4 ⟨a, b, c, d⟩) = encNat d := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  unfold smallDivStep smallDivNext
  dsimp only
  rw [hf0, hf1, hf2, hf3]
  simp only [encNat_eq_iff, binLtFn_spec, binModFn_spec, binAddFn_spec]
  split_ifs <;> simp [encLoop4] at * <;> omega

lemma smallDivNext_iter (n bound : ℕ) :
    ∀ rem d j, d + rem = bound + 1 → rem ≤ j →
      (smallDivNext^[j] ⟨0, n, d, bound⟩).f0 =
        (if ∃ k, d ≤ k ∧ k ≤ bound ∧ k ∣ n then 1 else 0) ∧
      ((smallDivNext^[j] ⟨0, n, d, bound⟩).f0 = 1 ∨ bound < (smallDivNext^[j] ⟨0, n, d, bound⟩).f2) := by
  intro rem
  induction rem with
  | zero =>
    intro d j hsum _
    have hgt : bound < d := by omega
    have hfix : ∀ m, smallDivNext^[m] ⟨0, n, d, bound⟩ = ⟨0, n, d, bound⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply]
        have : smallDivNext ⟨0, n, d, bound⟩ = ⟨0, n, d, bound⟩ := by unfold smallDivNext; simp [hgt]
        rw [this, ih]
    rw [hfix]
    refine ⟨?_, Or.inr hgt⟩
    have hno : ¬ ∃ k, d ≤ k ∧ k ≤ bound ∧ k ∣ n := by rintro ⟨k, h1, h2, _⟩; omega
    simp [hno]
  | succ rem ih =>
    intro d j hsum hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      have hle : ¬ bound < d := by omega
      by_cases hdvd : d ∣ n
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have h1 : smallDivNext ⟨0, n, d, bound⟩ = ⟨1, n, d, bound⟩ := by
          unfold smallDivNext; simp [hle, hmod]
        have hfix : ∀ m, smallDivNext^[m] ⟨1, n, d, bound⟩ = ⟨1, n, d, bound⟩ := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            have hst : smallDivNext ⟨1, n, d, bound⟩ = ⟨1, n, d, bound⟩ := by unfold smallDivNext; simp
            rw [Function.iterate_succ_apply, hst]; exact ihm
        rw [h1, hfix]
        refine ⟨?_, Or.inl rfl⟩
        have hex : ∃ k, d ≤ k ∧ k ≤ bound ∧ k ∣ n := ⟨d, le_rfl, by omega, hdvd⟩
        simp [hex]
      · have hmod : n % d ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have h1 : smallDivNext ⟨0, n, d, bound⟩ = ⟨0, n, d + 1, bound⟩ := by
          unfold smallDivNext; simp [hle, hmod]
        rw [h1]
        have hrec := ih (d + 1) j (by omega) (by omega)
        refine ⟨?_, hrec.2⟩
        rw [hrec.1]
        have hiff : (∃ k, d + 1 ≤ k ∧ k ≤ bound ∧ k ∣ n) ↔ (∃ k, d ≤ k ∧ k ≤ bound ∧ k ∣ n) := by
          constructor
          · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, by omega, hk2, hk3⟩
          · rintro ⟨k, hk1, hk2, hk3⟩
            by_cases heq : k = d
            · subst heq; exact absurd hk3 hdvd
            · exact ⟨k, by omega, hk2, hk3⟩
        simp only [hiff]

lemma smallDivNext_fix (st : Loop4St) (h : st.f0 = 1 ∨ st.f3 < st.f2) :
    ∀ m, smallDivNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : smallDivNext st = st := by
      unfold smallDivNext
      rcases h with h1 | h2
      · simp [h1]
      · split_ifs <;> simp_all
    rw [hst, ih]

lemma smallDivNext_bounds (n bound : ℕ) (i : ℕ) :
    let st := smallDivNext^[i] ⟨0, n, 2, bound⟩
    st.f0 ≤ 1 ∧ st.f1 = n ∧ st.f2 ≤ bound + 2 ∧ st.f3 = bound := by
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : smallDivNext^[i] ⟨0, n, 2, bound⟩ with ⟨a, b, c, d⟩
    rw [hp] at ih
    unfold smallDivNext; dsimp only
    split_ifs <;> (dsimp only at ih ⊢; refine ⟨by omega, ih.2.1, by omega, ih.2.2.2⟩)

lemma hasSmallDivisorFn_spec (n bound : ℕ) (hbound : bound ≤ aksRMaxRef n.size) :
    hasSmallDivisorFn (encNat n ++ encNat bound) =
      encNat (if hasSmallDivisorRef n bound then 1 else 0) := by
  unfold hasSmallDivisorFn
  have hf0 : fieldN 0 (encNat n ++ encNat bound) = encNat n := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self]
  have hf1 : fieldN 1 (encNat n ++ encNat bound) = encNat bound := by
    simp [fieldN, dropN, takeUntilPair_encNat, takeUntilPair_encNat_self, dropUntilPair_encNat]
  dsimp only
  rw [hf0, hf1]
  let st0 : Loop4St := ⟨0, n, 2, bound⟩
  have hprep : encNat 0 ++ encNat n ++ encNat 2 ++ encNat bound = encLoop4 st0 := rfl
  rw [hprep]
  let k := if bound < 2 then 0 else bound - 1
  have hdone : (smallDivNext^[k] st0).f0 = (if hasSmallDivisorRef n bound then 1 else 0) ∧
      ((smallDivNext^[k] st0).f0 = 1 ∨ bound < (smallDivNext^[k] st0).f2) := by
    by_cases hlt : bound < 2
    · have hk0 : k = 0 := if_pos hlt
      rw [hk0]
      refine ⟨?_, Or.inr hlt⟩
      have hsd : hasSmallDivisorRef n bound = false := by
        unfold hasSmallDivisorRef
        rw [Bool.eq_false_iff]
        intro h
        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
        rcases h with ⟨d, hd1, hd2, _⟩; omega
      simp [st0, hsd]
    · have hk1 : k = bound - 1 := if_neg hlt
      have hiter := smallDivNext_iter n bound (bound - 1) 2 k (by omega) (by omega)
      refine ⟨?_, hiter.2⟩
      rw [hiter.1]
      have hiff : (∃ d, 2 ≤ d ∧ d ≤ bound ∧ d ∣ n) ↔ hasSmallDivisorRef n bound = true := by
        unfold hasSmallDivisorRef
        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, by omega, h1, h3⟩
        · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, h2, by omega, h3⟩
      by_cases hp : hasSmallDivisorRef n bound = true
      · rw [if_pos (hiff.mpr hp), hp, if_pos rfl]
      · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]
  have hfix : ∀ j, k ≤ j → smallDivNext^[j] st0 = smallDivNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    have h3 : (smallDivNext^[k] st0).f3 = bound := (smallDivNext_bounds n bound k).2.2.2
    exact smallDivNext_fix _ (by rcases hdone.2 with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)) (j - k)
  have hk_le : k ≤ polyRMaxBound.eval (encLoop4 st0).length := by
    have h1 := aksRMaxRef_le_polyRMaxBound n.size (encLoop4 st0).length
      (by simp [encLoop4, st0, encNat_length]; omega)
    dsimp only [k]; split_ifs <;> omega
  have hlen : ∀ i ≤ polyRMaxBound.eval (encLoop4 st0).length,
      (encLoop4 (smallDivNext^[i] st0)).length ≤
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval (encLoop4 st0).length := by
    intro i _
    have hb := smallDivNext_bounds n bound i
    dsimp only at hb
    have h1 : (smallDivNext^[i] st0).f0.size ≤ 1 := by
      have : (1 : ℕ).size = 1 := by decide
      exact (Nat.size_le_size hb.1).trans this.le
    have h2 : (smallDivNext^[i] st0).f1.size = n.size := by rw [hb.2.1]
    have h3 : (smallDivNext^[i] st0).f2.size ≤ bound.size + 2 := by
      apply (Nat.size_le_size hb.2.2.1).trans
      apply Nat.size_le.mpr
      have := Nat.lt_size_self bound
      have hpow : 2 ^ (bound.size + 2) = 4 * 2 ^ bound.size := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ bound.size := Nat.one_le_pow _ _ (by decide)
      omega
    have h4 : (smallDivNext^[i] st0).f3.size = bound.size := by rw [hb.2.2.2]
    have hlen0 : (encLoop4 st0).length = 2 * (Nat.size 0) + 2 + (2 * n.size + 2) +
        (2 * (Nat.size 2) + 2) + (2 * bound.size + 2) := by
      simp [encLoop4, st0, encNat_length]; ring
    rw [hlen0]
    simp only [encLoop4, List.length_append, encNat_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encLoop4 polyRMaxBound (Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
    smallDivStep smallDivNext smallDivNext_step_enc st0 k hk_le hfix hlen
  rw [hrun]
  have hf0_out : fieldN 0 (encLoop4 (smallDivNext^[k] st0)) = encNat (smallDivNext^[k] st0).f0 := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, takeUntilPair_encNat_self]
  rw [hf0_out, hdone.1]

-- Section 5: List & Polynomial operations in `(ZMod n)[X] / (X^r - 1)`

lemma hd2_encList_nil : hd2 (encList []) = [false, true] := rfl

lemma hd2_encList_cons_ne (a : ℕ) (as : List ℕ) : hd2 (encList (a :: as)) ≠ [false, true] := by
  rw [encList_cons, encNat_eq_encBits]
  cases h : Nat.bits a with
  | nil => simp [encBits_nil, hd2]
  | cons b t => simp [encBits_cons, hd2]

lemma fstB_encList_cons (a : ℕ) (as : List ℕ) : fstB (encList (a :: as)) = encNat a := by
  rw [encList_cons]; exact takeUntilPair_encNat a (encList as)

lemma rstB_encList_cons (a : ℕ) (as : List ℕ) : rstB (encList (a :: as)) = encList as := by
  rw [encList_cons]; exact dropUntilPair_encNat a (encList as)

lemma encList_cons_length (a : ℕ) (as : List ℕ) :
    (encList (a :: as)).length = (encNat a).length + (encList as).length := by
  rw [encList_cons, List.length_append]

lemma encList_append_length (l₁ l₂ : List ℕ) :
    (encList (l₁ ++ l₂)).length + 2 = (encList l₁).length + (encList l₂).length := by
  induction l₁ with
  | nil => simp [encList_nil]; omega
  | cons a t ih =>
    simp only [List.cons_append, encList_cons_length]
    omega

lemma encList_reverse_length (l : List ℕ) : (encList l.reverse).length = (encList l).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons]
    have h1 := encList_append_length t.reverse [a]
    have h2 : (encList [a]).length = (encNat a).length + 2 := by
      simp [encList_cons_length, encList_nil]
    rw [ih, h2] at h1
    rw [encList_cons_length]
    omega

-- 5a. `listRevFn` and `listRotRFn`

def listRevStep (s : List Bool) : List Bool :=
  let acc := fstL s
  let rem := rstL s
  if hd2 rem = [false, true] then s
  else (fstB rem ++ acc) ++ rstB rem

lemma inP_listRevStep (L : PolyLib) : L.InP listRevStep := by
  have hacc := L.inP_takeUntilPair false true
  have hrem := L.inP_dropUntilPair false true
  have hres := L.inP_ite_eq [false, true] (L.inP_comp hrem L.inP_head2) L.inP_id
    (L.inP_append
      (L.inP_append (L.inP_comp hrem (L.inP_takeUntilPair false false)) hacc)
      (L.inP_comp hrem (L.inP_dropUntilPair false false)))
  exact L.of_eq hres (fun _ => rfl)

def listRevFn (s : List Bool) : List Bool :=
  let p := encList [] ++ s
  fstL (iterCapped listRevStep (Polynomial.X.eval p.length)
    ((Polynomial.X + Polynomial.C 4).eval p.length) p)

lemma inP_listRevFn (L : PolyLib) : L.InP listRevFn := by
  have hprep := L.inP_append (L.inP_const (encList [])) L.inP_id
  have hres := L.inP_comp
    (L.inP_comp hprep (L.inP_iterPoly Polynomial.X (Polynomial.X + Polynomial.C 4) (inP_listRevStep L)))
    (L.inP_takeUntilPair false true)
  exact L.of_eq hres (fun _ => rfl)

def listRevNext : List ℕ × List ℕ → List ℕ × List ℕ
  | (acc, []) => (acc, [])
  | (acc, a :: t) => (a :: acc, t)

lemma listRevNext_iter (acc rem : List ℕ) :
    ∀ j, rem.length ≤ j → listRevNext^[j] (acc, rem) = (rem.reverse ++ acc, []) := by
  induction rem generalizing acc with
  | nil =>
    intro j _
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      change listRevNext^[j] (acc, []) = _
      exact ih (by simp)
  | cons a t ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [listRevNext]
      have h1 := ih (a :: acc) j (by simp at hj; omega)
      simpa [List.reverse_cons, List.append_assoc] using h1

lemma listRevNext_len (acc rem : List ℕ) (i : ℕ) :
    (encList (listRevNext^[i] (acc, rem)).1).length +
      (encList (listRevNext^[i] (acc, rem)).2).length =
      (encList acc).length + (encList rem).length := by
  induction i generalizing acc rem with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil => exact ih acc []
    | cons a t =>
      dsimp only [listRevNext]
      rw [ih (a :: acc) t, encList_cons_length, encList_cons_length]
      omega

lemma listRevFn_spec (l : List ℕ) : listRevFn (encList l) = encList l.reverse := by
  unfold listRevFn
  dsimp only
  let encSt : List ℕ × List ℕ → List Bool := fun p => encList p.1 ++ encList p.2
  have hstep : ∀ p, listRevStep (encSt p) = encSt (listRevNext p) := by
    rintro ⟨acc, rem⟩
    unfold listRevStep
    dsimp only [encSt, fstL, rstL]
    rw [takeUntilPair_encList, dropUntilPair_encList]
    cases rem with
    | nil => simp [listRevNext, hd2_encList_nil]
    | cons a t =>
      rw [if_neg (hd2_encList_cons_ne a t), fstB_encList_cons, rstB_encList_cons]
      simp [listRevNext, encList_cons]
  have hrun := iterP_spec encSt Polynomial.X (Polynomial.X + Polynomial.C 4)
    listRevStep listRevNext hstep ([], l) l.length
    (by have := encList_length_ge l; simp only [encSt, List.length_append, Polynomial.eval_X]; omega)
    (fun j hj => by rw [listRevNext_iter [] l j hj, listRevNext_iter [] l l.length le_rfl])
    (fun i _ => by
      have hl := listRevNext_len [] l i
      simp only [encSt, List.length_append, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega)
  change fstL (iterCapped listRevStep _ _ (encSt ([], l))) = encList l.reverse
  rw [hrun, listRevNext_iter [] l l.length le_rfl]
  simp [encSt, takeUntilPair_encList]

def listRotRRef (l : List ℕ) : List ℕ :=
  match l.reverse with
  | [] => []
  | last :: initRev => last :: initRev.reverse

def listRotRFn (s : List Bool) : List Bool :=
  let rev := listRevFn s
  if hd2 rev = [false, true] then encList []
  else fstB rev ++ listRevFn (rstB rev)

lemma inP_listRotRFn (L : PolyLib) : L.InP listRotRFn := by
  have hrev := inP_listRevFn L
  have hbody := L.inP_ite_eq [false, true] L.inP_head2 (L.inP_const (encList []))
    (L.inP_append (L.inP_takeUntilPair false false)
      (L.inP_comp (L.inP_dropUntilPair false false) (inP_listRevFn L)))
  exact L.of_eq (L.inP_comp hrev hbody) (fun _ => rfl)

lemma listRotRFn_spec (l : List ℕ) : listRotRFn (encList l) = encList (listRotRRef l) := by
  unfold listRotRFn listRotRRef
  dsimp only
  rw [listRevFn_spec]
  cases l.reverse with
  | nil => simp [hd2_encList_nil]
  | cons last initRev =>
    rw [if_neg (hd2_encList_cons_ne last initRev), fstB_encList_cons, rstB_encList_cons,
      listRevFn_spec, encList_cons]

-- 5b. `zerosLikeFn`, `polyOneLikeFn`, `zerosListFn`

def zerosLikeStep (s : List Bool) : List Bool :=
  let acc := fstL s
  let rem := rstL s
  if hd2 rem = [false, true] then s
  else (encNat 0 ++ acc) ++ rstB rem

lemma inP_zerosLikeStep (L : PolyLib) : L.InP zerosLikeStep := by
  have hacc := L.inP_takeUntilPair false true
  have hrem := L.inP_dropUntilPair false true
  have hres := L.inP_ite_eq [false, true] (L.inP_comp hrem L.inP_head2) L.inP_id
    (L.inP_append (L.inP_append (L.inP_const (encNat 0)) hacc)
      (L.inP_comp hrem (L.inP_dropUntilPair false false)))
  exact L.of_eq hres (fun _ => rfl)

def zerosLikeFn (s : List Bool) : List Bool :=
  let p := encList [] ++ s
  fstL (iterCapped zerosLikeStep (Polynomial.X.eval p.length)
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 10).eval p.length) p)

lemma inP_zerosLikeFn (L : PolyLib) : L.InP zerosLikeFn := by
  have hres := L.inP_comp
    (L.inP_comp (L.inP_append (L.inP_const (encList [])) L.inP_id)
      (L.inP_iterPoly Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 10)
        (inP_zerosLikeStep L)))
    (L.inP_takeUntilPair false true)
  exact L.of_eq hres (fun _ => rfl)

def zerosLikeNext : List ℕ × List ℕ → List ℕ × List ℕ
  | (acc, []) => (acc, [])
  | (acc, _ :: t) => (0 :: acc, t)

lemma zerosLikeNext_iter (acc rem : List ℕ) :
    ∀ j, rem.length ≤ j → zerosLikeNext^[j] (acc, rem) = (List.replicate rem.length 0 ++ acc, []) := by
  induction rem generalizing acc with
  | nil =>
    intro j _
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      change zerosLikeNext^[j] (acc, []) = _
      exact ih (by simp)
  | cons a t ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [zerosLikeNext]
      have h1 := ih (0 :: acc) j (by simp at hj; omega)
      rw [h1, List.length_cons, List.replicate_succ']
      simp [List.append_assoc]

lemma zerosLikeNext_len (acc rem : List ℕ) (i : ℕ) :
    (encList (zerosLikeNext^[i] (acc, rem)).1).length +
      (encList (zerosLikeNext^[i] (acc, rem)).2).length ≤
      (encList acc).length + (encList rem).length := by
  induction i generalizing acc rem with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil => exact ih acc []
    | cons a t =>
      dsimp only [zerosLikeNext]
      have h1 := ih (0 :: acc) t
      have ha : 2 ≤ (encNat a).length := encNat_length_ge a
      have h0 : (encNat 0).length = 2 := by simp [encNat_length]
      rw [encList_cons_length, h0] at h1
      rw [encList_cons_length]
      omega

lemma zerosLikeFn_spec (l : List ℕ) : zerosLikeFn (encList l) = encList (List.replicate l.length 0) := by
  unfold zerosLikeFn
  dsimp only
  let encSt : List ℕ × List ℕ → List Bool := fun p => encList p.1 ++ encList p.2
  have hstep : ∀ p, zerosLikeStep (encSt p) = encSt (zerosLikeNext p) := by
    rintro ⟨acc, rem⟩
    unfold zerosLikeStep
    dsimp only [encSt, fstL, rstL]
    rw [takeUntilPair_encList, dropUntilPair_encList]
    cases rem with
    | nil => simp [zerosLikeNext, hd2_encList_nil]
    | cons a t =>
      rw [if_neg (hd2_encList_cons_ne a t), rstB_encList_cons]
      simp [zerosLikeNext, encList_cons]
  have hrun := iterP_spec encSt Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 10)
    zerosLikeStep zerosLikeNext hstep ([], l) l.length
    (by have := encList_length_ge l; simp only [encSt, List.length_append, Polynomial.eval_X]; omega)
    (fun j hj => by rw [zerosLikeNext_iter [] l j hj, zerosLikeNext_iter [] l l.length le_rfl])
    (fun i _ => by
      have hl := zerosLikeNext_len [] l i
      simp only [encSt, List.length_append, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
  change fstL (iterCapped zerosLikeStep _ _ (encSt ([], l))) = encList (List.replicate l.length 0)
  rw [hrun, zerosLikeNext_iter [] l l.length le_rfl]
  simp [encSt, takeUntilPair_encList]

def polyOneRef (r n : ℕ) : List ℕ :=
  match r with
  | 0 => []
  | r' + 1 => (1 % n) :: List.replicate r' 0

def polyOneLikeFn (s : List Bool) : List Bool :=
  let n := fstB s
  let base := rstB s
  if hd2 base = [false, true] then encList []
  else binModFn (encNat 1 ++ n) ++ zerosLikeFn (rstB base)

lemma inP_polyOneLikeFn (L : PolyLib) : L.InP polyOneLikeFn := by
  have hn := L.inP_takeUntilPair false false
  have hbase := L.inP_dropUntilPair false false
  have hres := L.inP_ite_eq [false, true] (L.inP_comp hbase L.inP_head2) (L.inP_const (encList []))
    (L.inP_append
      (L.inP_comp (L.inP_append (L.inP_const (encNat 1)) hn) (inP_binModFn L))
      (L.inP_comp (L.inP_comp hbase (L.inP_dropUntilPair false false)) (inP_zerosLikeFn L)))
  exact L.of_eq hres (fun _ => rfl)

lemma polyOneLikeFn_spec (n : ℕ) (base : List ℕ) :
    polyOneLikeFn (encNat n ++ encList base) = encList (polyOneRef base.length n) := by
  unfold polyOneLikeFn
  dsimp only [fstB, rstB]
  rw [takeUntilPair_encNat, dropUntilPair_encNat]
  cases base with
  | nil => simp [polyOneRef, hd2_encList_nil]
  | cons a t =>
    rw [if_neg (hd2_encList_cons_ne a t), encList_cons, dropUntilPair_encNat, binModFn_spec,
      zerosLikeFn_spec]
    simp [polyOneRef, encList_cons]

-- `zerosListFn`: `encNat n ++ encNat r ↦ encList (List.replicate r 0)` (for `r ≤ aksRMaxRef n.size`)
def zerosListStep (s : List Bool) : List Bool :=
  let n := fieldN 0 s
  let rem := fieldN 1 s
  let acc := dropN 2 s
  if rem = encNat 0 then s
  else n ++ binSubFn (rem ++ encNat 1) ++ (encNat 0 ++ acc)

lemma inP_zerosListStep (L : PolyLib) : L.InP zerosListStep := by
  have hf0 := inP_fieldN L 0
  have hf1 := inP_fieldN L 1
  have hacc := inP_dropN L 2
  have hres := L.inP_ite_eq (encNat 0) hf1 L.inP_id
    (L.inP_append
      (L.inP_append hf0 (L.inP_comp (L.inP_append hf1 (L.inP_const (encNat 1))) (inP_binSubFn L)))
      (L.inP_append (L.inP_const (encNat 0)) hacc))
  exact L.of_eq hres (fun _ => rfl)

def zerosListFn (s : List Bool) : List Bool :=
  let p := fieldN 0 s ++ fieldN 1 s ++ encList []
  dropN 2 (iterCapped zerosListStep (polyRMaxBound.eval p.length)
    ((Polynomial.C 2 * polyRMaxBound + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval p.length) p)

lemma inP_zerosListFn (L : PolyLib) : L.InP zerosListFn := by
  have hprep := L.inP_append (L.inP_append (inP_fieldN L 0) (inP_fieldN L 1)) (L.inP_const (encList []))
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly polyRMaxBound
        (Polynomial.C 2 * polyRMaxBound + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
        (inP_zerosListStep L)))
    (inP_dropN L 2)
  exact L.of_eq hres (fun _ => rfl)

def zerosListNext : ℕ × ℕ × List ℕ → ℕ × ℕ × List ℕ
  | (n, 0, acc) => (n, 0, acc)
  | (n, k + 1, acc) => (n, k, 0 :: acc)

lemma zerosListNext_iter (n : ℕ) :
    ∀ k acc j, k ≤ j → zerosListNext^[j] (n, k, acc) = (n, 0, List.replicate k 0 ++ acc) := by
  intro k
  induction k with
  | zero =>
    intro acc j _
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      change zerosListNext^[j] (n, 0, acc) = _
      exact ih (by simp)
  | succ k ih =>
    intro acc j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [zerosListNext]
      rw [ih (0 :: acc) j (by omega), List.replicate_succ']
      simp [List.append_assoc]

-- Track `(encList st.2.2).length = 2 * st.2.2.length + 2` directly by induction!
lemma zerosListNext_inv (n r : ℕ) (i : ℕ) :
    let st := zerosListNext^[i] (n, r, [])
    st.1 = n ∧ st.2.1 ≤ r ∧ (encList st.2.2).length = 2 * st.2.2.length + 2 ∧
      st.2.1 + st.2.2.length = r := by
  induction i with
  | zero => simp [encList_nil]
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : zerosListNext^[i] (n, r, []) with ⟨nn, rem, acc⟩
    rw [hp] at ih
    dsimp only at ih
    cases rem with
    | zero => exact ih
    | succ k =>
      dsimp only [zerosListNext]
      have h0 : (encNat 0).length = 2 := by simp [encNat_length]
      refine ⟨ih.1, by omega, ?_, by simp; omega⟩
      rw [encList_cons_length, h0, ih.2.2.1, List.length_cons]
      omega

lemma zerosListFn_spec (n r : ℕ) (hr : r ≤ aksRMaxRef n.size) :
    zerosListFn (encNat n ++ encNat r) = encList (List.replicate r 0) := by
  unfold zerosListFn
  dsimp only
  have hf0 : fieldN 0 (encNat n ++ encNat r) = encNat n := by
    simp [fieldN, dropN, takeUntilPair_encNat]
  have hf1 : fieldN 1 (encNat n ++ encNat r) = encNat r := by
    simp [fieldN, dropN, takeUntilPair_encNat_self, dropUntilPair_encNat]
  rw [hf0, hf1]
  let encSt : ℕ × ℕ × List ℕ → List Bool := fun p => encNat p.1 ++ encNat p.2.1 ++ encList p.2.2
  have hstep : ∀ p, zerosListStep (encSt p) = encSt (zerosListNext p) := by
    rintro ⟨nn, rem, acc⟩
    unfold zerosListStep
    dsimp only [encSt]
    have g0 : fieldN 0 (encNat nn ++ encNat rem ++ encList acc) = encNat nn := by
      simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
    have g1 : fieldN 1 (encNat nn ++ encNat rem ++ encList acc) = encNat rem := by
      simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
    have g2 : dropN 2 (encNat nn ++ encNat rem ++ encList acc) = encList acc := by
      simp [dropN, List.append_assoc, dropUntilPair_encNat]
    rw [g0, g1, g2]
    cases rem with
    | zero => simp [zerosListNext]
    | succ k =>
      simp only [encNat_eq_iff, Nat.succ_ne_zero, ↓reduceIte, binSubFn_spec, Nat.add_sub_cancel]
      simp [zerosListNext, encList_cons]
  let st0 : ℕ × ℕ × List ℕ := (n, r, [])
  have hr_le : r ≤ polyRMaxBound.eval (encSt st0).length := by
    have h1 := aksRMaxRef_le_polyRMaxBound n.size (encSt st0).length
      (by simp [encSt, st0, encNat_length, encList_nil]; omega)
    omega
  have hrun := iterP_spec encSt polyRMaxBound
    (Polynomial.C 2 * polyRMaxBound + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    zerosListStep zerosListNext hstep st0 r hr_le
    (fun j hj => by rw [zerosListNext_iter n r [] j hj, zerosListNext_iter n r [] r le_rfl])
    (fun i _ => by
      have hi : (zerosListNext^[i] st0).1 = n ∧ (zerosListNext^[i] st0).2.1 ≤ r ∧
          (encList (zerosListNext^[i] st0).2.2).length = 2 * (zerosListNext^[i] st0).2.2.length + 2 ∧
          (zerosListNext^[i] st0).2.1 + (zerosListNext^[i] st0).2.2.length = r :=
        zerosListNext_inv n r i
      have h1 : (zerosListNext^[i] st0).1.size = n.size := by rw [hi.1]
      have h2 : (zerosListNext^[i] st0).2.1.size ≤ r.size := Nat.size_le_size hi.2.1
      have h3 : (encList (zerosListNext^[i] st0).2.2).length ≤ 2 * r + 2 := by omega
      set L0 := (encSt st0).length
      have hlen0 : L0 = (2 * n.size + 2) + (2 * r.size + 2) + 2 := by
        simp [L0, encSt, st0, encNat_length, encList_nil]
      simp only [encSt, List.length_append, encNat_length, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  change dropN 2 (iterCapped zerosListStep _ _ (encSt st0)) = encList (List.replicate r 0)
  rw [hrun, zerosListNext_iter n r [] r le_rfl]
  simp [encSt, dropN, List.append_assoc, dropUntilPair_encNat]

-- 5c. `listAddModFn` and `listScaleModFn`

def listAddModRef (n : ℕ) : List ℕ → List ℕ → List ℕ
  | [], [] => []
  | a :: as, b :: bs => ((a + b) % n) :: listAddModRef n as bs
  | a :: as, [] => (a % n) :: listAddModRef n as []
  | [], b :: bs => (b % n) :: listAddModRef n [] bs

def listScaleModRef (n c : ℕ) (l : List ℕ) : List ℕ :=
  l.map (fun x => (c * x) % n)

-- State: `encNat n ++ encList revAcc ++ encList remP ++ encList remQ`
def listAddModStep (s : List Bool) : List Bool :=
  let n := fstB s
  let s1 := rstB s
  let acc := fstL s1
  let s2 := rstL s1
  let remP := fstL s2
  let remQ := rstL s2
  if hd2 remP = [false, true] then
    if hd2 remQ = [false, true] then s
    else
      let v := binModFn (fstB remQ ++ n)
      n ++ (v ++ acc) ++ remP ++ rstB remQ
  else
    if hd2 remQ = [false, true] then
      let v := binModFn (fstB remP ++ n)
      n ++ (v ++ acc) ++ rstB remP ++ remQ
    else
      let v := binModFn (binAddFn (fstB remP ++ fstB remQ) ++ n)
      n ++ (v ++ acc) ++ rstB remP ++ rstB remQ

lemma inP_listAddModStep (L : PolyLib) : L.InP listAddModStep := by
  have hn := L.inP_takeUntilPair false false
  have hs1 := L.inP_dropUntilPair false false
  have hacc := L.inP_comp hs1 (L.inP_takeUntilPair false true)
  have hs2 := L.inP_comp hs1 (L.inP_dropUntilPair false true)
  have hP := L.inP_comp hs2 (L.inP_takeUntilPair false true)
  have hQ := L.inP_comp hs2 (L.inP_dropUntilPair false true)
  have hhdP := L.inP_comp hP (L.inP_takeUntilPair false false)
  have htlP := L.inP_comp hP (L.inP_dropUntilPair false false)
  have hhdQ := L.inP_comp hQ (L.inP_takeUntilPair false false)
  have htlQ := L.inP_comp hQ (L.inP_dropUntilPair false false)
  have hvQ := L.inP_comp (L.inP_append hhdQ hn) (inP_binModFn L)
  have hvP := L.inP_comp (L.inP_append hhdP hn) (inP_binModFn L)
  have hvPQ := L.inP_comp (L.inP_append (L.inP_comp (L.inP_append hhdP hhdQ) (inP_binAddFn L)) hn)
    (inP_binModFn L)
  have hres := L.inP_ite_eq [false, true] (L.inP_comp hP L.inP_head2)
    (L.inP_ite_eq [false, true] (L.inP_comp hQ L.inP_head2) L.inP_id
      (L.inP_append (L.inP_append (L.inP_append hn (L.inP_append hvQ hacc)) hP) htlQ))
    (L.inP_ite_eq [false, true] (L.inP_comp hQ L.inP_head2)
      (L.inP_append (L.inP_append (L.inP_append hn (L.inP_append hvP hacc)) htlP) hQ)
      (L.inP_append (L.inP_append (L.inP_append hn (L.inP_append hvPQ hacc)) htlP) htlQ))
  exact L.of_eq hres (fun _ => rfl)

def listAddModFn (s : List Bool) : List Bool :=
  let n := fstB s
  let rest := rstB s
  let p := n ++ encList [] ++ rest
  listRevFn (fstL (rstB (iterCapped listAddModStep (Polynomial.X.eval p.length)
    ((Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval p.length) p)))

lemma inP_listAddModFn (L : PolyLib) : L.InP listAddModFn := by
  have hprep := L.inP_append
    (L.inP_append (L.inP_takeUntilPair false false) (L.inP_const (encList [])))
    (L.inP_dropUntilPair false false)
  have hiter := L.inP_comp hprep
    (L.inP_iterPoly Polynomial.X
      (Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
      (inP_listAddModStep L))
  have hres := L.inP_comp (L.inP_comp (L.inP_comp hiter (L.inP_dropUntilPair false false))
    (L.inP_takeUntilPair false true)) (inP_listRevFn L)
  exact L.of_eq hres (fun _ => rfl)

structure ListAddSt where
  n : ℕ
  acc : List ℕ
  p : List ℕ
  q : List ℕ

def encListAddSt (st : ListAddSt) : List Bool :=
  encNat st.n ++ encList st.acc ++ encList st.p ++ encList st.q

def listAddNext (st : ListAddSt) : ListAddSt :=
  match st.p, st.q with
  | [], [] => st
  | [], b :: bs => ⟨st.n, (b % st.n) :: st.acc, [], bs⟩
  | a :: as, [] => ⟨st.n, (a % st.n) :: st.acc, as, []⟩
  | a :: as, b :: bs => ⟨st.n, ((a + b) % st.n) :: st.acc, as, bs⟩

lemma listAddNext_step_enc (st : ListAddSt) :
    listAddModStep (encListAddSt st) = encListAddSt (listAddNext st) := by
  rcases st with ⟨n, acc, p, q⟩
  unfold listAddModStep
  dsimp only [encListAddSt]
  have h1 : fstB (encNat n ++ encList acc ++ encList p ++ encList q) = encNat n := by
    simp [List.append_assoc, takeUntilPair_encNat]
  have h2 : rstB (encNat n ++ encList acc ++ encList p ++ encList q) =
      encList acc ++ encList p ++ encList q := by
    simp [List.append_assoc, dropUntilPair_encNat]
  rw [h1, h2]
  have h3 : fstL (encList acc ++ encList p ++ encList q) = encList acc := by
    simp [List.append_assoc, takeUntilPair_encList]
  have h4 : rstL (encList acc ++ encList p ++ encList q) = encList p ++ encList q := by
    simp [List.append_assoc, dropUntilPair_encList]
  rw [h3, h4]
  simp only [fstL, rstL, takeUntilPair_encList, dropUntilPair_encList]
  cases p with
  | nil =>
    cases q with
    | nil => simp [listAddNext, hd2_encList_nil]
    | cons b bs =>
      rw [if_pos hd2_encList_nil, if_neg (hd2_encList_cons_ne b bs),
        fstB_encList_cons, rstB_encList_cons, binModFn_spec]
      simp [listAddNext, encList_cons]
  | cons a as =>
    cases q with
    | nil =>
      rw [if_neg (hd2_encList_cons_ne a as), if_pos hd2_encList_nil,
        fstB_encList_cons, rstB_encList_cons, binModFn_spec]
      simp [listAddNext, encList_cons]
    | cons b bs =>
      rw [if_neg (hd2_encList_cons_ne a as), if_neg (hd2_encList_cons_ne b bs),
        fstB_encList_cons, fstB_encList_cons, rstB_encList_cons, rstB_encList_cons,
        binAddFn_spec, binModFn_spec]
      simp [listAddNext, encList_cons]

lemma listAddNext_iter (n : ℕ) :
    ∀ (p q acc : List ℕ) (j : ℕ), max p.length q.length ≤ j →
      listAddNext^[j] ⟨n, acc, p, q⟩ = ⟨n, (listAddModRef n p q).reverse ++ acc, [], []⟩ := by
  intro p
  induction p with
  | nil =>
    intro q
    induction q with
    | nil =>
      intro acc j _
      induction j with
      | zero => simp [listAddModRef]
      | succ j ih =>
        rw [Function.iterate_succ_apply]
        change listAddNext^[j] ⟨n, acc, [], []⟩ = _
        exact ih (by simp)
    | cons b bs ihq =>
      intro acc j hj
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [Function.iterate_succ_apply]; dsimp only [listAddNext]
        have h1 := ihq ((b % n) :: acc) j (by simp at hj ⊢; omega)
        simpa [listAddModRef, List.reverse_cons, List.append_assoc] using h1
  | cons a as ihp =>
    intro q acc j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]
      cases q with
      | nil =>
        dsimp only [listAddNext]
        have h1 := ihp [] ((a % n) :: acc) j (by simp at hj ⊢; omega)
        simpa [listAddModRef, List.reverse_cons, List.append_assoc] using h1
      | cons b bs =>
        dsimp only [listAddNext]
        have h1 := ihp bs (((a + b) % n) :: acc) j (by simp at hj ⊢; omega)
        simpa [listAddModRef, List.reverse_cons, List.append_assoc] using h1

lemma listAddNext_bounds (n : ℕ) (hn : 0 < n) (p q : List ℕ) (i : ℕ) :
    let st := listAddNext^[i] ⟨n, [], p, q⟩
    st.n = n ∧ (∀ x ∈ st.acc, x ≤ n) ∧ st.acc.length ≤ p.length + q.length ∧
      (encList st.p).length ≤ (encList p).length ∧ (encList st.q).length ≤ (encList q).length := by
  have hgen : ∀ (i : ℕ) (st0 : ListAddSt), st0.n = n → (∀ x ∈ st0.acc, x ≤ n) →
      let st := listAddNext^[i] st0
      st.n = n ∧ (∀ x ∈ st.acc, x ≤ n) ∧
        st.acc.length + st.p.length + st.q.length ≤ st0.acc.length + st0.p.length + st0.q.length ∧
        (encList st.p).length ≤ (encList st0.p).length ∧ (encList st.q).length ≤ (encList st0.q).length := by
    intro i
    induction i with
    | zero => intro st0 h1 h2; exact ⟨h1, h2, le_rfl, le_rfl, le_rfl⟩
    | succ i ih =>
      intro st0 h1 h2
      rw [Function.iterate_succ_apply]
      rcases st0 with ⟨nn, acc, pp, qq⟩
      dsimp only at h1 h2
      subst h1
      cases pp with
      | nil =>
        cases qq with
        | nil => exact ih ⟨nn, acc, [], []⟩ rfl h2
        | cons b bs =>
          dsimp only [listAddNext]
          have hmem : ∀ x ∈ (b % nn) :: acc, x ≤ nn := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact (Nat.mod_lt b hn).le
            · exact h2 x hx
          have hrec := ih ⟨nn, (b % nn) :: acc, [], bs⟩ rfl hmem
          refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, ?_⟩
          · dsimp only at hrec ⊢; simp at hrec ⊢; omega
          · exact hrec.2.2.2.2.trans (by dsimp only; rw [encList_cons_length]; omega)
      | cons a as =>
        cases qq with
        | nil =>
          dsimp only [listAddNext]
          have hmem : ∀ x ∈ (a % nn) :: acc, x ≤ nn := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact (Nat.mod_lt a hn).le
            · exact h2 x hx
          have hrec := ih ⟨nn, (a % nn) :: acc, as, []⟩ rfl hmem
          refine ⟨hrec.1, hrec.2.1, ?_, ?_, hrec.2.2.2.2⟩
          · dsimp only at hrec ⊢; simp at hrec ⊢; omega
          · exact hrec.2.2.2.1.trans (by dsimp only; rw [encList_cons_length]; omega)
        | cons b bs =>
          dsimp only [listAddNext]
          have hmem : ∀ x ∈ ((a + b) % nn) :: acc, x ≤ nn := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact (Nat.mod_lt _ hn).le
            · exact h2 x hx
          have hrec := ih ⟨nn, ((a + b) % nn) :: acc, as, bs⟩ rfl hmem
          refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_⟩
          · dsimp only at hrec ⊢; simp at hrec ⊢; omega
          · exact hrec.2.2.2.1.trans (by dsimp only; rw [encList_cons_length]; omega)
          · exact hrec.2.2.2.2.trans (by dsimp only; rw [encList_cons_length]; omega)
  have h0 := hgen i ⟨n, [], p, q⟩ rfl (fun _ hx => by simp at hx)
  dsimp only at h0 ⊢
  exact ⟨h0.1, h0.2.1, by simp at h0; omega, h0.2.2.2.1, h0.2.2.2.2⟩

lemma listAddModFn_spec (n : ℕ) (hn : 0 < n) (p q : List ℕ) :
    listAddModFn (encNat n ++ encList p ++ encList q) = encList (listAddModRef n p q) := by
  unfold listAddModFn
  dsimp only
  have hf0 : fstB (encNat n ++ encList p ++ encList q) = encNat n := by
    simp [List.append_assoc, takeUntilPair_encNat]
  have hr0 : rstB (encNat n ++ encList p ++ encList q) = encList p ++ encList q := by
    simp [List.append_assoc, dropUntilPair_encNat]
  rw [hf0, hr0]
  let st0 : ListAddSt := ⟨n, [], p, q⟩
  have hprep : encNat n ++ encList [] ++ (encList p ++ encList q) = encListAddSt st0 := by
    simp [encListAddSt, st0, List.append_assoc]
  rw [hprep]
  let k := max p.length q.length
  have hk : k ≤ Polynomial.X.eval (encListAddSt st0).length := by
    have hp := encList_length_ge p
    have hq := encList_length_ge q
    simp only [k, Polynomial.eval_X, encListAddSt, st0, List.length_append]
    omega
  have hlen : ∀ i ≤ Polynomial.X.eval (encListAddSt st0).length,
      (encListAddSt (listAddNext^[i] st0)).length ≤
        (Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval
          (encListAddSt st0).length := by
    intro i _
    have hb : (listAddNext^[i] st0).n = n ∧ (∀ x ∈ (listAddNext^[i] st0).acc, x ≤ n) ∧
        (listAddNext^[i] st0).acc.length ≤ p.length + q.length ∧
        (encList (listAddNext^[i] st0).p).length ≤ (encList p).length ∧
        (encList (listAddNext^[i] st0).q).length ≤ (encList q).length :=
      listAddNext_bounds n hn p q i
    have hacc_len : (encList (listAddNext^[i] st0).acc).length ≤
        (listAddNext^[i] st0).acc.length * (2 * n.size + 2) + 2 :=
      encList_length_le _ n hb.2.1
    have hp_ge := encList_length_ge p
    have hq_ge := encList_length_ge q
    set L0 := (encListAddSt st0).length
    have hL0_ge_pq : p.length + q.length ≤ L0 := by
      simp only [L0, encListAddSt, st0, List.length_append]; omega
    have hL0_ge_n : 2 * n.size + 2 ≤ L0 := by
      simp only [L0, encListAddSt, st0, List.length_append, encNat_length]; omega
    have hmul : (listAddNext^[i] st0).acc.length * (2 * n.size + 2) ≤ L0 * L0 :=
      Nat.mul_le_mul (hb.2.2.1.trans hL0_ge_pq) hL0_ge_n
    have hL0_eq : L0 = (2 * n.size + 2) + 2 + (encList p).length + (encList q).length := by
      simp [L0, encListAddSt, st0, encNat_length, encList_nil]; ring
    have hn_eq : (listAddNext^[i] st0).n.size = n.size := by rw [hb.1]
    simp only [encListAddSt, List.length_append, encNat_length, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encListAddSt Polynomial.X
    (Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    listAddModStep listAddNext listAddNext_step_enc st0 k hk
    (fun j hj => by rw [listAddNext_iter n p q [] j hj, listAddNext_iter n p q [] k le_rfl])
    hlen
  rw [hrun, listAddNext_iter n p q [] k le_rfl]
  simp [encListAddSt, List.append_assoc, dropUntilPair_encNat, takeUntilPair_encList, listRevFn_spec]

-- `listScaleModFn`: `encNat n ++ encNat c ++ encList p ↦ encList (listScaleModRef n c p)`
def listScaleModStep (s : List Bool) : List Bool :=
  let n := fieldN 0 s
  let c := fieldN 1 s
  let rest := dropN 2 s
  let acc := fstL rest
  let rem := rstL rest
  if hd2 rem = [false, true] then s
  else
    let v := binModFn (binMulFn (c ++ fstB rem) ++ n)
    n ++ c ++ (v ++ acc) ++ rstB rem

lemma inP_listScaleModStep (L : PolyLib) : L.InP listScaleModStep := by
  have hn := inP_fieldN L 0
  have hc := inP_fieldN L 1
  have hrest := inP_dropN L 2
  have hacc := L.inP_comp hrest (L.inP_takeUntilPair false true)
  have hrem := L.inP_comp hrest (L.inP_dropUntilPair false true)
  have hv := L.inP_comp
    (L.inP_append (L.inP_comp (L.inP_append hc (L.inP_comp hrem (L.inP_takeUntilPair false false)))
      (inP_binMulFn L)) hn)
    (inP_binModFn L)
  have hres := L.inP_ite_eq [false, true] (L.inP_comp hrem L.inP_head2) L.inP_id
    (L.inP_append (L.inP_append (L.inP_append hn hc) (L.inP_append hv hacc))
      (L.inP_comp hrem (L.inP_dropUntilPair false false)))
  exact L.of_eq hres (fun _ => rfl)

def listScaleModFn (s : List Bool) : List Bool :=
  let p := fieldN 0 s ++ fieldN 1 s ++ encList [] ++ dropN 2 s
  listRevFn (fstL (dropN 2 (iterCapped listScaleModStep (Polynomial.X.eval p.length)
    ((Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval p.length) p)))

lemma inP_listScaleModFn (L : PolyLib) : L.InP listScaleModFn := by
  have hprep := L.inP_append
    (L.inP_append (L.inP_append (inP_fieldN L 0) (inP_fieldN L 1)) (L.inP_const (encList [])))
    (inP_dropN L 2)
  have hiter := L.inP_comp hprep
    (L.inP_iterPoly Polynomial.X
      (Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
      (inP_listScaleModStep L))
  have hres := L.inP_comp (L.inP_comp (L.inP_comp hiter (inP_dropN L 2))
    (L.inP_takeUntilPair false true)) (inP_listRevFn L)
  exact L.of_eq hres (fun _ => rfl)

structure ListScaleSt where
  n : ℕ
  c : ℕ
  acc : List ℕ
  rem : List ℕ

def encListScaleSt (st : ListScaleSt) : List Bool :=
  encNat st.n ++ encNat st.c ++ encList st.acc ++ encList st.rem

def listScaleNext (st : ListScaleSt) : ListScaleSt :=
  match st.rem with
  | [] => st
  | x :: xs => ⟨st.n, st.c, ((st.c * x) % st.n) :: st.acc, xs⟩

lemma listScaleNext_step_enc (st : ListScaleSt) :
    listScaleModStep (encListScaleSt st) = encListScaleSt (listScaleNext st) := by
  rcases st with ⟨n, c, acc, rem⟩
  unfold listScaleModStep
  dsimp only [encListScaleSt]
  have h0 : fieldN 0 (encNat n ++ encNat c ++ encList acc ++ encList rem) = encNat n := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
  have h1 : fieldN 1 (encNat n ++ encNat c ++ encList acc ++ encList rem) = encNat c := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have h2 : dropN 2 (encNat n ++ encNat c ++ encList acc ++ encList rem) =
      encList acc ++ encList rem := by
    simp [dropN, List.append_assoc, dropUntilPair_encNat]
  rw [h0, h1, h2]
  simp only [fstL, rstL, takeUntilPair_encList, dropUntilPair_encList]
  cases rem with
  | nil => simp [listScaleNext, hd2_encList_nil]
  | cons x xs =>
    rw [if_neg (hd2_encList_cons_ne x xs), fstB_encList_cons, rstB_encList_cons,
      binMulFn_spec, binModFn_spec]
    simp [listScaleNext, encList_cons]

lemma listScaleNext_iter (n c : ℕ) :
    ∀ (rem acc : List ℕ) (j : ℕ), rem.length ≤ j →
      listScaleNext^[j] ⟨n, c, acc, rem⟩ = ⟨n, c, (listScaleModRef n c rem).reverse ++ acc, []⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro acc j _
    induction j with
    | zero => simp [listScaleModRef]
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      change listScaleNext^[j] ⟨n, c, acc, []⟩ = _
      exact ih (by simp)
  | cons x xs ih =>
    intro acc j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [listScaleNext]
      have h1 := ih (((c * x) % n) :: acc) j (by simp at hj; omega)
      simpa [listScaleModRef, List.reverse_cons, List.append_assoc] using h1

lemma listScaleNext_bounds (n c : ℕ) (hn : 0 < n) (p : List ℕ) (i : ℕ) :
    let st := listScaleNext^[i] ⟨n, c, [], p⟩
    st.n = n ∧ st.c = c ∧ (∀ x ∈ st.acc, x ≤ n) ∧ st.acc.length ≤ p.length ∧
      (encList st.rem).length ≤ (encList p).length := by
  have hgen : ∀ (i : ℕ) (st0 : ListScaleSt), st0.n = n → st0.c = c → (∀ x ∈ st0.acc, x ≤ n) →
      let st := listScaleNext^[i] st0
      st.n = n ∧ st.c = c ∧ (∀ x ∈ st.acc, x ≤ n) ∧
        st.acc.length + st.rem.length = st0.acc.length + st0.rem.length ∧
        (encList st.rem).length ≤ (encList st0.rem).length := by
    intro i
    induction i with
    | zero => intro st0 h1 h2 h3; exact ⟨h1, h2, h3, rfl, le_rfl⟩
    | succ i ih =>
      intro st0 h1 h2 h3
      rw [Function.iterate_succ_apply]
      rcases st0 with ⟨nn, cc, acc, rem⟩
      dsimp only at h1 h2 h3
      subst h1; subst h2
      cases rem with
      | nil => exact ih ⟨nn, cc, acc, []⟩ rfl rfl h3
      | cons x xs =>
        dsimp only [listScaleNext]
        have hmem : ∀ y ∈ ((cc * x) % nn) :: acc, y ≤ nn := fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact (Nat.mod_lt _ hn).le
          · exact h3 y hy
        have hrec := ih ⟨nn, cc, ((cc * x) % nn) :: acc, xs⟩ rfl rfl hmem
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
        · dsimp only at hrec ⊢; simp at hrec ⊢; omega
        · exact hrec.2.2.2.2.trans (by dsimp only; rw [encList_cons_length]; omega)
  have h0 := hgen i ⟨n, c, [], p⟩ rfl rfl (fun _ hx => by simp at hx)
  dsimp only at h0 ⊢
  exact ⟨h0.1, h0.2.1, h0.2.2.1, by simp at h0; omega, h0.2.2.2.2⟩

lemma listScaleModFn_spec (n c : ℕ) (hn : 0 < n) (p : List ℕ) :
    listScaleModFn (encNat n ++ encNat c ++ encList p) = encList (listScaleModRef n c p) := by
  unfold listScaleModFn
  dsimp only
  have hf0 : fieldN 0 (encNat n ++ encNat c ++ encList p) = encNat n := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
  have hf1 : fieldN 1 (encNat n ++ encNat c ++ encList p) = encNat c := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have hd2' : dropN 2 (encNat n ++ encNat c ++ encList p) = encList p := by
    simp [dropN, List.append_assoc, dropUntilPair_encNat]
  rw [hf0, hf1, hd2']
  let st0 : ListScaleSt := ⟨n, c, [], p⟩
  have hprep : encNat n ++ encNat c ++ encList [] ++ encList p = encListScaleSt st0 := rfl
  rw [hprep]
  have hk : p.length ≤ Polynomial.X.eval (encListScaleSt st0).length := by
    have := encList_length_ge p
    simp only [Polynomial.eval_X, encListScaleSt, st0, List.length_append]; omega
  have hlen : ∀ i ≤ Polynomial.X.eval (encListScaleSt st0).length,
      (encListScaleSt (listScaleNext^[i] st0)).length ≤
        (Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval
          (encListScaleSt st0).length := by
    intro i _
    have hb : (listScaleNext^[i] st0).n = n ∧ (listScaleNext^[i] st0).c = c ∧
        (∀ x ∈ (listScaleNext^[i] st0).acc, x ≤ n) ∧
        (listScaleNext^[i] st0).acc.length ≤ p.length ∧
        (encList (listScaleNext^[i] st0).rem).length ≤ (encList p).length :=
      listScaleNext_bounds n c hn p i
    have hacc_len : (encList (listScaleNext^[i] st0).acc).length ≤
        (listScaleNext^[i] st0).acc.length * (2 * n.size + 2) + 2 :=
      encList_length_le _ n hb.2.2.1
    have hp_ge := encList_length_ge p
    set L0 := (encListScaleSt st0).length
    have hL0_ge_p : p.length ≤ L0 := by
      simp only [L0, encListScaleSt, st0, List.length_append]; omega
    have hL0_ge_n : 2 * n.size + 2 ≤ L0 := by
      simp only [L0, encListScaleSt, st0, List.length_append, encNat_length]; omega
    have hmul : (listScaleNext^[i] st0).acc.length * (2 * n.size + 2) ≤ L0 * L0 :=
      Nat.mul_le_mul (hb.2.2.2.1.trans hL0_ge_p) hL0_ge_n
    have hL0_eq : L0 = (2 * n.size + 2) + (2 * c.size + 2) + 2 + (encList p).length := by
      simp [L0, encListScaleSt, st0, encNat_length, encList_nil]; ring
    have hn_eq : (listScaleNext^[i] st0).n.size = n.size := by rw [hb.1]
    have hc_eq : (listScaleNext^[i] st0).c.size = c.size := by rw [hb.2.1]
    simp only [encListScaleSt, List.length_append, encNat_length, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrun := iterP_spec encListScaleSt Polynomial.X
    (Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    listScaleModStep listScaleNext listScaleNext_step_enc st0 p.length hk
    (fun j hj => by rw [listScaleNext_iter n c p [] j hj, listScaleNext_iter n c p [] p.length le_rfl])
    hlen
  rw [hrun, listScaleNext_iter n c p [] p.length le_rfl]
  simp [encListScaleSt, dropN, List.append_assoc, dropUntilPair_encNat, takeUntilPair_encList, listRevFn_spec]

-- 5d. `polyMulModFn`, `polyPowModFn`, `polyXAddFn`, `polyXPowAddFn`, `listEqFn`

def polyMulModAuxRef (n : ℕ) (acc cur : List ℕ) : List ℕ → List ℕ
  | [] => acc
  | b :: bs =>
    polyMulModAuxRef n (listAddModRef n acc (listScaleModRef n b cur)) (listRotRRef cur) bs

def polyMulModRef (r n : ℕ) (p q : List ℕ) : List ℕ :=
  polyMulModAuxRef n (List.replicate r 0) p q

def polyPowBitsRef (r n : ℕ) (base : List ℕ) : List Bool → List ℕ
  | [] => polyOneRef r n
  | b :: bs =>
    let half := polyPowBitsRef r n base bs
    let sq := polyMulModRef r n half half
    if b then polyMulModRef r n sq base else sq

def polyPowModRef (r n : ℕ) (base : List ℕ) (e : ℕ) : List ℕ :=
  polyPowBitsRef r n base (Nat.bits e)

def polyXAddRef (r n a : ℕ) : List ℕ :=
  match r with
  | 0 => []
  | 1 => [((a + 1) % n)]
  | r' + 2 => (a % n) :: (1 % n) :: List.replicate r' 0

def polyXPowAddRef (r n a e : ℕ) : List ℕ :=
  let k := e % r
  (List.range r).map (fun i =>
    ((if i = 0 then a else 0) + (if i = k then 1 else 0)) % n)

def aksPolyLoopRef (n r : ℕ) : Bool :=
  (List.range r).all (fun i =>
    let a := i + 1
    decide (polyPowModRef r n (polyXAddRef r n a) n = polyXPowAddRef r n a n))

def aksCheckRef (n : ℕ) : Bool :=
  if n < 2 then false
  else if isPerfectPowerRef n then false
  else
    let r := findRRef n
    if r < 2 then false
    else if hasSmallDivisorRef n (min r (n - 1)) then false
    else if n ≤ r then true
    else aksPolyLoopRef n r

lemma listAddModRef_len (n : ℕ) (a b : List ℕ) (h : a.length = b.length) :
    (listAddModRef n a b).length = a.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [listAddModRef]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [listAddModRef, List.length_cons] at h ⊢
      exact congrArg Nat.succ (ih ys (by omega))

lemma listAddModRef_lt {n : ℕ} (hn : 0 < n) (a b : List ℕ) :
    ∀ x ∈ listAddModRef n a b, x < n := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => intro x hx; simp [listAddModRef] at hx
    | cons y ys ihb =>
      intro x hx
      unfold listAddModRef at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.mod_lt _ hn
      · exact ihb x hx
  | cons a as iha =>
    cases b with
    | nil =>
      intro x hx
      unfold listAddModRef at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.mod_lt _ hn
      · exact iha [] x hx
    | cons y ys =>
      intro x hx
      unfold listAddModRef at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.mod_lt _ hn
      · exact iha ys x hx

lemma listRotRRef_len (l : List ℕ) : (listRotRRef l).length = l.length := by
  unfold listRotRRef
  cases h : l.reverse with
  | nil => have := congrArg List.length h; simp at this; simp [this]
  | cons last initRev =>
    have := congrArg List.length h; simp at this ⊢; omega

lemma listRotRRef_mem (l : List ℕ) (x : ℕ) (hx : x ∈ listRotRRef l) : x ∈ l := by
  unfold listRotRRef at hx
  cases h : l.reverse with
  | nil => rw [h] at hx; simp at hx
  | cons last initRev =>
    rw [h] at hx
    have hrev : x ∈ l.reverse := by
      rw [h]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_reverse.mp hx)
    exact List.mem_reverse.mp hrev

-- `polyMulModFn`: input `encNat n ++ encList p ++ encList q`
-- State: `encNat n ++ encList acc ++ encList cur ++ encList remQ`
def polyMulModStep (s : List Bool) : List Bool :=
  let n := fstB s
  let s1 := rstB s
  let acc := fstL s1
  let s2 := rstL s1
  let cur := fstL s2
  let remQ := rstL s2
  if hd2 remQ = [false, true] then s
  else
    let b := fstB remQ
    let acc' := listAddModFn (n ++ acc ++ listScaleModFn (n ++ b ++ cur))
    let cur' := listRotRFn cur
    n ++ acc' ++ cur' ++ rstB remQ

lemma inP_polyMulModStep (L : PolyLib) : L.InP polyMulModStep := by
  have hn := L.inP_takeUntilPair false false
  have hs1 := L.inP_dropUntilPair false false
  have hacc := L.inP_comp hs1 (L.inP_takeUntilPair false true)
  have hs2 := L.inP_comp hs1 (L.inP_dropUntilPair false true)
  have hcur := L.inP_comp hs2 (L.inP_takeUntilPair false true)
  have hremQ := L.inP_comp hs2 (L.inP_dropUntilPair false true)
  have hb := L.inP_comp hremQ (L.inP_takeUntilPair false false)
  have hsc := L.inP_comp (L.inP_append (L.inP_append hn hb) hcur) (inP_listScaleModFn L)
  have hacc' := L.inP_comp (L.inP_append (L.inP_append hn hacc) hsc) (inP_listAddModFn L)
  have hcur' := L.inP_comp hcur (inP_listRotRFn L)
  have hres := L.inP_ite_eq [false, true] (L.inP_comp hremQ L.inP_head2) L.inP_id
    (L.inP_append (L.inP_append (L.inP_append hn hacc') hcur')
      (L.inP_comp hremQ (L.inP_dropUntilPair false false)))
  exact L.of_eq hres (fun _ => rfl)

def polyMulModFn (s : List Bool) : List Bool :=
  let n := fstB s
  let rest := rstB s
  let p := fstL rest
  let q := rstL rest
  let st := n ++ zerosLikeFn p ++ p ++ q
  fstL (rstB (iterCapped polyMulModStep (Polynomial.X.eval st.length)
    ((Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval st.length) st))

lemma inP_polyMulModFn (L : PolyLib) : L.InP polyMulModFn := by
  have hn := L.inP_takeUntilPair false false
  have hrest := L.inP_dropUntilPair false false
  have hp := L.inP_comp hrest (L.inP_takeUntilPair false true)
  have hq := L.inP_comp hrest (L.inP_dropUntilPair false true)
  have hprep := L.inP_append (L.inP_append (L.inP_append hn (L.inP_comp hp (inP_zerosLikeFn L))) hp) hq
  have hiter := L.inP_comp hprep
    (L.inP_iterPoly Polynomial.X
      (Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
      (inP_polyMulModStep L))
  have hres := L.inP_comp (L.inP_comp hiter (L.inP_dropUntilPair false false))
    (L.inP_takeUntilPair false true)
  exact L.of_eq hres (fun _ => rfl)

def polyMulNext (st : ListAddSt) : ListAddSt :=
  match st.q with
  | [] => st
  | b :: bs =>
    ⟨st.n, listAddModRef st.n st.acc (listScaleModRef st.n b st.p), listRotRRef st.p, bs⟩

lemma polyMulNext_step_enc (st : ListAddSt) (hn : 0 < st.n) :
    polyMulModStep (encListAddSt st) = encListAddSt (polyMulNext st) := by
  rcases st with ⟨n, acc, cur, remQ⟩
  dsimp only at hn
  unfold polyMulModStep
  dsimp only [encListAddSt]
  have h1 : fstB (encNat n ++ encList acc ++ encList cur ++ encList remQ) = encNat n := by
    simp [List.append_assoc, takeUntilPair_encNat]
  have h2 : rstB (encNat n ++ encList acc ++ encList cur ++ encList remQ) =
      encList acc ++ encList cur ++ encList remQ := by
    simp [List.append_assoc, dropUntilPair_encNat]
  rw [h1, h2]
  have h3 : fstL (encList acc ++ encList cur ++ encList remQ) = encList acc := by
    simp [List.append_assoc, takeUntilPair_encList]
  have h4 : rstL (encList acc ++ encList cur ++ encList remQ) = encList cur ++ encList remQ := by
    simp [List.append_assoc, dropUntilPair_encList]
  rw [h3, h4]
  simp only [fstL, rstL, takeUntilPair_encList, dropUntilPair_encList]
  cases remQ with
  | nil => simp [polyMulNext, hd2_encList_nil]
  | cons b bs =>
    rw [if_neg (hd2_encList_cons_ne b bs), fstB_encList_cons, rstB_encList_cons,
      listScaleModFn_spec n b hn cur, listAddModFn_spec n hn acc _, listRotRFn_spec]
    rfl

lemma polyMulNext_iter (n : ℕ) :
    ∀ (remQ acc cur : List ℕ) (j : ℕ), remQ.length ≤ j →
      (polyMulNext^[j] ⟨n, acc, cur, remQ⟩).acc = polyMulModAuxRef n acc cur remQ ∧
      (polyMulNext^[j] ⟨n, acc, cur, remQ⟩).q = [] := by
  intro remQ
  induction remQ with
  | nil =>
    intro acc cur j _
    have hfix : ∀ m, polyMulNext^[m] ⟨n, acc, cur, []⟩ = ⟨n, acc, cur, []⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply]; change polyMulNext^[m] ⟨n, acc, cur, []⟩ = _; exact ih
    rw [hfix]; simp [polyMulModAuxRef]
  | cons b bs ih =>
    intro acc cur j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [polyMulNext]
      exact ih _ _ j (by simp at hj; omega)

lemma polyMulNext_fix (st : ListAddSt) (h : st.q = []) : ∀ m, polyMulNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : polyMulNext st = st := by rcases st with ⟨n, a, p, q⟩; subst h; rfl
    rw [hst, ih]

lemma polyMulNext_bounds (n : ℕ) (hn : 0 < n) (p q : List ℕ) (hp_lt : ∀ x ∈ p, x < n) (i : ℕ) :
    let st := polyMulNext^[i] ⟨n, List.replicate p.length 0, p, q⟩
    st.n = n ∧ st.acc.length = p.length ∧ (∀ x ∈ st.acc, x ≤ n) ∧
      st.p.length = p.length ∧ (∀ x ∈ st.p, x ≤ n) ∧
      (encList st.q).length ≤ (encList q).length := by
  have hgen : ∀ (i : ℕ) (st0 : ListAddSt), st0.n = n → st0.acc.length = p.length →
      (∀ x ∈ st0.acc, x ≤ n) → st0.p.length = p.length → (∀ x ∈ st0.p, x ≤ n) →
      let st := polyMulNext^[i] st0
      st.n = n ∧ st.acc.length = p.length ∧ (∀ x ∈ st.acc, x ≤ n) ∧
        st.p.length = p.length ∧ (∀ x ∈ st.p, x ≤ n) ∧
        (encList st.q).length ≤ (encList st0.q).length := by
    intro i
    induction i with
    | zero => intro st0 h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5, le_rfl⟩
    | succ i ih =>
      intro st0 h1 h2 h3 h4 h5
      rw [Function.iterate_succ_apply]
      rcases st0 with ⟨nn, acc, cur, remQ⟩
      dsimp only at h1 h2 h3 h4 h5
      subst h1
      cases remQ with
      | nil => exact ih ⟨nn, acc, cur, []⟩ rfl h2 h3 h4 h5
      | cons b bs =>
        dsimp only [polyMulNext]
        have hlen_sc : (listScaleModRef nn b cur).length = p.length := by
          simp [listScaleModRef, h4]
        have hlen_acc' : (listAddModRef nn acc (listScaleModRef nn b cur)).length = p.length := by
          rw [listAddModRef_len nn acc _ (by omega), h2]
        have hlt_acc' : ∀ x ∈ listAddModRef nn acc (listScaleModRef nn b cur), x ≤ nn :=
          fun x hx => (listAddModRef_lt hn _ _ x hx).le
        have hlen_cur' : (listRotRRef cur).length = p.length := by rw [listRotRRef_len, h4]
        have hlt_cur' : ∀ x ∈ listRotRRef cur, x ≤ nn := fun x hx => h5 x (listRotRRef_mem cur x hx)
        have hrec := ih ⟨nn, listAddModRef nn acc (listScaleModRef nn b cur), listRotRRef cur, bs⟩
          rfl hlen_acc' hlt_acc' hlen_cur' hlt_cur'
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          hrec.2.2.2.2.2.trans (by dsimp only; rw [encList_cons_length]; omega)⟩
  exact hgen i ⟨n, List.replicate p.length 0, p, q⟩ rfl (List.length_replicate)
    (fun x hx => by rw [List.mem_replicate] at hx; omega) rfl (fun x hx => (hp_lt x hx).le)

lemma polyMulModFn_spec (n : ℕ) (hn : 0 < n) (p q : List ℕ) (hp_lt : ∀ x ∈ p, x < n) :
    polyMulModFn (encNat n ++ encList p ++ encList q) = encList (polyMulModRef p.length n p q) := by
  unfold polyMulModFn
  dsimp only
  have h1 : fstB (encNat n ++ encList p ++ encList q) = encNat n := by
    simp [List.append_assoc, takeUntilPair_encNat]
  have h2 : rstB (encNat n ++ encList p ++ encList q) = encList p ++ encList q := by
    simp [List.append_assoc, dropUntilPair_encNat]
  rw [h1, h2]
  dsimp only [fstL, rstL]
  rw [takeUntilPair_encList, dropUntilPair_encList, zerosLikeFn_spec]
  let st0 : ListAddSt := ⟨n, List.replicate p.length 0, p, q⟩
  have hprep : encNat n ++ encList (List.replicate p.length 0) ++ encList p ++ encList q =
      encListAddSt st0 := rfl
  rw [hprep]
  have hdone := polyMulNext_iter n q (List.replicate p.length 0) p q.length le_rfl
  have hfix : ∀ j, q.length ≤ j → polyMulNext^[j] st0 = polyMulNext^[q.length] st0 := by
    intro j hj
    have hsplit : j = (j - q.length) + q.length := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact polyMulNext_fix _ hdone.2 (j - q.length)
  have hk : q.length ≤ Polynomial.X.eval (encListAddSt st0).length := by
    have := encList_length_ge q
    simp only [Polynomial.eval_X, encListAddSt, st0, List.length_append]; omega
  have hiter : ∀ i, polyMulModStep^[i] (encListAddSt st0) = encListAddSt (polyMulNext^[i] st0) := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hn_i : (polyMulNext^[i] st0).n = n := (polyMulNext_bounds n hn p q hp_lt i).1
      exact polyMulNext_step_enc _ (by omega)
  have hlen : ∀ i ≤ Polynomial.X.eval (encListAddSt st0).length,
      (polyMulModStep^[i] (encListAddSt st0)).length ≤
        (Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval
          (encListAddSt st0).length := by
    intro i _
    rw [hiter i]
    have hb : (polyMulNext^[i] st0).n = n ∧ (polyMulNext^[i] st0).acc.length = p.length ∧
        (∀ x ∈ (polyMulNext^[i] st0).acc, x ≤ n) ∧
        (polyMulNext^[i] st0).p.length = p.length ∧
        (∀ x ∈ (polyMulNext^[i] st0).p, x ≤ n) ∧
        (encList (polyMulNext^[i] st0).q).length ≤ (encList q).length :=
      polyMulNext_bounds n hn p q hp_lt i
    have hacc_l : (encList (polyMulNext^[i] st0).acc).length ≤ p.length * (2 * n.size + 2) + 2 := by
      have := encList_length_le _ n hb.2.2.1; rwa [hb.2.1] at this
    have hcur_l : (encList (polyMulNext^[i] st0).p).length ≤ p.length * (2 * n.size + 2) + 2 := by
      have := encList_length_le _ n hb.2.2.2.2.1; rwa [hb.2.2.2.1] at this
    have hp_ge := encList_length_ge p
    set L0 := (encListAddSt st0).length
    have hL0_ge_p : p.length ≤ L0 := by
      simp only [L0, encListAddSt, st0, List.length_append]; omega
    have hL0_ge_n : 2 * n.size + 2 ≤ L0 := by
      simp only [L0, encListAddSt, st0, List.length_append, encNat_length]; omega
    have hmul : p.length * (2 * n.size + 2) ≤ L0 * L0 :=
      Nat.mul_le_mul hL0_ge_p hL0_ge_n
    have hmul2 : 2 * L0 * L0 = 2 * (L0 * L0) := by ring
    have hL0_ge_q : (encList q).length ≤ L0 := by
      simp only [L0, encListAddSt, st0, List.length_append]; omega
    have hn_eq : (polyMulNext^[i] st0).n.size = n.size := by rw [hb.1]
    simp only [encListAddSt, List.length_append, encNat_length, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  rw [iterCapped_eq_iterate hlen, hiter, hfix _ hk]
  simp only [encListAddSt, List.append_assoc, dropUntilPair_encNat, takeUntilPair_encList]
  exact congrArg encList hdone.1

-- `polyPowModFn`: input `encNat n ++ encList base ++ encNat e`
-- State: `encNat n ++ encList base ++ encList acc ++ encBits revE`
def polyPowModStep (s : List Bool) : List Bool :=
  let n := fstB s
  let s1 := rstB s
  let base := fstL s1
  let s2 := rstL s1
  let acc := fstL s2
  let revE := rstL s2
  if hd2 revE = [false, false] then s
  else
    let sq := polyMulModFn (n ++ acc ++ acc)
    let acc' := if hd2 revE = [true, true] then polyMulModFn (n ++ sq ++ base) else sq
    n ++ base ++ acc' ++ tl2 revE

lemma inP_polyPowModStep (L : PolyLib) : L.InP polyPowModStep := by
  have hn := L.inP_takeUntilPair false false
  have hs1 := L.inP_dropUntilPair false false
  have hbase := L.inP_comp hs1 (L.inP_takeUntilPair false true)
  have hs2 := L.inP_comp hs1 (L.inP_dropUntilPair false true)
  have hacc := L.inP_comp hs2 (L.inP_takeUntilPair false true)
  have hrevE := L.inP_comp hs2 (L.inP_dropUntilPair false true)
  have hsq := L.inP_comp (L.inP_append (L.inP_append hn hacc) hacc) (inP_polyMulModFn L)
  have hsqb := L.inP_comp (L.inP_append (L.inP_append hn hsq) hbase) (inP_polyMulModFn L)
  have hacc' := L.inP_ite_eq [true, true] (L.inP_comp hrevE L.inP_head2) hsqb hsq
  have hres := L.inP_ite_eq [false, false] (L.inP_comp hrevE L.inP_head2) L.inP_id
    (L.inP_append (L.inP_append (L.inP_append hn hbase) hacc') (L.inP_comp hrevE L.inP_drop2))
  exact L.of_eq hres (fun _ => rfl)

def polyPowModFn (s : List Bool) : List Bool :=
  let n := fstB s
  let s1 := rstB s
  let base := fstL s1
  let e := rstL s1
  let p := n ++ base ++ polyOneLikeFn (n ++ base) ++ revBitsFn e
  fstL (rstL (rstB (iterCapped polyPowModStep (Polynomial.X.eval p.length)
    ((Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval p.length) p)))

lemma inP_polyPowModFn (L : PolyLib) : L.InP polyPowModFn := by
  have hn := L.inP_takeUntilPair false false
  have hs1 := L.inP_dropUntilPair false false
  have hbase := L.inP_comp hs1 (L.inP_takeUntilPair false true)
  have he := L.inP_comp hs1 (L.inP_dropUntilPair false true)
  have hone := L.inP_comp (L.inP_append hn hbase) (inP_polyOneLikeFn L)
  have hprep := L.inP_append (L.inP_append (L.inP_append hn hbase) hone)
    (L.inP_comp he (inP_revBitsFn L))
  have hiter := L.inP_comp hprep
    (L.inP_iterPoly Polynomial.X
      (Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
      (inP_polyPowModStep L))
  have hres := L.inP_comp (L.inP_comp (L.inP_comp hiter (L.inP_dropUntilPair false false))
    (L.inP_dropUntilPair false true)) (L.inP_takeUntilPair false true)
  exact L.of_eq hres (fun _ => rfl)

structure PolyPowSt where
  n : ℕ
  base : List ℕ
  acc : List ℕ
  revE : List Bool

def encPolyPowSt (st : PolyPowSt) : List Bool :=
  encNat st.n ++ encList st.base ++ encList st.acc ++ encBits st.revE

def polyPowNext (st : PolyPowSt) : PolyPowSt :=
  match st.revE with
  | [] => st
  | b :: rest =>
    let sq := polyMulModRef st.base.length st.n st.acc st.acc
    let acc' := if b then polyMulModRef st.base.length st.n sq st.base else sq
    ⟨st.n, st.base, acc', rest⟩

lemma polyMulModRef_len (r n : ℕ) (p q : List ℕ) (hp : p.length = r) :
    (polyMulModRef r n p q).length = r := by
  unfold polyMulModRef
  have haux : ∀ (bs acc cur : List ℕ), acc.length = r → cur.length = r →
      (polyMulModAuxRef n acc cur bs).length = r := by
    intro bs; induction bs with
    | nil => intro acc _ hacc _; exact hacc
    | cons b bs ih =>
      intro acc cur hacc hcur
      refine ih _ _ ?_ (by rw [listRotRRef_len, hcur])
      rw [listAddModRef_len n acc _ (by simp [listScaleModRef, hacc, hcur]), hacc]
  exact haux q (List.replicate r 0) p List.length_replicate hp

lemma polyMulModRef_lt {r n : ℕ} (hn : 0 < n) (p q : List ℕ) :
    ∀ x ∈ polyMulModRef r n p q, x < n := by
  unfold polyMulModRef
  have haux : ∀ (bs acc cur : List ℕ), (∀ x ∈ acc, x < n) →
      ∀ x ∈ polyMulModAuxRef n acc cur bs, x < n := by
    intro bs; induction bs with
    | nil => intro acc _ hacc x hx; exact hacc x hx
    | cons _ bs ih => intro acc cur _ x hx; exact ih _ _ (listAddModRef_lt hn _ _) x hx
  exact haux q (List.replicate r 0) p (fun x hx => by rw [List.mem_replicate] at hx; omega)

lemma polyOneRef_len (r n : ℕ) : (polyOneRef r n).length = r := by
  cases r <;> simp [polyOneRef]

lemma polyOneRef_lt {r n : ℕ} (hn : 0 < n) : ∀ x ∈ polyOneRef r n, x < n := by
  cases r with
  | zero => intro x hx; simp [polyOneRef] at hx
  | succ r' =>
    intro x hx
    simp only [polyOneRef, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩
    · exact Nat.mod_lt 1 hn
    · exact hn

lemma polyPowNext_step_enc (st : PolyPowSt) (hn : 0 < st.n)
    (hlen : st.acc.length = st.base.length) (hacc : ∀ x ∈ st.acc, x < st.n) :
    polyPowModStep (encPolyPowSt st) = encPolyPowSt (polyPowNext st) := by
  rcases st with ⟨n, base, acc, revE⟩
  dsimp only at hn hlen hacc
  unfold polyPowModStep
  dsimp only [encPolyPowSt]
  have h1 : fstB (encNat n ++ encList base ++ encList acc ++ encBits revE) = encNat n := by
    simp [List.append_assoc, takeUntilPair_encNat]
  have h2 : rstB (encNat n ++ encList base ++ encList acc ++ encBits revE) =
      encList base ++ encList acc ++ encBits revE := by
    simp [List.append_assoc, dropUntilPair_encNat]
  rw [h1, h2]
  have h3 : fstL (encList base ++ encList acc ++ encBits revE) = encList base := by
    simp [List.append_assoc, takeUntilPair_encList]
  have h4 : rstL (encList base ++ encList acc ++ encBits revE) = encList acc ++ encBits revE := by
    simp [List.append_assoc, dropUntilPair_encList]
  rw [h3, h4]
  simp only [fstL, rstL, takeUntilPair_encList, dropUntilPair_encList]
  cases revE with
  | nil => simp [polyPowNext, hd2_encBits_nil]
  | cons b rest =>
    have hsq_eq : polyMulModFn (encNat n ++ encList acc ++ encList acc) =
        encList (polyMulModRef base.length n acc acc) := by
      rw [polyMulModFn_spec n hn acc acc hacc, hlen]
    have hsq_len : (polyMulModRef base.length n acc acc).length = base.length :=
      polyMulModRef_len base.length n acc acc hlen
    have hsq_lt : ∀ x ∈ polyMulModRef base.length n acc acc, x < n :=
      polyMulModRef_lt hn acc acc
    cases b with
    | false =>
      simp only [hd2_encBits_cons, tl2_encBits_cons, List.cons.injEq, Bool.true_eq_false,
        false_and, ↓reduceIte, Bool.false_eq_true, and_false, hsq_eq, polyPowNext]
    | true =>
      have hmul_eq : polyMulModFn (encNat n ++ encList (polyMulModRef base.length n acc acc) ++ encList base) =
          encList (polyMulModRef base.length n (polyMulModRef base.length n acc acc) base) := by
        rw [polyMulModFn_spec n hn _ base hsq_lt, hsq_len]
      simp only [hd2_encBits_cons, tl2_encBits_cons, List.cons.injEq, Bool.true_eq_false,
        false_and, ↓reduceIte, and_self, hsq_eq, hmul_eq, polyPowNext]

def foldPolyPow (n : ℕ) (base : List ℕ) : List Bool → List ℕ → List ℕ
  | [], acc => acc
  | b :: rest, acc =>
    let sq := polyMulModRef base.length n acc acc
    foldPolyPow n base rest (if b then polyMulModRef base.length n sq base else sq)

lemma foldPolyPow_append (n : ℕ) (base : List ℕ) (l₁ l₂ : List Bool) (acc : List ℕ) :
    foldPolyPow n base (l₁ ++ l₂) acc = foldPolyPow n base l₂ (foldPolyPow n base l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons b t ih => simp only [List.cons_append, foldPolyPow, ih]

lemma foldPolyPow_reverse_eq_bits (n : ℕ) (base : List ℕ) (bs : List Bool) :
    foldPolyPow n base bs.reverse (polyOneRef base.length n) = polyPowBitsRef base.length n base bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, foldPolyPow_append, ih]
    rfl

lemma polyPowNext_iter (n : ℕ) (base : List ℕ) :
    ∀ (revE : List Bool) (acc : List ℕ) (j : ℕ), revE.length ≤ j →
      (polyPowNext^[j] ⟨n, base, acc, revE⟩).acc = foldPolyPow n base revE acc ∧
      (polyPowNext^[j] ⟨n, base, acc, revE⟩).revE = [] := by
  intro revE
  induction revE with
  | nil =>
    intro acc j _
    have hfix : ∀ m, polyPowNext^[m] ⟨n, base, acc, []⟩ = ⟨n, base, acc, []⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply]; change polyPowNext^[m] ⟨n, base, acc, []⟩ = _; exact ih
    rw [hfix]; simp [foldPolyPow]
  | cons b rest ih =>
    intro acc j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [polyPowNext, foldPolyPow]
      exact ih _ j (by simp at hj; omega)

lemma polyPowNext_fix (st : PolyPowSt) (h : st.revE = []) : ∀ m, polyPowNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : polyPowNext st = st := by rcases st with ⟨n, b, a, r⟩; subst h; rfl
    rw [hst, ih]

lemma polyPowNext_bounds (n : ℕ) (hn : 0 < n) (base : List ℕ) (revE : List Bool) (i : ℕ) :
    let st := polyPowNext^[i] ⟨n, base, polyOneRef base.length n, revE⟩
    st.n = n ∧ st.base = base ∧ st.acc.length = base.length ∧ (∀ x ∈ st.acc, x < n) ∧
      st.revE.length ≤ revE.length := by
  induction i with
  | zero => exact ⟨rfl, rfl, polyOneRef_len _ _, polyOneRef_lt hn, le_rfl⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : polyPowNext^[i] ⟨n, base, polyOneRef base.length n, revE⟩ with ⟨nn, bb, acc, rr⟩
    rw [hp] at ih
    dsimp only at ih
    cases rr with
    | nil => exact ih
    | cons b rest =>
      dsimp only [polyPowNext]
      have hsq_len : (polyMulModRef bb.length nn acc acc).length = base.length := by
        rw [ih.2.1]; exact polyMulModRef_len base.length nn acc acc ih.2.2.1
      have hsq_lt : ∀ x ∈ polyMulModRef bb.length nn acc acc, x < n := by
        rw [ih.1]; exact polyMulModRef_lt hn acc acc
      refine ⟨ih.1, ih.2.1, ?_, ?_, by have := ih.2.2.2.2; simp at this; omega⟩
      · cases b
        · simpa using hsq_len
        · simp only [↓reduceIte, ih.2.1]
          exact polyMulModRef_len base.length nn _ base (by rwa [ih.2.1] at hsq_len)
      · cases b
        · simpa using hsq_lt
        · simp only [↓reduceIte, ih.1]
          exact polyMulModRef_lt hn _ bb

lemma polyPowModFn_spec (n : ℕ) (hn : 0 < n) (base : List ℕ) (e : ℕ) :
    polyPowModFn (encNat n ++ encList base ++ encNat e) =
      encList (polyPowModRef base.length n base e) := by
  unfold polyPowModFn polyPowModRef
  dsimp only
  have h1 : fstB (encNat n ++ encList base ++ encNat e) = encNat n := by
    simp [List.append_assoc, takeUntilPair_encNat]
  have h2 : rstB (encNat n ++ encList base ++ encNat e) = encList base ++ encNat e := by
    simp [List.append_assoc, dropUntilPair_encNat]
  rw [h1, h2]
  dsimp only [fstL, rstL]
  rw [takeUntilPair_encList, dropUntilPair_encList, polyOneLikeFn_spec,
    encNat_eq_encBits e, revBitsFn_spec]
  let st0 : PolyPowSt := ⟨n, base, polyOneRef base.length n, (Nat.bits e).reverse⟩
  have hprep : encNat n ++ encList base ++ encList (polyOneRef base.length n) ++
      encBits (Nat.bits e).reverse = encPolyPowSt st0 := rfl
  rw [hprep]
  let k := (Nat.bits e).length
  have hdone := polyPowNext_iter n base (Nat.bits e).reverse (polyOneRef base.length n) k (by simp [k])
  have hfix : ∀ j, k ≤ j → polyPowNext^[j] st0 = polyPowNext^[k] st0 := by
    intro j hj
    have hsplit : j = (j - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact polyPowNext_fix _ hdone.2 (j - k)
  have hk : k ≤ Polynomial.X.eval (encPolyPowSt st0).length := by
    simp only [k, Polynomial.eval_X, encPolyPowSt, st0, List.length_append, encBits_length,
      List.length_reverse]
    omega
  have hiter : ∀ i, polyPowModStep^[i] (encPolyPowSt st0) = encPolyPowSt (polyPowNext^[i] st0) := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hb : (polyPowNext^[i] st0).n = n ∧ (polyPowNext^[i] st0).base = base ∧
          (polyPowNext^[i] st0).acc.length = base.length ∧ (∀ x ∈ (polyPowNext^[i] st0).acc, x < n) ∧
          (polyPowNext^[i] st0).revE.length ≤ (Nat.bits e).reverse.length :=
        polyPowNext_bounds n hn base (Nat.bits e).reverse i
      exact polyPowNext_step_enc _ (by omega) (by rw [hb.2.1]; exact hb.2.2.1)
        (fun x hx => by rw [hb.1]; exact hb.2.2.2.1 x hx)
  have hlen : ∀ i ≤ Polynomial.X.eval (encPolyPowSt st0).length,
      (polyPowModStep^[i] (encPolyPowSt st0)).length ≤
        (Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 20).eval
          (encPolyPowSt st0).length := by
    intro i _
    rw [hiter i]
    have hb : (polyPowNext^[i] st0).n = n ∧ (polyPowNext^[i] st0).base = base ∧
        (polyPowNext^[i] st0).acc.length = base.length ∧ (∀ x ∈ (polyPowNext^[i] st0).acc, x < n) ∧
        (polyPowNext^[i] st0).revE.length ≤ (Nat.bits e).reverse.length :=
      polyPowNext_bounds n hn base (Nat.bits e).reverse i
    have hacc_l : (encList (polyPowNext^[i] st0).acc).length ≤ base.length * (2 * n.size + 2) + 2 := by
      have := encList_length_le _ n (fun x hx => (hb.2.2.2.1 x hx).le)
      rwa [hb.2.2.1] at this
    have hb_ge := encList_length_ge base
    set L0 := (encPolyPowSt st0).length
    have hL0_ge_b : base.length ≤ L0 := by
      simp only [L0, encPolyPowSt, st0, List.length_append]; omega
    have hL0_ge_n : 2 * n.size + 2 ≤ L0 := by
      simp only [L0, encPolyPowSt, st0, List.length_append, encNat_length]; omega
    have hmul : base.length * (2 * n.size + 2) ≤ L0 * L0 :=
      Nat.mul_le_mul hL0_ge_b hL0_ge_n
    have hmul2 : 2 * L0 * L0 = 2 * (L0 * L0) := by ring
    have hL0_ge_base : (encList base).length ≤ L0 := by
      simp only [L0, encPolyPowSt, st0, List.length_append]; omega
    have hL0_ge_rev : 2 * (Nat.bits e).length + 2 ≤ L0 := by
      simp only [L0, encPolyPowSt, st0, List.length_append, encBits_length, List.length_reverse]; omega
    have hn_eq : (polyPowNext^[i] st0).n.size = n.size := by rw [hb.1]
    have hrev_le : (polyPowNext^[i] st0).revE.length ≤ (Nat.bits e).length := by
      simpa using hb.2.2.2.2
    simp only [encPolyPowSt, List.length_append, encNat_length, encBits_length, hb.2.1,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  rw [iterCapped_eq_iterate hlen, hiter, hfix _ hk]
  simp only [encPolyPowSt, List.append_assoc, dropUntilPair_encNat, dropUntilPair_encList,
    takeUntilPair_encList]
  rw [hdone.1, foldPolyPow_reverse_eq_bits]

-- 5e. `polyXAddFn`, `polyXPowAddFn`, `listEqFn`

def polyXAddFn (s : List Bool) : List Bool :=
  let n := fieldN 0 s
  let r := fieldN 1 s
  let a := fieldN 2 s
  if r = encNat 0 then encList []
  else if r = encNat 1 then binModFn (binAddFn (a ++ encNat 1) ++ n) ++ encList []
  else binModFn (a ++ n) ++ binModFn (encNat 1 ++ n) ++ zerosListFn (n ++ binSubFn (r ++ encNat 2))

lemma inP_polyXAddFn (L : PolyLib) : L.InP polyXAddFn := by
  have hn := inP_fieldN L 0
  have hr := inP_fieldN L 1
  have ha := inP_fieldN L 2
  have h1 := L.inP_append
    (L.inP_comp (L.inP_append (L.inP_comp (L.inP_append ha (L.inP_const (encNat 1))) (inP_binAddFn L)) hn)
      (inP_binModFn L))
    (L.inP_const (encList []))
  have h2 := L.inP_append
    (L.inP_append
      (L.inP_comp (L.inP_append ha hn) (inP_binModFn L))
      (L.inP_comp (L.inP_append (L.inP_const (encNat 1)) hn) (inP_binModFn L)))
    (L.inP_comp (L.inP_append hn (L.inP_comp (L.inP_append hr (L.inP_const (encNat 2))) (inP_binSubFn L)))
      (inP_zerosListFn L))
  have hres := L.inP_ite_eq (encNat 0) hr (L.inP_const (encList []))
    (L.inP_ite_eq (encNat 1) hr h1 h2)
  exact L.of_eq hres (fun _ => rfl)

lemma polyXAddFn_spec (n r a : ℕ) (hr : r ≤ aksRMaxRef n.size) :
    polyXAddFn (encNat n ++ encNat r ++ encNat a) = encList (polyXAddRef r n a) := by
  unfold polyXAddFn
  dsimp only
  have hf0 : fieldN 0 (encNat n ++ encNat r ++ encNat a) = encNat n := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
  have hf1 : fieldN 1 (encNat n ++ encNat r ++ encNat a) = encNat r := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encNat n ++ encNat r ++ encNat a) = encNat a := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat_self, dropUntilPair_encNat]
  rw [hf0, hf1, hf2]
  rcases r with _ | _ | r'
  · simp [polyXAddRef]
  · simp [polyXAddRef, encNat_eq_iff, binAddFn_spec, binModFn_spec, encList_cons]
  · simp only [encNat_eq_iff, Nat.succ_ne_zero, show r' + 2 ≠ 1 by omega, ↓reduceIte,
      binModFn_spec, binSubFn_spec, show r' + 2 - 2 = r' by omega]
    rw [zerosListFn_spec n r' (by omega)]
    simp [polyXAddRef, encList_cons, List.append_assoc]

-- `polyXPowAddFn`: `encNat n ++ encNat r ++ encNat a ++ encNat e ↦ encList (polyXPowAddRef r n a e)`
-- State: `encNat n ++ encNat remI ++ encNat a ++ encNat k ++ encList acc`
def polyXPowAddStep (s : List Bool) : List Bool :=
  let n := fieldN 0 s
  let remI := fieldN 1 s
  let a := fieldN 2 s
  let k := fieldN 3 s
  let acc := dropN 4 s
  if remI = encNat 0 then s
  else
    let i := binSubFn (remI ++ encNat 1)
    let c1 := if i = encNat 0 then a else encNat 0
    let c2 := if binEqFn (i ++ k) = encNat 1 then encNat 1 else encNat 0
    let v := binModFn (binAddFn (c1 ++ c2) ++ n)
    n ++ i ++ a ++ k ++ (v ++ acc)

lemma inP_polyXPowAddStep (L : PolyLib) : L.InP polyXPowAddStep := by
  have hn := inP_fieldN L 0
  have hrem := inP_fieldN L 1
  have ha := inP_fieldN L 2
  have hk := inP_fieldN L 3
  have hacc := inP_dropN L 4
  have hi := L.inP_comp (L.inP_append hrem (L.inP_const (encNat 1))) (inP_binSubFn L)
  have hc1 := L.inP_ite_eq (encNat 0) hi ha (L.inP_const (encNat 0))
  have hc2 := L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hi hk) (inP_binEqFn L))
    (L.inP_const (encNat 1)) (L.inP_const (encNat 0))
  have hv := L.inP_comp (L.inP_append (L.inP_comp (L.inP_append hc1 hc2) (inP_binAddFn L)) hn)
    (inP_binModFn L)
  have hres := L.inP_ite_eq (encNat 0) hrem L.inP_id
    (L.inP_append (L.inP_append (L.inP_append (L.inP_append hn hi) ha) hk) (L.inP_append hv hacc))
  exact L.of_eq hres (fun _ => rfl)

def polyXPowAddFn (s : List Bool) : List Bool :=
  let n := fieldN 0 s
  let r := fieldN 1 s
  let a := fieldN 2 s
  let e := fieldN 3 s
  let k := binModFn (e ++ r)
  let p := n ++ r ++ a ++ k ++ encList []
  dropN 4 (iterCapped polyXPowAddStep (polyRMaxBound.eval p.length)
    ((Polynomial.X * polyRMaxBound + Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval p.length) p)

lemma inP_polyXPowAddFn (L : PolyLib) : L.InP polyXPowAddFn := by
  have hn := inP_fieldN L 0
  have hr := inP_fieldN L 1
  have ha := inP_fieldN L 2
  have he := inP_fieldN L 3
  have hk := L.inP_comp (L.inP_append he hr) (inP_binModFn L)
  have hprep := L.inP_append (L.inP_append (L.inP_append (L.inP_append hn hr) ha) hk)
    (L.inP_const (encList []))
  have hiter := L.inP_comp hprep
    (L.inP_iterPoly polyRMaxBound
      (Polynomial.X * polyRMaxBound + Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
      (inP_polyXPowAddStep L))
  exact L.of_eq (L.inP_comp hiter (inP_dropN L 4)) (fun _ => rfl)

structure XPowAddSt where
  n : ℕ
  remI : ℕ
  a : ℕ
  k : ℕ
  acc : List ℕ

def encXPowAddSt (st : XPowAddSt) : List Bool :=
  encNat st.n ++ encNat st.remI ++ encNat st.a ++ encNat st.k ++ encList st.acc

def xPowAddNext (st : XPowAddSt) : XPowAddSt :=
  match st.remI with
  | 0 => st
  | i + 1 =>
    let v := ((if i = 0 then st.a else 0) + (if i = st.k then 1 else 0)) % st.n
    ⟨st.n, i, st.a, st.k, v :: st.acc⟩

lemma xPowAddNext_step_enc (st : XPowAddSt) :
    polyXPowAddStep (encXPowAddSt st) = encXPowAddSt (xPowAddNext st) := by
  rcases st with ⟨n, remI, a, k, acc⟩
  unfold polyXPowAddStep
  dsimp only [encXPowAddSt]
  have h0 : fieldN 0 (encNat n ++ encNat remI ++ encNat a ++ encNat k ++ encList acc) = encNat n := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
  have h1 : fieldN 1 (encNat n ++ encNat remI ++ encNat a ++ encNat k ++ encList acc) = encNat remI := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have h2 : fieldN 2 (encNat n ++ encNat remI ++ encNat a ++ encNat k ++ encList acc) = encNat a := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have h3 : fieldN 3 (encNat n ++ encNat remI ++ encNat a ++ encNat k ++ encList acc) = encNat k := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have h4 : dropN 4 (encNat n ++ encNat remI ++ encNat a ++ encNat k ++ encList acc) = encList acc := by
    simp [dropN, List.append_assoc, dropUntilPair_encNat]
  rw [h0, h1, h2, h3, h4]
  cases remI with
  | zero => simp [xPowAddNext]
  | succ i =>
    simp only [encNat_eq_iff, Nat.succ_ne_zero, ↓reduceIte, binSubFn_spec, Nat.add_sub_cancel,
      binEqFn_spec]
    by_cases hi0 : i = 0 <;> by_cases hik : i = k <;>
      simp_all [binAddFn_spec, binModFn_spec, xPowAddNext, encList_cons]

lemma xPowAddNext_iter (n a k : ℕ) :
    ∀ (remI : ℕ) (acc : List ℕ) (j : ℕ), remI ≤ j →
      xPowAddNext^[j] ⟨n, remI, a, k, acc⟩ =
        ⟨n, 0, a, k, (List.range remI).map (fun i =>
          ((if i = 0 then a else 0) + (if i = k then 1 else 0)) % n) ++ acc⟩ := by
  intro remI
  induction remI with
  | zero =>
    intro acc j _
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      change xPowAddNext^[j] ⟨n, 0, a, k, acc⟩ = _
      exact ih (by simp)
  | succ i ih =>
    intro acc j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]; dsimp only [xPowAddNext]
      rw [ih _ j (by omega), List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]

lemma xPowAddNext_bounds (n r a k : ℕ) (hn : 0 < n) (i : ℕ) :
    let st := xPowAddNext^[i] ⟨n, r, a, k, []⟩
    st.n = n ∧ st.remI ≤ r ∧ st.a = a ∧ st.k = k ∧
      (∀ x ∈ st.acc, x ≤ n) ∧ st.acc.length ≤ r ∧ st.remI + st.acc.length = r := by
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : xPowAddNext^[i] ⟨n, r, a, k, []⟩ with ⟨nn, rm, aa, kk, acc⟩
    rw [hp] at ih
    dsimp only at ih
    cases rm with
    | zero => exact ih
    | succ m =>
      dsimp only [xPowAddNext]
      refine ⟨ih.1, by omega, ih.2.2.1, ih.2.2.2.1, fun x hx => ?_, by simp; omega, by simp; omega⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ih.1]; exact (Nat.mod_lt _ hn).le
      · exact ih.2.2.2.2.1 x hx

lemma polyXPowAddFn_spec (n r a e : ℕ) (hn : 0 < n) (hr : r ≤ aksRMaxRef n.size) :
    polyXPowAddFn (encNat n ++ encNat r ++ encNat a ++ encNat e) =
      encList (polyXPowAddRef r n a e) := by
  unfold polyXPowAddFn polyXPowAddRef
  dsimp only
  have hf0 : fieldN 0 (encNat n ++ encNat r ++ encNat a ++ encNat e) = encNat n := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
  have hf1 : fieldN 1 (encNat n ++ encNat r ++ encNat a ++ encNat e) = encNat r := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encNat n ++ encNat r ++ encNat a ++ encNat e) = encNat a := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encNat n ++ encNat r ++ encNat a ++ encNat e) = encNat e := by
    simp [fieldN, dropN, List.append_assoc, takeUntilPair_encNat_self, dropUntilPair_encNat]
  rw [hf0, hf1, hf2, hf3, binModFn_spec]
  let st0 : XPowAddSt := ⟨n, r, a, e % r, []⟩
  have hprep : encNat n ++ encNat r ++ encNat a ++ encNat (e % r) ++ encList [] = encXPowAddSt st0 := rfl
  rw [hprep]
  have hr_le : r ≤ polyRMaxBound.eval (encXPowAddSt st0).length := by
    have h1 := aksRMaxRef_le_polyRMaxBound n.size (encXPowAddSt st0).length
      (by simp [encXPowAddSt, st0, encNat_length, encList_nil]; omega)
    omega
  have hrun := iterP_spec encXPowAddSt polyRMaxBound
    (Polynomial.X * polyRMaxBound + Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
    polyXPowAddStep xPowAddNext xPowAddNext_step_enc st0 r hr_le
    (fun j hj => by rw [xPowAddNext_iter n a (e % r) r [] j hj, xPowAddNext_iter n a (e % r) r [] r le_rfl])
    (fun i _ => by
      have hb : (xPowAddNext^[i] st0).n = n ∧ (xPowAddNext^[i] st0).remI ≤ r ∧
          (xPowAddNext^[i] st0).a = a ∧ (xPowAddNext^[i] st0).k = e % r ∧
          (∀ x ∈ (xPowAddNext^[i] st0).acc, x ≤ n) ∧ (xPowAddNext^[i] st0).acc.length ≤ r ∧
          (xPowAddNext^[i] st0).remI + (xPowAddNext^[i] st0).acc.length = r :=
        xPowAddNext_bounds n r a (e % r) hn i
      have hacc_l : (encList (xPowAddNext^[i] st0).acc).length ≤
          (xPowAddNext^[i] st0).acc.length * (2 * n.size + 2) + 2 :=
        encList_length_le _ n hb.2.2.2.2.1
      set L0 := (encXPowAddSt st0).length
      have hL0_ge_n : 2 * n.size + 2 ≤ L0 := by
        simp only [L0, encXPowAddSt, st0, List.length_append, encNat_length]; omega
      have hmul : (xPowAddNext^[i] st0).acc.length * (2 * n.size + 2) ≤
          L0 * polyRMaxBound.eval L0 := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul hL0_ge_n (hb.2.2.2.2.2.1.trans hr_le)
      have h1 : (xPowAddNext^[i] st0).n.size = n.size := by rw [hb.1]
      have h2 : (xPowAddNext^[i] st0).remI.size ≤ r.size := Nat.size_le_size hb.2.1
      have h3 : (xPowAddNext^[i] st0).a.size = a.size := by rw [hb.2.2.1]
      have h4 : (xPowAddNext^[i] st0).k.size = (e % r).size := by rw [hb.2.2.2.1]
      have hlen0 : L0 = (2 * n.size + 2) + (2 * r.size + 2) +
          (2 * a.size + 2) + (2 * (e % r).size + 2) + 2 := by
        simp [L0, encXPowAddSt, st0, encNat_length, encList_nil]; ring
      simp only [encXPowAddSt, List.length_append, encNat_length, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  rw [hrun, xPowAddNext_iter n a (e % r) r [] r le_rfl]
  simp [encXPowAddSt, dropN, List.append_assoc, dropUntilPair_encNat]

-- `listEqFn`: `encList l₁ ++ encList l₂ ↦ encNat (if l₁ = l₂ then 1 else 0)`
def listEqStep (s : List Bool) : List Bool :=
  let eqF := fstB s
  let s1 := rstB s
  let l1 := fstL s1
  let l2 := rstL s1
  if eqF = encNat 0 then s
  else if hd2 l1 = [false, true] then
    if hd2 l2 = [false, true] then s
    else encNat 0 ++ encList [] ++ encList []
  else if hd2 l2 = [false, true] then
    encNat 0 ++ encList [] ++ encList []
  else if binEqFn (fstB l1 ++ fstB l2) = encNat 1 then
    encNat 1 ++ rstB l1 ++ rstB l2
  else
    encNat 0 ++ encList [] ++ encList []

lemma inP_listEqStep (L : PolyLib) : L.InP listEqStep := by
  have heqF := L.inP_takeUntilPair false false
  have hs1 := L.inP_dropUntilPair false false
  have hl1 := L.inP_comp hs1 (L.inP_takeUntilPair false true)
  have hl2 := L.inP_comp hs1 (L.inP_dropUntilPair false true)
  have hfail := L.inP_const (encNat 0 ++ encList [] ++ encList [])
  have hnext := L.inP_append
    (L.inP_append (L.inP_const (encNat 1)) (L.inP_comp hl1 (L.inP_dropUntilPair false false)))
    (L.inP_comp hl2 (L.inP_dropUntilPair false false))
  have hcmp := L.inP_comp
    (L.inP_append (L.inP_comp hl1 (L.inP_takeUntilPair false false))
      (L.inP_comp hl2 (L.inP_takeUntilPair false false)))
    (inP_binEqFn L)
  have hres := L.inP_ite_eq (encNat 0) heqF L.inP_id
    (L.inP_ite_eq [false, true] (L.inP_comp hl1 L.inP_head2)
      (L.inP_ite_eq [false, true] (L.inP_comp hl2 L.inP_head2) L.inP_id hfail)
      (L.inP_ite_eq [false, true] (L.inP_comp hl2 L.inP_head2) hfail
        (L.inP_ite_eq (encNat 1) hcmp hnext hfail)))
  exact L.of_eq hres (fun _ => rfl)

def listEqFn (s : List Bool) : List Bool :=
  let p := encNat 1 ++ s
  fstB (iterCapped listEqStep (Polynomial.X.eval p.length)
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 12).eval p.length) p)

lemma inP_listEqFn (L : PolyLib) : L.InP listEqFn := by
  have hres := L.inP_comp
    (L.inP_comp (L.inP_append (L.inP_const (encNat 1)) L.inP_id)
      (L.inP_iterPoly Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
        (inP_listEqStep L)))
    (L.inP_takeUntilPair false false)
  exact L.of_eq hres (fun _ => rfl)

def listEqNext : ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ
  | (0, l1, l2) => (0, l1, l2)
  | (e + 1, [], []) => (e + 1, [], [])
  | (_ + 1, [], _ :: _) => (0, [], [])
  | (_ + 1, _ :: _, []) => (0, [], [])
  | (_ + 1, a :: as, b :: bs) => if a = b then (1, as, bs) else (0, [], [])

lemma listEqNext_iter :
    ∀ (l1 l2 : List ℕ) (j : ℕ), l1.length + 1 ≤ j →
      listEqNext^[j] (1, l1, l2) = (if l1 = l2 then 1 else 0, [], []) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 j hj
    cases l2 with
    | nil =>
      have hfix : ∀ m, listEqNext^[m] (1, [], []) = (1, [], []) := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply]; change listEqNext^[m] (1, [], []) = _; exact ih
      rw [hfix]; simp
    | cons b bs =>
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [Function.iterate_succ_apply]; dsimp only [listEqNext]
        have hfix : ∀ m, listEqNext^[m] (0, [], []) = (0, [], []) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply]; change listEqNext^[m] (0, [], []) = _; exact ih
        rw [hfix]; simp
  | cons a as ih =>
    intro l2 j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply]
      cases l2 with
      | nil =>
        dsimp only [listEqNext]
        have hfix : ∀ m, listEqNext^[m] (0, [], []) = (0, [], []) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih0 => rw [Function.iterate_succ_apply]; change listEqNext^[m] (0, [], []) = _; exact ih0
        rw [hfix]; simp
      | cons b bs =>
        dsimp only [listEqNext]
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, ih bs j (by simp at hj; omega)]
          simp
        · rw [if_neg hab]
          have hfix : ∀ m, listEqNext^[m] (0, [], []) = (0, [], []) := by
            intro m; induction m with
            | zero => rfl
            | succ m ih0 => rw [Function.iterate_succ_apply]; change listEqNext^[m] (0, [], []) = _; exact ih0
          rw [hfix]; simp [hab]

lemma listEqNext_len (l1 l2 : List ℕ) (i : ℕ) :
    let st := listEqNext^[i] (1, l1, l2)
    st.1 ≤ 1 ∧ (encList st.2.1).length ≤ (encList l1).length ∧
      (encList st.2.2).length ≤ (encList l2).length := by
  have hgen : ∀ (i : ℕ) (e : ℕ) (xs ys : List ℕ), e ≤ 1 →
      let st := listEqNext^[i] (e, xs, ys)
      st.1 ≤ 1 ∧ (encList st.2.1).length ≤ (encList xs).length ∧
        (encList st.2.2).length ≤ (encList ys).length := by
    intro i; induction i with
    | zero => intro e xs ys he; exact ⟨he, le_rfl, le_rfl⟩
    | succ i ih =>
      intro e xs ys he
      rw [Function.iterate_succ_apply]
      cases e with
      | zero => exact ih 0 xs ys (by omega)
      | succ e' =>
        have hnil_x : (encList []).length ≤ (encList xs).length := by
          have := encList_length_ge xs; simp [encList_nil]; omega
        have hnil_y : (encList []).length ≤ (encList ys).length := by
          have := encList_length_ge ys; simp [encList_nil]; omega
        cases xs with
        | nil =>
          cases ys with
          | nil => exact ih (e' + 1) [] [] he
          | cons b bs =>
            dsimp only [listEqNext]
            have h := ih 0 [] [] (by omega)
            exact ⟨h.1, h.2.1.trans hnil_x, h.2.2.trans hnil_y⟩
        | cons a as =>
          cases ys with
          | nil =>
            dsimp only [listEqNext]
            have h := ih 0 [] [] (by omega)
            exact ⟨h.1, h.2.1.trans hnil_x, h.2.2.trans hnil_y⟩
          | cons b bs =>
            dsimp only [listEqNext]
            by_cases hab : a = b
            · rw [if_pos hab]
              have h := ih 1 as bs le_rfl
              exact ⟨h.1, h.2.1.trans (by rw [encList_cons_length]; omega),
                h.2.2.trans (by rw [encList_cons_length]; omega)⟩
            · rw [if_neg hab]
              have h := ih 0 [] [] (by omega)
              exact ⟨h.1, h.2.1.trans hnil_x, h.2.2.trans hnil_y⟩
  exact hgen i 1 l1 l2 le_rfl

lemma listEqFn_spec (l1 l2 : List ℕ) :
    listEqFn (encList l1 ++ encList l2) = encNat (if l1 = l2 then 1 else 0) := by
  unfold listEqFn
  dsimp only
  let encSt : ℕ × List ℕ × List ℕ → List Bool := fun p => encNat p.1 ++ encList p.2.1 ++ encList p.2.2
  have hstep : ∀ p, listEqStep (encSt p) = encSt (listEqNext p) := by
    rintro ⟨e, xs, ys⟩
    unfold listEqStep
    dsimp only [encSt]
    have h1 : fstB (encNat e ++ encList xs ++ encList ys) = encNat e := by
      simp [List.append_assoc, takeUntilPair_encNat]
    have h2 : rstB (encNat e ++ encList xs ++ encList ys) = encList xs ++ encList ys := by
      simp [List.append_assoc, dropUntilPair_encNat]
    rw [h1, h2]
    simp only [fstL, rstL, takeUntilPair_encList, dropUntilPair_encList]
    cases e with
    | zero => simp [listEqNext]
    | succ e' =>
      rw [if_neg (by rw [encNat_eq_iff]; omega)]
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [listEqNext, hd2_encList_nil]
        | cons b bs =>
          rw [if_pos hd2_encList_nil, if_neg (hd2_encList_cons_ne b bs)]
          rfl
      | cons a as =>
        cases ys with
        | nil =>
          rw [if_neg (hd2_encList_cons_ne a as), if_pos hd2_encList_nil]
          rfl
        | cons b bs =>
          rw [if_neg (hd2_encList_cons_ne a as), if_neg (hd2_encList_cons_ne b bs),
            fstB_encList_cons, fstB_encList_cons, rstB_encList_cons, rstB_encList_cons,
            binEqFn_spec]
          by_cases hab : a = b
          · simp [hab, listEqNext]
          · simp [hab, encNat_eq_iff, listEqNext]
  have hprep : encNat 1 ++ (encList l1 ++ encList l2) = encSt (1, l1, l2) := by
    simp [encSt, List.append_assoc]
  rw [hprep]
  have hk : l1.length + 1 ≤ Polynomial.X.eval (encSt (1, l1, l2)).length := by
    have := encList_length_ge l1
    simp only [Polynomial.eval_X, encSt, List.length_append, encNat_length]; omega
  have hrun := iterP_spec encSt Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
    listEqStep listEqNext hstep (1, l1, l2) (l1.length + 1) hk
    (fun j hj => by rw [listEqNext_iter l1 l2 j hj, listEqNext_iter l1 l2 (l1.length + 1) le_rfl])
    (fun i _ => by
      have hb := listEqNext_len l1 l2 i
      dsimp only at hb
      have h1 : (listEqNext^[i] (1, l1, l2)).1.size ≤ 1 := by
        have : (1 : ℕ).size = 1 := by decide
        exact (Nat.size_le_size hb.1).trans this.le
      set L0 := (encSt (1, l1, l2)).length
      have hlen0 : L0 = (2 * (Nat.size 1) + 2) + (encList l1).length + (encList l2).length := by
        simp [L0, encSt, encNat_length]
      simp only [encSt, List.length_append, encNat_length, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  rw [hrun, listEqNext_iter l1 l2 (l1.length + 1) le_rfl]
  simp [encSt, List.append_assoc, takeUntilPair_encNat]

-- Section 6: `aksPolyLoopFn` and `aksCheckFn`

-- State: `Loop4St` = `(ok, n, r, a)`
def aksPolyLoopStep (s : List Bool) : List Bool :=
  let ok := fieldN 0 s
  let n := fieldN 1 s
  let r := fieldN 2 s
  let a := fieldN 3 s
  if ok = encNat 0 then s
  else if binLtFn (r ++ a) = encNat 1 then s
  else
    let lhs := polyPowModFn (n ++ polyXAddFn (n ++ r ++ a) ++ n)
    let rhs := polyXPowAddFn (n ++ r ++ a ++ n)
    if listEqFn (lhs ++ rhs) = encNat 1 then
      encNat 1 ++ n ++ r ++ binAddFn (a ++ encNat 1)
    else
      encNat 0 ++ n ++ r ++ a

lemma inP_aksPolyLoopStep (L : PolyLib) : L.InP aksPolyLoopStep := by
  have hok := inP_fieldN L 0
  have hn := inP_fieldN L 1
  have hr := inP_fieldN L 2
  have ha := inP_fieldN L 3
  have hxadd := L.inP_comp (L.inP_append (L.inP_append hn hr) ha) (inP_polyXAddFn L)
  have hlhs := L.inP_comp (L.inP_append (L.inP_append hn hxadd) hn) (inP_polyPowModFn L)
  have hrhs := L.inP_comp (L.inP_append (L.inP_append (L.inP_append hn hr) ha) hn) (inP_polyXPowAddFn L)
  have hcont := L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 1)) hn) hr)
    (L.inP_comp (L.inP_append ha (L.inP_const (encNat 1))) (inP_binAddFn L))
  have hfail := L.inP_append (L.inP_append (L.inP_append (L.inP_const (encNat 0)) hn) hr) ha
  have hres := L.inP_ite_eq (encNat 0) hok L.inP_id
    (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hr ha) (inP_binLtFn L)) L.inP_id
      (L.inP_ite_eq (encNat 1) (L.inP_comp (L.inP_append hlhs hrhs) (inP_listEqFn L)) hcont hfail))
  exact L.of_eq hres (fun _ => rfl)

def aksPolyLoopFn (s : List Bool) : List Bool :=
  let p := encNat 1 ++ fieldN 0 s ++ fieldN 1 s ++ encNat 1
  fieldN 0 (iterCapped aksPolyLoopStep (polyRMaxBound.eval p.length)
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval p.length) p)

lemma inP_aksPolyLoopFn (L : PolyLib) : L.InP aksPolyLoopFn := by
  have hprep := L.inP_append
    (L.inP_append (L.inP_append (L.inP_const (encNat 1)) (inP_fieldN L 0)) (inP_fieldN L 1))
    (L.inP_const (encNat 1))
  have hres := L.inP_comp
    (L.inP_comp hprep
      (L.inP_iterPoly polyRMaxBound (Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
        (inP_aksPolyLoopStep L)))
    (inP_fieldN L 0)
  exact L.of_eq hres (fun _ => rfl)

def aksPolyNext (st : Loop4St) : Loop4St :=
  if st.f0 = 0 then st
  else if st.f2 < st.f3 then st
  else if polyPowModRef st.f2 st.f1 (polyXAddRef st.f2 st.f1 st.f3) st.f1 =
      polyXPowAddRef st.f2 st.f1 st.f3 st.f1 then
    ⟨1, st.f1, st.f2, st.f3 + 1⟩
  else
    ⟨0, st.f1, st.f2, st.f3⟩

lemma polyXAddRef_len (r n a : ℕ) : (polyXAddRef r n a).length = r := by
  rcases r with _ | _ | r' <;> simp [polyXAddRef]

lemma aksPolyNext_step_enc (st : Loop4St) (hn : 0 < st.f1) (hr : st.f2 ≤ aksRMaxRef st.f1.size) :
    aksPolyLoopStep (encLoop4 st) = encLoop4 (aksPolyNext st) := by
  rcases st with ⟨ok, n, r, a⟩
  dsimp only at hn hr
  have hf0 : fieldN 0 (encLoop4 ⟨ok, n, r, a⟩) = encNat ok := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
  have hf1 : fieldN 1 (encLoop4 ⟨ok, n, r, a⟩) = encNat n := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have hf2 : fieldN 2 (encLoop4 ⟨ok, n, r, a⟩) = encNat r := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat, dropUntilPair_encNat]
  have hf3 : fieldN 3 (encLoop4 ⟨ok, n, r, a⟩) = encNat a := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat_self, dropUntilPair_encNat]
  unfold aksPolyLoopStep aksPolyNext
  dsimp only
  rw [hf0, hf1, hf2, hf3]
  by_cases hok : ok = 0
  · simp [hok, encNat_eq_iff]
  · rw [if_neg (by rw [encNat_eq_iff]; exact hok), if_neg hok, binLtFn_spec]
    by_cases hlt : r < a
    · simp [hlt, encNat_eq_iff]
    · simp only [hlt, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide]
      rw [polyXAddFn_spec n r a hr, polyPowModFn_spec n hn _ n, polyXAddRef_len,
        polyXPowAddFn_spec n r a n hn hr, listEqFn_spec]
      by_cases heq : polyPowModRef r n (polyXAddRef r n a) n = polyXPowAddRef r n a n
      · simp [heq, binAddFn_spec, encLoop4]
      · simp [heq, encNat_eq_iff, encLoop4]

lemma aksPolyNext_iter (n r : ℕ) :
    ∀ rem a j, a + rem = r + 1 → rem ≤ j →
      (aksPolyNext^[j] ⟨1, n, r, a⟩).f0 =
        (if ∀ k, a ≤ k → k ≤ r → polyPowModRef r n (polyXAddRef r n k) n = polyXPowAddRef r n k n
          then 1 else 0) ∧
      ((aksPolyNext^[j] ⟨1, n, r, a⟩).f0 = 0 ∨ r < (aksPolyNext^[j] ⟨1, n, r, a⟩).f3) := by
  intro rem
  induction rem with
  | zero =>
    intro a j hsum _
    have hgt : r < a := by omega
    have hfix : ∀ m, aksPolyNext^[m] ⟨1, n, r, a⟩ = ⟨1, n, r, a⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply]
        have : aksPolyNext ⟨1, n, r, a⟩ = ⟨1, n, r, a⟩ := by unfold aksPolyNext; simp [hgt]
        rw [this, ih]
    rw [hfix]
    have hall : ∀ k, a ≤ k → k ≤ r → polyPowModRef r n (polyXAddRef r n k) n = polyXPowAddRef r n k n := by
      intro k h1 h2; omega
    exact ⟨by rw [if_pos hall], Or.inr hgt⟩
  | succ rem ih =>
    intro a j hsum hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      have hle : ¬ r < a := by omega
      by_cases heq : polyPowModRef r n (polyXAddRef r n a) n = polyXPowAddRef r n a n
      · have h1 : aksPolyNext ⟨1, n, r, a⟩ = ⟨1, n, r, a + 1⟩ := by
          unfold aksPolyNext; simp [hle, heq]
        rw [h1]
        have hrec := ih (a + 1) j (by omega) (by omega)
        refine ⟨?_, hrec.2⟩
        rw [hrec.1]
        have hiff : (∀ k, a + 1 ≤ k → k ≤ r →
            polyPowModRef r n (polyXAddRef r n k) n = polyXPowAddRef r n k n) ↔
            (∀ k, a ≤ k → k ≤ r →
              polyPowModRef r n (polyXAddRef r n k) n = polyXPowAddRef r n k n) := by
          constructor
          · intro h k hk1 hk2
            by_cases hka : k = a
            · subst hka; exact heq
            · exact h k (by omega) hk2
          · intro h k hk1 hk2; exact h k (by omega) hk2
        simp only [hiff]
      · have h1 : aksPolyNext ⟨1, n, r, a⟩ = ⟨0, n, r, a⟩ := by
          unfold aksPolyNext; simp [hle, heq]
        have hfix : ∀ m, aksPolyNext^[m] ⟨0, n, r, a⟩ = ⟨0, n, r, a⟩ := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            have hst : aksPolyNext ⟨0, n, r, a⟩ = ⟨0, n, r, a⟩ := by unfold aksPolyNext; simp
            rw [Function.iterate_succ_apply, hst]; exact ihm
        rw [h1, hfix]
        have hnot : ¬ ∀ k, a ≤ k → k ≤ r →
            polyPowModRef r n (polyXAddRef r n k) n = polyXPowAddRef r n k n :=
          fun h => heq (h a le_rfl (by omega))
        exact ⟨by simp [hnot], Or.inl rfl⟩

lemma aksPolyNext_fix (st : Loop4St) (h : st.f0 = 0 ∨ st.f2 < st.f3) :
    ∀ m, aksPolyNext^[m] st = st := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hst : aksPolyNext st = st := by
      unfold aksPolyNext
      rcases h with h1 | h2
      · simp [h1]
      · split_ifs <;> simp_all
    rw [hst, ih]

lemma aksPolyNext_bounds (n r : ℕ) (i : ℕ) :
    let st := aksPolyNext^[i] ⟨1, n, r, 1⟩
    st.f0 ≤ 1 ∧ st.f1 = n ∧ st.f2 = r ∧ st.f3 ≤ r + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases hp : aksPolyNext^[i] ⟨1, n, r, 1⟩ with ⟨ok, nn, rr, aa⟩
    rw [hp] at ih
    dsimp only at ih
    unfold aksPolyNext; dsimp only
    split_ifs <;> (dsimp only at ih ⊢; refine ⟨by omega, ih.2.1, ih.2.2.1, by omega⟩)

lemma aksPolyLoopFn_spec (n r : ℕ) (hn : 0 < n) (hr : r ≤ aksRMaxRef n.size) :
    aksPolyLoopFn (encNat n ++ encNat r) = encNat (if aksPolyLoopRef n r then 1 else 0) := by
  unfold aksPolyLoopFn
  dsimp only
  have hf0 : fieldN 0 (encNat n ++ encNat r) = encNat n := by
    simp [fieldN, dropN, takeUntilPair_encNat]
  have hf1 : fieldN 1 (encNat n ++ encNat r) = encNat r := by
    simp [fieldN, dropN, takeUntilPair_encNat_self, dropUntilPair_encNat]
  rw [hf0, hf1]
  let st0 : Loop4St := ⟨1, n, r, 1⟩
  have hprep : encNat 1 ++ encNat n ++ encNat r ++ encNat 1 = encLoop4 st0 := rfl
  rw [hprep]
  have hdone := aksPolyNext_iter n r r 1 r (by omega) le_rfl
  have hdone1 : (aksPolyNext^[r] st0).f0 = _ := hdone.1
  have hdone2 : (aksPolyNext^[r] st0).f0 = 0 ∨ r < (aksPolyNext^[r] st0).f3 := hdone.2
  have hfix : ∀ j, r ≤ j → aksPolyNext^[j] st0 = aksPolyNext^[r] st0 := by
    intro j hj
    have hsplit : j = (j - r) + r := by omega
    rw [hsplit, Function.iterate_add_apply]
    have h2 : (aksPolyNext^[r] st0).f2 = r := (aksPolyNext_bounds n r r).2.2.1
    exact aksPolyNext_fix _ (by rcases hdone2 with h1 | hlt; exact Or.inl h1; exact Or.inr (by omega)) (j - r)
  have hr_le : r ≤ polyRMaxBound.eval (encLoop4 st0).length := by
    have h1 := aksRMaxRef_le_polyRMaxBound n.size (encLoop4 st0).length
      (by simp [encLoop4, st0, encNat_length]; omega)
    omega
  have hiter : ∀ i, aksPolyLoopStep^[i] (encLoop4 st0) = encLoop4 (aksPolyNext^[i] st0) := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hb : (aksPolyNext^[i] st0).f0 ≤ 1 ∧ (aksPolyNext^[i] st0).f1 = n ∧
          (aksPolyNext^[i] st0).f2 = r ∧ (aksPolyNext^[i] st0).f3 ≤ r + 1 :=
        aksPolyNext_bounds n r i
      exact aksPolyNext_step_enc _ (by rw [hb.2.1]; exact hn) (by rw [hb.2.1, hb.2.2.1]; exact hr)
  have hlen : ∀ i ≤ polyRMaxBound.eval (encLoop4 st0).length,
      (aksPolyLoopStep^[i] (encLoop4 st0)).length ≤
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 30).eval (encLoop4 st0).length := by
    intro i _
    rw [hiter i]
    have hb : (aksPolyNext^[i] st0).f0 ≤ 1 ∧ (aksPolyNext^[i] st0).f1 = n ∧
        (aksPolyNext^[i] st0).f2 = r ∧ (aksPolyNext^[i] st0).f3 ≤ r + 1 :=
      aksPolyNext_bounds n r i
    have h1 : (aksPolyNext^[i] st0).f0.size ≤ 1 := by
      have : (1 : ℕ).size = 1 := by decide
      exact (Nat.size_le_size hb.1).trans this.le
    have h2 : (aksPolyNext^[i] st0).f1.size = n.size := by rw [hb.2.1]
    have h3 : (aksPolyNext^[i] st0).f2.size = r.size := by rw [hb.2.2.1]
    have h4 : (aksPolyNext^[i] st0).f3.size ≤ r.size + 1 := by
      apply (Nat.size_le_size hb.2.2.2).trans
      apply Nat.size_le.mpr
      have := Nat.lt_size_self r
      have hpow : 2 ^ (r.size + 1) = 2 * 2 ^ r.size := by rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ r.size := Nat.one_le_pow _ _ (by decide)
      omega
    set L0 := (encLoop4 st0).length
    have hlen0 : L0 = (2 * (Nat.size 1) + 2) + (2 * n.size + 2) +
        (2 * r.size + 2) + (2 * (Nat.size 1) + 2) := by
      simp [L0, encLoop4, st0, encNat_length]; ring
    simp only [encLoop4, List.length_append, encNat_length, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  rw [iterCapped_eq_iterate hlen, hiter, hfix _ hr_le]
  have hf0_out : fieldN 0 (encLoop4 (aksPolyNext^[r] st0)) = encNat (aksPolyNext^[r] st0).f0 := by
    simp [encLoop4, fieldN, dropN, List.append_assoc, takeUntilPair_encNat]
  rw [hf0_out, hdone1]
  have hiff : (∀ k, 1 ≤ k → k ≤ r →
      polyPowModRef r n (polyXAddRef r n k) n = polyXPowAddRef r n k n) ↔
      aksPolyLoopRef n r = true := by
    unfold aksPolyLoopRef
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h i hi; exact h (i + 1) (by omega) (by omega)
    · intro h k hk1 hkr
      have := h (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
  by_cases hp : aksPolyLoopRef n r = true
  · rw [if_pos (hiff.mpr hp), hp, if_pos rfl]
  · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]

-- Final `aksCheckFn`

def aksCheckFn (s : List Bool) : List Bool :=
  if binLtFn (s ++ encNat 2) = encNat 1 then [false]
  else if isPerfectPowerFn s = encNat 1 then [false]
  else
    let r := findRFn s
    if binLtFn (r ++ encNat 2) = encNat 1 then [false]
    else if hasSmallDivisorFn (s ++ binMinFn (r ++ binSubFn (s ++ encNat 1))) = encNat 1 then [false]
    else if binLeFn (s ++ r) = encNat 1 then [true]
    else if aksPolyLoopFn (s ++ r) = encNat 1 then [true]
    else [false]

lemma inP_aksCheckFn (L : PolyLib) : L.InP aksCheckFn := by
  have hr := inP_findRFn L
  have hbound := L.inP_comp
    (L.inP_append hr (L.inP_comp (L.inP_append L.inP_id (L.inP_const (encNat 1))) (inP_binSubFn L)))
    (inP_binMinFn L)
  have hres :=
    L.inP_ite_eq (encNat 1)
      (L.inP_comp (L.inP_append L.inP_id (L.inP_const (encNat 2))) (inP_binLtFn L))
      (L.inP_const [false])
      (L.inP_ite_eq (encNat 1) (inP_isPerfectPowerFn L) (L.inP_const [false])
        (L.inP_ite_eq (encNat 1)
          (L.inP_comp (L.inP_append hr (L.inP_const (encNat 2))) (inP_binLtFn L))
          (L.inP_const [false])
          (L.inP_ite_eq (encNat 1)
            (L.inP_comp (L.inP_append L.inP_id hbound) (inP_hasSmallDivisorFn L))
            (L.inP_const [false])
            (L.inP_ite_eq (encNat 1)
              (L.inP_comp (L.inP_append L.inP_id hr) (inP_binLeFn L))
              (L.inP_const [true])
              (L.inP_ite_eq (encNat 1)
                (L.inP_comp (L.inP_append L.inP_id hr) (inP_aksPolyLoopFn L))
                (L.inP_const [true])
                (L.inP_const [false]))))))
  exact L.of_eq hres (fun _ => rfl)

lemma findRRef_le (n : ℕ) : findRRef n ≤ aksRMaxRef n.size := by
  unfold findRRef
  cases h : (List.range ((aksRMaxRef n.size) + 1)).filter
      (fun r => decide (2 ≤ r) && orderGtRef n (aksBRef n.size) r) with
  | nil => simp
  | cons r rs =>
    simp only [List.headD_cons]
    have hmem : r ∈ (List.range ((aksRMaxRef n.size) + 1)).filter
        (fun r => decide (2 ≤ r) && orderGtRef n (aksBRef n.size) r) := by
      rw [h]; exact List.mem_cons_self
    have hlt := List.mem_range.mp (List.mem_filter.mp hmem).1
    omega

lemma aksCheckFn_spec (n : ℕ) : aksCheckFn (encNat n) = [aksCheckRef n] := by
  unfold aksCheckFn aksCheckRef
  dsimp only
  rw [binLtFn_spec]
  by_cases hlt2 : n < 2
  · simp [hlt2]
  · simp only [hlt2, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide, isPerfectPowerFn_spec]
    cases hpp : isPerfectPowerRef n with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide,
        findRFn_spec, binLtFn_spec]
      have hr_le : findRRef n ≤ aksRMaxRef n.size := findRRef_le n
      by_cases hr2 : findRRef n < 2
      · simp [hr2]
      · simp only [hr2, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide, binSubFn_spec,
          binMinFn_spec]
        rw [hasSmallDivisorFn_spec n (min (findRRef n) (n - 1)) ((min_le_left _ _).trans hr_le)]
        cases hsd : hasSmallDivisorRef n (min (findRRef n) (n - 1)) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide,
            binLeFn_spec]
          by_cases hnr : n ≤ findRRef n
          · simp [hnr, encNat_eq_iff]
          · simp only [hnr, ↓reduceIte, encNat_eq_iff, show (0 : ℕ) ≠ 1 by decide]
            rw [aksPolyLoopFn_spec n (findRRef n) (by omega) hr_le]
            cases hpl : aksPolyLoopRef n (findRRef n) <;> simp [encNat_eq_iff]

end

end AKSPolyCompile
namespace AKSBridge

def tm2PolyLib : AKSPolyCompile.PolyLib where
  InP := AKSTM2.InP
  inP_id := AKSTM2.inP_id
  inP_const := AKSTM2.inP_const
  inP_comp := AKSTM2.inP_comp
  inP_append := AKSTM2.inP_append
  inP_ite_eq := AKSTM2.inP_ite_eq
  inP_iterPoly := AKSTM2.inP_iterPoly
  inP_drop2 := AKSTM2.inP_drop2
  inP_head2 := AKSTM2.inP_head2
  inP_dropUntilPair := AKSTM2.inP_dropUntilPair
  inP_takeUntilPair := AKSTM2.inP_takeUntilPair

lemma hasPowInRangeRef_eq (n b : ℕ) :
    ∀ fuel lo hi, AKSPolyCompile.hasPowInRangeRef n b fuel lo hi = AKS.hasPowInRange n b fuel lo hi := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro lo hi
    unfold AKSPolyCompile.hasPowInRangeRef AKS.hasPowInRange
    split_ifs with h1
    · rfl
    · dsimp only
      rw [AKS.natPowCapped_eq (n + 1) ((lo + hi) / 2) b]
      split_ifs <;> first | rfl | exact ih _ _

lemma isPerfectPowerRef_eq (n : ℕ) :
    AKSPolyCompile.isPerfectPowerRef n = AKS.isPerfectPower n := by
  unfold AKSPolyCompile.isPerfectPowerRef AKS.isPerfectPower
  congr 1; funext b; rw [hasPowInRangeRef_eq]

lemma orderGtLoopRef_eq (r m : ℕ) :
    ∀ k cur, AKSPolyCompile.orderGtLoopRef r m k cur = AKS.orderGtLoop r m k cur := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro cur
    unfold AKSPolyCompile.orderGtLoopRef AKS.orderGtLoop
    dsimp only; rw [ih]

lemma orderGtRef_eq (n B r : ℕ) : AKSPolyCompile.orderGtRef n B r = AKS.orderGt n B r :=
  orderGtLoopRef_eq r (n % r) B (1 % r)

lemma findRRef_eq (n : ℕ) : AKSPolyCompile.findRRef n = AKS.findR n := by
  unfold AKSPolyCompile.findRRef AKS.findR
  dsimp only
  have hB : AKSPolyCompile.aksBRef n.size = AKS.aksB n.size := rfl
  have hR : AKSPolyCompile.aksRMaxRef n.size = AKS.aksRMax n.size := rfl
  rw [hB, hR]
  congr 2; funext r; rw [orderGtRef_eq]

lemma listAddModRef_eq (n : ℕ) :
    ∀ a b, AKSPolyCompile.listAddModRef n a b = AKS.listAddMod n a b := by
  intro a
  induction a with
  | nil =>
    intro b
    induction b with
    | nil => simp [AKSPolyCompile.listAddModRef, AKS.listAddMod]
    | cons y ys ih =>
      unfold AKSPolyCompile.listAddModRef AKS.listAddMod
      rw [ih]
  | cons x xs ih =>
    intro b
    cases b with
    | nil =>
      unfold AKSPolyCompile.listAddModRef AKS.listAddMod
      rw [ih []]
    | cons y ys =>
      unfold AKSPolyCompile.listAddModRef AKS.listAddMod
      rw [ih ys]

lemma listRotRRef_eq (l : List ℕ) : AKSPolyCompile.listRotRRef l = AKS.listRotR l := rfl
lemma listScaleModRef_eq (n c : ℕ) (l : List ℕ) :
    AKSPolyCompile.listScaleModRef n c l = AKS.listScaleMod n c l := rfl

lemma polyMulModAuxRef_eq (n : ℕ) :
    ∀ bs acc cur, AKSPolyCompile.polyMulModAuxRef n acc cur bs = AKS.polyMulModAux n acc cur bs := by
  intro bs
  induction bs with
  | nil => intro _ _; rfl
  | cons b bs ih =>
    intro acc cur
    unfold AKSPolyCompile.polyMulModAuxRef AKS.polyMulModAux
    rw [listScaleModRef_eq, listAddModRef_eq, listRotRRef_eq, ih]

lemma polyMulModRef_eq (r n : ℕ) (p q : List ℕ) :
    AKSPolyCompile.polyMulModRef r n p q = AKS.polyMulMod r n p q :=
  polyMulModAuxRef_eq n q (List.replicate r 0) p

lemma polyOneRef_eq (r n : ℕ) : AKSPolyCompile.polyOneRef r n = AKS.polyOne r n := rfl

lemma polyPowBitsRef_eq (r n : ℕ) (base : List ℕ) :
    ∀ bs, AKSPolyCompile.polyPowBitsRef r n base bs = AKS.polyPowBits r n base bs := by
  intro bs
  induction bs with
  | nil => exact polyOneRef_eq r n
  | cons b bs ih =>
    unfold AKSPolyCompile.polyPowBitsRef AKS.polyPowBits
    dsimp only
    rw [ih, polyMulModRef_eq]
    cases b <;> simp [polyMulModRef_eq]

lemma polyPowModRef_eq (r n : ℕ) (base : List ℕ) (e : ℕ) :
    AKSPolyCompile.polyPowModRef r n base e = AKS.polyPowMod r n base e :=
  polyPowBitsRef_eq r n base (Nat.bits e)

lemma polyXAddRef_eq (r n a : ℕ) : AKSPolyCompile.polyXAddRef r n a = AKS.polyXAdd r n a := rfl
lemma polyXPowAddRef_eq (r n a e : ℕ) :
    AKSPolyCompile.polyXPowAddRef r n a e = AKS.polyXPowAdd r n a e := rfl

lemma aksPolyLoopRef_eq (n r : ℕ) :
    AKSPolyCompile.aksPolyLoopRef n r = AKS.aksPolyLoop n r := by
  unfold AKSPolyCompile.aksPolyLoopRef AKS.aksPolyLoop
  congr 1; funext i
  dsimp only
  rw [polyXAddRef_eq, polyPowModRef_eq, polyXPowAddRef_eq]

lemma hasSmallDivisorRef_eq (n bound : ℕ) :
    AKSPolyCompile.hasSmallDivisorRef n bound = AKS.hasSmallDivisor n bound := rfl

lemma aksCheckRef_eq_aksCheck (n : ℕ) : AKSPolyCompile.aksCheckRef n = AKS.aksCheck n := by
  unfold AKSPolyCompile.aksCheckRef AKS.aksCheck
  dsimp only
  rw [isPerfectPowerRef_eq, findRRef_eq, hasSmallDivisorRef_eq, aksPolyLoopRef_eq]

end AKSBridge

theorem OMA.solution : OMA.R_wpc_factoring_in_p_R2_H1_R1.H1 := by
  refine ⟨AKSPolyCompile.aksCheckFn, AKSPolyCompile.inP_aksCheckFn AKSBridge.tm2PolyLib, fun m => ?_⟩
  change AKSPolyCompile.aksCheckFn (AKSPolyCompile.encNat m) = [decide m.Prime]
  rw [AKSPolyCompile.aksCheckFn_spec m, AKSBridge.aksCheckRef_eq_aksCheck m]
  cases h : AKS.aksCheck m with
  | true =>
    have hp : m.Prime := (AKS.aksCheck_iff_prime m).mp h
    simp [hp]
  | false =>
    have hnp : ¬ m.Prime := fun hp => by rw [(AKS.aksCheck_iff_prime m).mpr hp] at h; cases h
    simp [hnp]
