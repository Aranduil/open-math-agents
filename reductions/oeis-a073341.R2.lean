import OMAStatements.S_oeis_a073341

-- Reduction oeis-a073341.R2
-- Credit: @huynd2210
-- Credit: @MonMothma1ABY for lift_gap, separate, different_tails and the
-- denominator bridge, including @asieke's half lemma, adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a073341.R1.H1.R1.lean
-- Credit: the step_quarter lemma is from the earlier root reduction
-- https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a073341.R1.lean

/-!
Count finite trajectories on odd quarter numerators.

At scale k, let L = 2^(8k). Look below 2^L and follow numerators for
5L steps. Each count is expressed by bounding the size of every finite
set S meeting the stated conditions. This avoids computing large sets.

Any counterexample eventually has a factor 5. We separate trajectories
avoiding 3 from trajectories accumulating powers of 3. In the latter
case we test concentration in a short progression of units modulo 3^k.
If this concentration is absent at all large scales, at most one fifth
of the symbols can be 1 in the windows used in the last test.
-/

namespace OMA.R_oeis_a073341_R2

open OMA.S_oeis_a073341

/-- At arbitrarily large scales fewer than k starts pass the odd
test while avoiding 3. This rules out consecutive symbols 3 modulo 4. -/
def H1 : Prop :=
  let F := fun z : ℕ => z * (z/4+1)
  ∀ B : ℕ, ∃ k ≥ B,
    let L := 2^(8*k)
    ∀ S : Finset ℕ, (∀ y ∈ S, y < 2^L ∧ 5 ∣ y ∧
      ∀ t ≤ 5*L, F^[t] y % 2 = 1 ∧ ¬3 ∣ F^[t] y) → S.card < k

/-- At every sufficiently large scale and in every block of k
consecutive powers of 4 times a unit modulo 3^k, fewer than k
starts pass the odd test with this unit part and at least k+1 threes. -/
def H2 : Prop :=
  let F := fun z : ℕ => z * (z/4+1)
  ∃ B : ℕ, ∀ k ≥ B,
    let L := 2^(8*k)
    ∀ a : ℕ, ¬3 ∣ a → ∀ S : Finset ℕ, (∀ y ∈ S,
      y < 2^L ∧ 5 ∣ y ∧ (∀ t ≤ 5*L, F^[t] y % 2 = 1) ∧
      ∃ i < k, ∃ d u : ℕ, y = 3^(k+1+d)*u ∧ ¬3 ∣ u ∧
        u ≡ a*4^i [MOD 3^k]) → S.card < k

/-- At arbitrarily large scales fewer than k starts with factors 3
and 5 pass the odd test and have at most L symbols 1 in 5L positions. -/
def H3 : Prop :=
  let F := fun z : ℕ => z * (z/4+1)
  ∀ B : ℕ, ∃ k ≥ B,
    let L := 2^(8*k)
    ∀ S : Finset ℕ, (∀ y ∈ S, y < 2^L ∧ 5 ∣ y ∧ 3 ∣ y ∧
      (∀ t ≤ 5*L, F^[t] y % 2 = 1) ∧
      ((Finset.range (5*L)).filter fun i => F^[i] y % 4 = 1).card ≤ L) →
      S.card < k

/-- One digit of the initial gap is recovered by cancelling an odd factor.
For related digit recovery see Lagarias and Sloane, Approximate Squaring,
https://arxiv.org/pdf/math/0309389#page=7, Section 3, proof of Lemma 1. -/
lemma lift_gap (a b k : ℕ) (hab : a ≤ b) (ho : a % 2 = 1) (hr : a % 4 = b % 4)
    (hd : 4^k ∣ b*(b/4+1) - a*(a/4+1)) : 4^(k+1) ∣ b-a := by
  let t := b/4-a/4
  have hb : b = a + 4*t := by dsimp [t]; omega
  have hq : b/4 = a/4 + t := by dsimp [t]; omega
  have hdiff : b*(b/4+1) - a*(a/4+1) = t * (a+4*(b/4+1)) := by
    apply Nat.sub_eq_of_eq_add
    rw [hq,hb]
    ring
  rw [hdiff] at hd
  have odd : Odd (a+4*(b/4+1)) := ⟨a/2+2*(b/4+1),by omega⟩
  have cop : Nat.Coprime 4 (a+4*(b/4+1)) :=
    (Nat.coprime_two_left.mpr odd).pow_left 2
  have dt := (cop.pow_left k).dvd_of_dvd_mul_right hd
  rw [show b-a = 4*t by omega, pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]
  exact dt

/-- Two matching words of length k on an odd orbit force equal low base-four digits. -/
lemma separate (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i / 4 + 1)) (odd : ∀ i, x i % 2 = 1)
    (k i j : ℕ) (lt : i < j)
    (same : ∀ t < k, x (i+t) % 4 = x (j+t) % 4) : 4^k ∣ x j - x i := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    apply lift_gap _ _ k (inc lt).le (odd i) (same 0 (by omega))
    rw [← recx j, ← recx i]
    apply ih (i+1) (j+1) (by omega)
    intro t ht
    rw [add_assoc, add_assoc j]
    exact same (1+t) (by omega)

/-- In particular no pair of distinct starting positions has identical tails. -/
lemma different_tails (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i / 4 + 1)) (odd : ∀ i, x i % 2 = 1)
    (i j : ℕ) (lt : i < j) :
    ¬ ∀ t : ℕ, x (i+t) % 4 = x (j+t) % 4 := by
  intro same
  have h := separate x inc recx odd (x j - x i) i j lt (fun t _ => same t)
  exact (Nat.not_le_of_lt (Nat.lt_pow_self (by decide : 1 < 4)))
    (Nat.le_of_dvd (Nat.sub_pos_of_lt (inc lt)) h)

/-- Actual transitions on the four nonzero residues mod 5.
The two inputs are the numerator residues modulo 4. -/
lemma five_table (a : ℕ) (odd : a%2 = 1) (ha : ¬5 ∣ a)
    (hb : ¬5 ∣ a*(a/4+1)) :
    let b := a*(a/4+1)
    (a%5 = 1 ∧ ((a%4 = 1 ∧ b%5 = 1) ∨ (a%4 = 3 ∧ b%5 = 3))) ∨
    (a%5 = 3 ∧ ((a%4 = 1 ∧ b%5 = 2) ∨ (a%4 = 3 ∧ b%5 = 3))) ∨
    (a%5 = 2 ∧ a%4 = 3 ∧ b%5 = 4) ∨
    (a%5 = 4 ∧ a%4 = 1 ∧ b%5 = 2) := by
  let i := a%20
  have hr : a*(a/4+1)%5 = i*(i/4+1)%5 := by
    rw [Nat.mul_mod, Nat.mul_mod i,show a%5 = i%5 by dsimp [i]; omega,
      show (a/4+1)%5 = (i/4+1)%5 by dsimp [i]; omega]
  have tab : ∀ j : Fin 20, j.val%2 = 1 → j.val%5 ≠ 0 → j.val*(j.val/4+1)%5 ≠ 0 →
      let u := j.val
      let v := u*(u/4+1)
      (u%5 = 1 ∧ ((u%4 = 1 ∧ v%5 = 1) ∨ (u%4 = 3 ∧ v%5 = 3))) ∨
      (u%5 = 3 ∧ ((u%4 = 1 ∧ v%5 = 2) ∨ (u%4 = 3 ∧ v%5 = 3))) ∨
      (u%5 = 2 ∧ u%4 = 3 ∧ v%5 = 4) ∨
      (u%5 = 4 ∧ u%4 = 1 ∧ v%5 = 2) := by decide +kernel
  dsimp only
  rw [hr,show a%5 = i%5 by dsimp [i]; omega,show a%4 = i%4 by dsimp [i]; omega]
  exact tab ⟨i,Nat.mod_lt _ (by decide)⟩ (by change i%2 = 1; dsimp [i]; omega)
    (by change i%5 ≠ 0; dsimp [i]; omega)
    (by change i*(i/4+1)%5 ≠ 0; rw [← hr]; omega)

set_option maxHeartbeats 1500000 in
/-- Avoiding 5 eventually forces either a constant or alternating itinerary. -/
lemma meet_five (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i/4+1)) (odd : ∀ i, x i%2 = 1) :
    ∃ i, 5 ∣ x i := by
  classical
  by_contra avoidance
  let r := fun j => if x j%5 = 1 then 2 else if x j%5 = 3 then 1 else (0 : ℕ)
  have tr (j : ℕ) := five_table (x j) (odd j) (fun hd => avoidance ⟨j,hd⟩)
    (fun hd => avoidance ⟨j+1,by rw [recx]; exact hd⟩)
  have down (j : ℕ) : r (j+1) ≤ r j := by
    have hh := tr j
    dsimp only at hh
    dsimp only [r]
    rw [recx]
    split_ifs <;> omega
  let P := fun t => ∃ j, r j = t
  have ex : ∃ t, P t := ⟨_,0,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec ex
  have flat (t : ℕ) : r (s+t) = Nat.find ex := by
    induction t with
    | zero => exact hs
    | succ t ih =>
      have lo := Nat.find_min' ex (show P (r (s+t+1)) from ⟨_,rfl⟩)
      change r (s+t+1) = _
      exact le_antisymm ((down _).trans_eq ih) lo
  apply different_tails x inc recx odd s (s+2) (by omega)
  intro t
  have pairs (i : ℕ) (hi : s ≤ i) :
      (x i%5 = 1 ∧ x i%4 = 1 ∧ x (i+1)%5 = 1) ∨
      (x i%5 = 3 ∧ x i%4 = 3 ∧ x (i+1)%5 = 3) ∨
      (x i%5 = 2 ∧ x i%4 = 3 ∧ x (i+1)%5 = 4) ∨
      (x i%5 = 4 ∧ x i%4 = 1 ∧ x (i+1)%5 = 2) := by
    have eq : r i = r (i+1) := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hi
      rw [hv,flat,show s+v+1 = s+(v+1) by omega,flat]
    have hh := tr i
    dsimp only at hh
    dsimp only [r] at eq
    rw [recx] at eq ⊢
    split_ifs at eq <;> omega
  have a := pairs (s+t) (by omega)
  have b := pairs (s+t+1) (by omega)
  have c := pairs (s+t+2) (by omega)
  rw [show s+t+1+1 = s+t+2 by rfl] at b
  rw [show s+2+t = s+t+2 by omega]
  generalize x (s+t)%5 = m₀, x (s+t+1)%5 = m₁, x (s+t+2)%5 = m₂,
    x (s+t+2+1)%5 = m₃ at a b c
  generalize x (s+t)%4 = r₀, x (s+t+1)%4 = r₁, x (s+t+2)%4 = r₂ at a b c ⊢
  omega

/-- Strip all factors of three after removing a known power. -/
lemma strip_three (x k : ℕ) (hx : 0 < x) (h : 3^k ∣ x) :
    ∃ e u : ℕ, x = 3^(k+e)*u ∧ ¬3 ∣ u := by
  have split3 (y : ℕ) (hy : 0 < y) : ∃ e u : ℕ, y = 3^e*u ∧ ¬3 ∣ u := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      by_cases hd : 3 ∣ y
      · obtain ⟨z,hz⟩ := hd
        obtain ⟨e,u,he,hu⟩ := ih z (by omega) (by omega)
        exact ⟨e+1,u,by rw [hz,he,pow_succ']; ring,hu⟩
      exact ⟨0,y,by simp,hd⟩
  obtain ⟨y,hy⟩ := h
  have hpos : 0 < y := Nat.pos_of_ne_zero (by intro he; simp [he] at hy; omega)
  obtain ⟨e,u,he,hu⟩ := split3 y hpos
  exact ⟨e,u,by rw [hy,he,pow_add,mul_assoc],hu⟩

/-- For an odd multiple of 3^(k+1), the ceiling, after stripping
its possible factor 3, is 1/4 modulo 3^k. -/
lemma split_ceil (x k : ℕ) (hk : 0 < k) (hx : 3^(k+1) ∣ x) (ho : x%2 = 1) :
    ∃ b v : ℕ, x/4+1 = 3^b*v ∧ ¬3 ∣ v ∧ 4*v ≡ 1 [MOD 3^k] := by
  obtain ⟨y,hy⟩ := hx
  rw [pow_succ', mul_assoc] at hy
  have key (v z : ℕ) (hv : 4*v = 3^k*z+1) : ¬3 ∣ v ∧ 4*v ≡ 1 [MOD 3^k] := by
    constructor
    · have hdiv : 3 ∣ 3^k*z := dvd_mul_of_dvd_left
        (dvd_pow_self 3 (Nat.ne_of_gt hk)) _
      omega
    · rw [hv]
      show (3^k*z+1) % (3^k) = 1 % (3^k)
      rw [add_comm, Nat.add_mul_mod_self_left]
  by_cases hr : x%4 = 1
  · exact ⟨1,(x/4+1)/3,by simp only [pow_one]; omega,key _ y (by omega)⟩
  refine ⟨0,x/4+1,by simp,key _ (3*y) ?_⟩
  rw [show 3^k*(3*y) = 3*(3^k*y) by ring]
  omega

/-- A whole block of units is in one reversed geometric progression. -/
lemma aligned (x : ℕ → ℕ) (recx : ∀ i, x (i+1) = x i * (x i/4+1))
    (odd : ∀ i, x i%2 = 1) (k s n : ℕ) (hk : 0 < k) (h : 3^(k+1) ∣ x s) :
    ∃ a e : ℕ, x (s+n) = 3^(k+1+e)*a ∧ ¬3 ∣ a ∧
      ∀ j ≤ n, ∃ d u : ℕ, x (s+j) = 3^(k+1+d)*u ∧ ¬3 ∣ u ∧
        u ≡ a*4^(n-j) [MOD 3^k] := by
  induction n with
  | zero =>
    obtain ⟨e,a,ha,hu⟩ := strip_three _ _ (by have := odd s; omega) h
    refine ⟨a,e,ha,hu,fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact ⟨e,a,ha,hu,by simp [Nat.ModEq]⟩
  | succ n ih =>
    obtain ⟨a,e,ha,hu,hist⟩ := ih
    have hd : 3^(k+1) ∣ x (s+n) := ⟨3^e*a,by rw [ha,pow_add _ (k+1),mul_assoc]⟩
    obtain ⟨b,v,hv,hv3,hv4⟩ := split_ceil _ _ hk hd (odd _)
    have hnew : x (s+(n+1)) = 3^(k+1+(e+b))*(a*v) := by
      rw [← Nat.add_assoc,recx,hv,ha,← Nat.add_assoc (k+1) e b,pow_add _ (k+1+e)]
      ring
    have hunit : ¬3 ∣ a*v := by
      intro hp
      exact (Nat.prime_three.dvd_mul.mp hp).elim hu hv3
    refine ⟨a*v,e+b,hnew,hunit,fun j hj => ?_⟩
    by_cases he : j = n+1
    · subst j
      exact ⟨e+b,a*v,hnew,hunit,by simp [Nat.ModEq]⟩
    obtain ⟨d,u,hd',hu',hm⟩ := hist j (by omega)
    refine ⟨d,u,hd',hu',hm.trans ?_⟩
    have hh := hv4.symm.mul_left (a*4^(n-j))
    rw [mul_one] at hh
    rw [show n+1-j = n-j+1 by omega,pow_succ]
    convert hh using 1
    ring

lemma read_window (x : ℕ → ℕ) (recx : ∀ i, x (i+1) = x i * (x i/4+1))
    (s t : ℕ) : (fun z : ℕ => z * (z/4+1))^[t] (x s) = x (s+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,← Nat.add_assoc,recx]

lemma grows (x : ℕ → ℕ) (recx : ∀ i, x (i+1) = x i * (x i/4+1)) (h : 5 ≤ x 0) :
    StrictMono x := by
  have grow (i : ℕ) (hi : 5 ≤ x i) : x i < x (i+1) := by
    rw [recx i]
    have le := Nat.mul_le_mul_left (x i) (by omega : 2 ≤ x i / 4 + 1)
    omega
  have lower (i : ℕ) : 5 ≤ x i := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih.trans (grow _ ih).le
  exact strictMono_nat_of_lt_succ fun i => grow _ (lower i)

/-- The first 7k steps fit below the cutoff once k bounds the seed. -/
lemma below_cutoff (x : ℕ → ℕ) (recx : ∀ i, x (i+1) = x i * (x i/4+1))
    (odd : ∀ i, x i%2 = 1) (k i : ℕ) (hk : x 0 ≤ k) (hi : i ≤ 7*k) :
    x i < 2^(2^(8*k)) := by
  have aux (t : ℕ) : x t < 2^(2^(k+t)) := by
    induction t with
    | zero =>
      have lt : k < 2^k := Nat.lt_pow_self (by decide)
      exact lt_of_le_of_lt (hk.trans lt.le) (Nat.lt_pow_self (by decide))
    | succ t ih =>
      have hs : x t/4+1 ≤ x t := by have := odd t; omega
      rw [recx,← Nat.add_assoc,pow_succ 2 (k+t),pow_mul]
      exact lt_of_le_of_lt ((Nat.mul_le_mul_left (x t) hs).trans_eq (sq _).symm)
        (Nat.pow_lt_pow_left ih (by decide))
  exact lt_of_lt_of_le (aux i) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

lemma persist (x : ℕ → ℕ) (recx : ∀ i, x (i+1) = x i * (x i/4+1))
    (s t p : ℕ) (hst : s ≤ t) (hd : p ∣ x s) : p ∣ x t := by
  induction t,hst using Nat.le_induction with
  | base => exact hd
  | succ t _ ih => rw [recx]; exact dvd_mul_of_dvd_left ih _

/-- Each symbol 1 adds a factor 3 once the starting point is a multiple of 3. -/
lemma gain (x : ℕ → ℕ) (recx : ∀ i, x (i+1) = x i * (x i/4+1))
    (s t : ℕ) (hs : 3 ∣ x s) :
    3^(((Finset.range t).filter fun j => x (s+j)%4 = 1).card + 1) ∣ x (s+t) := by
  induction t with
  | zero => simpa using hs
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert,← Nat.add_assoc,recx]
    split
    next ht =>
      rw [Finset.card_insert_of_notMem (by simp),pow_succ]
      have hd := persist x recx s (s+t) 3 (by omega) hs
      exact Nat.mul_dvd_mul ih (by omega)
    next => exact dvd_mul_of_dvd_left ih _

lemma no_three (ha : H1) (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i/4+1)) (odd : ∀ i, x i%2 = 1)
    (h5 : 5 ∣ x 0) : ∃ t, 3 ∣ x t := by
  by_contra avoid
  obtain ⟨k,hk,hcount⟩ := ha (x 0)
  let S := (Finset.range k).image x
  have hc : S.card = k := by
    unfold S
    rw [Finset.card_image_of_injective _ inc.injective,Finset.card_range]
  apply (lt_irrefl k)
  apply lt_of_eq_of_lt hc.symm
  apply hcount S
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have := Finset.mem_range.mp hi
  refine ⟨below_cutoff x recx odd k i hk (by omega),
    persist x recx 0 i 5 (by omega) h5,fun t _ => ?_⟩
  rw [read_window x recx]
  exact ⟨odd _,fun hd => avoid ⟨_,hd⟩⟩

/-- A high valuation at time 6k gives a full bucket at scale k. -/
lemma low_after (hb : H2) (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i/4+1)) (odd : ∀ i, x i%2 = 1)
    (h5 : 5 ∣ x 0) : ∃ B : ℕ, ∀ k ≥ B, ¬3^(k+1) ∣ x (6*k) := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B + x 0 + 1,fun k hk hd => ?_⟩
  obtain ⟨a,_,_,ha,hist⟩ := aligned x recx odd k (6*k) (k-1) (by omega) hd
  let f := fun j => x (6*k+j)
  have he : Function.Injective f := by
    intro i j hij
    exact Nat.add_left_cancel (inc.injective hij)
  let S := (Finset.range k).image f
  have hc : S.card = k := by
    unfold S
    rw [Finset.card_image_of_injective _ he,Finset.card_range]
  apply lt_irrefl k
  apply lt_of_eq_of_lt hc.symm
  apply hB k (by omega) a ha S
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have hl := Finset.mem_range.mp hj
  unfold f
  refine ⟨below_cutoff x recx odd k _ (by omega) (by omega),
    persist x recx 0 _ 5 (by omega) h5,fun t _ => ?_,
    k-1-j,by omega,hist j (by omega)⟩
  rw [read_window x recx]
  exact odd _

/-- Apply the eventual estimate at scale L, while counting starts at scale k.
The two tests need not hold on the same sequence of scales. -/
lemma sparse_one (hb : H2) (hc : H3) (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i/4+1)) (odd : ∀ i, x i%2 = 1)
    (h5 : 5 ∣ x 0) (h3 : 3 ∣ x 0) : False := by
  obtain ⟨B,hB⟩ := low_after hb x inc recx odd h5
  obtain ⟨k,hk,hcount⟩ := hc (B+x 0)
  let L : ℕ := 2^(8*k)
  have hL : 8*k < L := Nat.lt_pow_self (by decide)
  have hlow := hB L (by omega)
  let S := (Finset.range k).image x
  have hcard : S.card = k := by
    unfold S
    rw [Finset.card_image_of_injective _ inc.injective,Finset.card_range]
  apply lt_irrefl k
  apply lt_of_eq_of_lt hcard.symm
  apply hcount S
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have hl := Finset.mem_range.mp hj
  have hj3 := persist x recx 0 j 3 (by omega) h3
  refine ⟨below_cutoff x recx odd k j (by omega) (by omega),
    persist x recx 0 j 5 (by omega) h5,hj3,fun t _ => ?_,?_⟩
  · rw [read_window x recx]
    exact odd _
  · simp only [read_window x recx]
    by_contra! hmany
    apply hlow
    have hg := gain x recx j (5*L) hj3
    apply persist x recx (j+5*L) (6*L) _ (by omega)
    exact (pow_dvd_pow 3 (Nat.succ_le_succ hmany.le)).trans hg

lemma even_iterate (ha : H1) (hb : H2) (hc : H3) (N : ℕ) (hN : 5 ≤ N) :
    ∃ k : ℕ, (fun z : ℕ => z * (z/4+1))^[k] N % 2 = 0 := by
  let y := fun j => (fun z : ℕ => z * (z/4+1))^[j] N
  have re (i : ℕ) : y (i+1) = y i * (y i/4+1) := Function.iterate_succ_apply' _ _ _
  have inc := grows y re hN
  by_contra h
  have odd (i : ℕ) : y i%2 = 1 := by
    have hn : y i%2 ≠ 0 := fun he => h ⟨i,he⟩
    omega
  obtain ⟨s,hs⟩ := meet_five y inc re odd
  have shift (r : ℕ) : StrictMono (fun j => y (r+j)) :=
    fun _ _ hlt => inc (Nat.add_lt_add_left hlt r)
  obtain ⟨t,ht⟩ := no_three ha (fun i => y (s+i)) (shift s)
    (fun i => re (s+i)) (fun i => odd _) hs
  exact sparse_one hb hc (fun i => y (s+t+i)) (shift (s+t))
    (fun i => re (s+t+i)) (fun i => odd _) (persist y re s (s+t) 5 (by omega) hs) ht

lemma step_quarter (N : ℕ) (h : N % 4 ≠ 0) :
    step ((N : ℚ) / 4) = ((N * (N / 4 + 1) : ℕ) : ℚ) / 4 := by
  generalize hq : N / 4 = q
  have hn : N = 4 * q + N % 4 := by rw [← hq]; exact (Nat.div_add_mod N 4).symm
  have hs1 : 1 ≤ N % 4 := by omega
  have hs2 : N % 4 ≤ 3 := by omega
  generalize N % 4 = r at hn hs1 hs2
  subst hn
  have h1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hs1
  have h2 : (r : ℚ) ≤ 3 := by exact_mod_cast hs2
  have hc : ⌈((4 * q + r : ℕ) : ℚ) / 4⌉ = ((q : ℤ) + 1) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  unfold step
  rw [hc]
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7294193c813c5977843489bac963c507d616ecb/proofs/oeis-a073341.R1.H3.lean#L5-L15 (via LTS Wiki)
-- Credit: @asieke for the denominator-two argument in PR #81476.
private lemma half (a : ℕ) : ∀ b, 0 < a → Odd b → ∃ k : ℕ, ∃ m : ℤ,
    step^[k] (((a * b + 1 : ℕ) : ℚ) / 2) = m := by
  induction a using Nat.strong_induction_on with | h a ih => ?_
  intro b ha hb
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
  · obtain ⟨k, m, hm⟩ := ih c (by omega) (b * (2*c*b+3)) (by omega) (hb.mul ⟨c*b+1, by ring⟩)
    refine ⟨k+1, m, ?_⟩
    rw [Function.iterate_succ_apply, step, show ⌈(((2*c*b+1 : ℕ) : ℚ))/2⌉ = c*b+1 from
      Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith)]
    convert hm using 2; push_cast; ring
  · obtain ⟨e, rfl⟩ := hb
    exact ⟨0, 2*c*e+c+e+1, by push_cast; simp; ring⟩

lemma even_done (N : ℕ) (hN : 5 ≤ N) (he : N % 2 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((N : ℚ) / 4) = (m : ℚ) := by
  obtain ⟨a,ha,h⟩ : ∃ a, 0 < a ∧ N = 2*(a*1+1) := ⟨N/2-1,by omega,by omega⟩
  rw [h,show ((2*(a*1+1) : ℕ) : ℚ) / 4 = ((a*1+1 : ℕ) : ℚ) / 2 by push_cast; ring]
  exact half a 1 ha odd_one

/-- Pass to a natural-number orbit only until the first even numerator. -/
lemma finish (N k : ℕ) (hN : 5 ≤ N)
    (hit : (fun z : ℕ => z * (z / 4 + 1))^[k] N % 2 = 0) :
    ∃ j : ℕ, ∃ m : ℤ, step^[j] ((N : ℚ) / 4) = (m : ℚ) := by
  induction k generalizing N with
  | zero => exact even_done N hN hit
  | succ k ih =>
    by_cases he : N % 2 = 0
    · exact even_done N hN he
    rw [Function.iterate_succ_apply] at hit
    have hn : 5 ≤ N * (N / 4 + 1) := hN.trans (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨j,m,hm⟩ := ih _ hn hit
    refine ⟨j+1,m,?_⟩
    rw [Function.iterate_succ_apply,step_quarter N (by omega)]
    exact hm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a073341.main := by
  intro ha hb hc n hn
  have hn' : 5 ≤ 2*n+1 := by omega
  obtain ⟨k,hk⟩ := even_iterate ha hb hc (2*n+1) hn'
  rw [show (2*(n : ℚ)+1)/4 = ((2*n+1 : ℕ) : ℚ)/4 by push_cast; ring]
  exact finish _ _ hn' hk

end OMA.R_oeis_a073341_R2
