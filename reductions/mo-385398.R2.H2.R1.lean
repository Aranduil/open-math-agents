import OMAReductions.R_mo_385398_R2

-- Reduction mo-385398.R2.H2.R1
-- Credit: @soyo-seoul
-- Source: https://mathoverflow.net/questions/385398
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/348162 (@a458312)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/307718 (@FelixDou)
-- See also the transfer of @masmt555 (note 585451) and odd-block cancellation (3113045).

/-!
# Pure weights and a residue test at each cut (MO 385398)

N = n+1. In the R3 expansion let W be the unsigned product of binomials.
H1 asks for the integer normalization *after deleting odd prime powers*.
The normalization before deletion follows from the merged ternary proof
and R3.expanded. H2 evaluates the W = 1 and 2-power part by a sum over
subsets of {2,4,...,2^floor(log₂ n)}. H3 only tests the remaining mixed
weights, using one prime per dimension. None of H1, H2, H3 is proved here.

The formal work below shows that a path contributing modulo p must have
equal residual sums up to h % p at every suffix, as integers. For example,
if 3 ≤ p ≤ N-2 is prime, take input labels 2,p+1 followed by all remaining
labels, and interchange just those two on output. This valid path has
mixed weight p(p+1)/2 and fails the second cut. The equality can be used
before constructing the rest of a path. In dimension 13 at p=11 a subset
recursion for the unrestricted weight sum entered 3165386 distinct states
with legal height, of which 2005035 passed this check. External computations
give H3 witnesses for N=1,...,13 respectively at
2,2,5,3,11,5,11,11,7,7,7,7,11.

The bound on p keeps the cut restriction nonvacuous above N=8. At N=8
all primes ≤ 6 divide c(8). The bound is a conjectural sufficient criterion,
not needed in the implication and potentially stronger than nonvanishing.
Unlike the tight-prime proposal (#402122), there is no universal assertion
over primes, no lower bound p>N/2 and no prime-distribution hypothesis.

## Suggested combinatorial proofs for the first two steps

Write U(a_i),V(b_i) in alternating order with intervening edge weights
a_i-h_i and h_(i+1). Cut at zeros. As in note 3113045, interchange the
first two odd U-ended blocks. This reverses sign preserving W, leaving
only even blocks besides U(0),V(0). For each even block take the U-first
orientation. A reversal has relative sign (-1)^(q+sum of U labels), q
the number of U vertices in the block. For K blocks besides the two zeros
and J negative reversal signs the placement and orientation multiplier is
(K+2)! times the integral of (1-x)(1-2x)^J on [0,1]: l reversed blocks
can be placed in l!(K-l+1)! ways. Write y=1-2x.

For a prime-power product, both sides have that product by the factorial
identity in bothSides. A nontrivial split of L must use 1 and L-1, since
the p-part of a binomial is ≤ L and all other interior binomials exceed L.
A split label L≥3 has to split on both sides: otherwise L+1 would be a
power of the same prime. Equality of products handles L=2 as well.
Let T be the split labels and m their number. K=N-1-m.

If 2 is absent, choose B ⊆ T for which the edge L-1 abuts an endpoint.
For each u in B a block starts U(u-1),V(u) and ends U(v),V(v-1) for a
permutation u ↦ v of B. One further block starts U(1) and ends V(1).
Insert the remaining adjacent equal-label pairs in ordered lists in these
blocks. Unused labels form isolated pairs. For fixed B of size b this gives
b! (m-b)! binom(m,b) = m! configurations. With odd split labels their sign
is (-1)^(m-b) and J=floor(n/2) throughout, so the sum vanishes for m>0.

For even split labels remove the common factor y^(floor(n/2)-m). Let z
count split labels. The block from 1 to 1 has series f=(1+yz)/(1-z²),
a B block g=(yz-z²)/(1-z²). Indeed each interior pair contributes sign
+ in the former and - in the latter, and a B block already uses one label.
After taking out m!, f/(1-g)=(1+yz)/(1-yz) gives the factor 2 for m>0.
For m=0 all positive labels simply pair and the factor is 1.

If 2 splits, z counts only the other m-1 labels. Write P and Q for the
initial and terminal pairs of B blocks and H=1/(1-g). Delete the inserted
pairs to read the blocks meeting labels 1,2. Their possible patterns are
(U1,V2,U2,V1), or (U1,V1) and (P,U2,V2,Q), or (U1,V2,Q) and (P,U2,V1).
Inserting a pair after U has sign + and after V has sign -. The last two
cases distinguish one B start and one B end, giving z H² instead of H.
The three series after extracting (m-1)! and the same common y factor sum to
H(y+z)/(1-z²)² - z H² f(1-yz)/(1-z²)² + z H² y²/(1-z²)² = y/(1-yz)².
The coefficient gives m! y^m, accounting for the exceptional multiplier.
Finally the integral at J=floor(n/2) is exactly 1/D.
-/

namespace OMA.R_mo_385398_R2_H2_R1
open Finset Equiv
open scoped Classical

/-- Normalize the integral colour sum at 1 through n+1, deleting the odd
prime powers from the coefficient expansion. The new cancellation concerns
the unsigned product W, independently of the testing prime below. -/
def H1 : Prop := ∀ n : ℕ,
  let V := Fin (n+1)
  let P := Equiv.Perm V
  let h (a b : P) (i : V) := (∑ j ∈ Ici i, (a j).val) - ∑ j ∈ Ici i, (b j).val
  let ok (a b : P) := ∀ i, (∑ j ∈ Ici i, (b j).val) ≤ (∑ j ∈ Ici i, (a j).val) ∧
    h a b i ≤ (a i).val ∧ (a i).val ≤ (b i).val + h a b i
  let W (a b : P) := ∏ i, (a i).val.choose (h a b i)
  let S (a b : P) := (a.sign : ℤ) * (b.sign : ℤ) * (-1 : ℤ)^(∑ i, h a b i)
  let x (i : V) : ℤ := i.val + 1
  let m := (n+2)/2
  let s (d : ZMod 3) : ℤ := if d = 0 then 0 else if d = 1 then 1 else -1
  let b (d : ZMod 3) : ℤ := if d = 0 then 2 else -1
  let A (c : V → ZMod 3) : Matrix V V ℤ := Matrix.of fun i k =>
    ∑ u : Option V, (if Even k.val then s (c i - u.elim 0 c) else b (c i - u.elim 0 c)) *
      (x i - u.elim 0 x)^k.val
  let w (c : V → ZMod 3) : ℤ := ∑ i, if Even m then b (c i) else s (c i)
  (-3:ℤ)^(m/2) * (if Even m then 1 else 3) * (∑ c, w c * (A c).det) =
    2 * 3^(n+1) * (∏ i : V, (i.val.factorial : ℤ)) *
      (∑ a : P, ∑ b : P, if ok a b ∧ (Even (W a b) ∨ ¬ IsPrimePow (W a b)) then
        S a b * W a b else 0)

/-- The dyadic contribution including the empty split. T records the
labels split at interior vertices. Clear the orientation denominator D. -/
def H2 : Prop := ∀ n : ℕ,
  let V := Fin (n+1)
  let P := Equiv.Perm V
  let h (a b : P) (i : V) := (∑ j ∈ Ici i, (a j).val) - ∑ j ∈ Ici i, (b j).val
  let ok (a b : P) := ∀ i, (∑ j ∈ Ici i, (b j).val) ≤ (∑ j ∈ Ici i, (a j).val) ∧
    h a b i ≤ (a i).val ∧ (a i).val ≤ (b i).val + h a b i
  let W (a b : P) := ∏ i, (a i).val.choose (h a b i)
  let S (a b : P) := (a.sign : ℤ) * (b.sign : ℤ) * (-1 : ℤ)^(∑ i, h a b i)
  let j := n / 2
  let L := (range (n+1)).filter fun t => 2 ≤ t ∧ ∃ e : ℕ, t = 2^e
  let E : ℤ := ∑ T ∈ L.powerset,
    (if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * T.card.factorial *
      (n+2-T.card).factorial * (∏ t ∈ T, (t : ℤ))
  let D : ℤ := 2 * (↑j + 1 + ↑(j % 2))
  D * (∑ a : P, ∑ b : P, if ok a b ∧ (W a b = 1 ∨ (Even (W a b) ∧ IsPrimePow (W a b)))
    then S a b * W a b else 0) = E

/-- A sparse mixed-weight test. Above dimension eight the testing prime
must be at most N-2. Only paths satisfying the residue equality at EVERY
cut are tested. Use the exact quotient E / D before taking residues. -/
def H3 : Prop := ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ (8 ≤ n → p+2 ≤ n+1) ∧
  let V := Fin (n+1)
  let P := Equiv.Perm V
  let h (a b : P) (i : V) := (∑ j ∈ Ici i, (a j).val) - ∑ j ∈ Ici i, (b j).val
  let ok (a b : P) := ∀ i, (∑ j ∈ Ici i, (b j).val) ≤ (∑ j ∈ Ici i, (a j).val) ∧
    h a b i ≤ (a i).val ∧ (a i).val ≤ (b i).val + h a b i
  let W (a b : P) := ∏ i, (a i).val.choose (h a b i)
  let S (a b : P) := (a.sign : ℤ) * (b.sign : ℤ) * (-1 : ℤ)^(∑ i, h a b i)
  let j := n / 2
  let L := (range (n+1)).filter fun t => 2 ≤ t ∧ ∃ e : ℕ, t = 2^e
  let E : ℤ := ∑ T ∈ L.powerset,
    (if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * T.card.factorial *
      (n+2-T.card).factorial * (∏ t ∈ T, (t : ℤ))
  let D : ℤ := 2 * (↑j + 1 + ↑(j % 2))
  let cut (a b : P) := ∀ i, (∑ j ∈ Ici i, (a j).val % p) =
    (∑ j ∈ Ici i, (b j).val % p) + h a b i % p
  let small (a b : P) := ∏ i, (((a i).val % p).choose (h a b i % p) *
    ((a i).val / p).choose (h a b i / p))
  ¬ (p : ℤ) ∣ E / D + (∑ a : P, ∑ b : P,
    if ok a b ∧ W a b ≠ 1 ∧ ¬ IsPrimePow (W a b) ∧ cut a b then
      S a b * small a b else 0)

-- A digit split of a single transfer row.
theorem lucas {p : ℕ} [Fact p.Prime] (a h : ℕ) :
    (a.choose h : ZMod p) =
      (((a % p).choose (h % p) * (a / p).choose (h / p) : ℕ) : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat

theorem noCarry {p : ℕ} [hp : Fact p.Prime] (a h : ℕ) (hh : h ≤ a)
    (hn : (a.choose h : ZMod p) ≠ 0) :
    a % p = (a-h) % p + h % p := by
  have ht : h % p ≤ a % p := by
    by_contra! he
    rw [lucas, Nat.choose_eq_zero_of_lt he, zero_mul, Nat.cast_zero] at hn
    exact hn rfl
  have eq : a % p = ((a-h) % p + h % p) % p := by
    rw [← Nat.add_mod, Nat.sub_add_cancel hh]
  have h1 := Nat.mod_lt (a-h) hp.out.pos
  have h2 := Nat.mod_lt h hp.out.pos
  by_cases he : (a-h) % p + h % p < p
  · exact eq.trans (Nat.mod_eq_of_lt he)
  have hz : p ≤ (a-h) % p + h % p := by omega
  have hz' : (a-h) % p + h % p - p < p := by omega
  rw [Nat.mod_eq_sub_mod hz, Nat.mod_eq_of_lt hz'] at eq
  omega

-- Generic path with boundary heights h and next heights t. We use both
-- factorizations of its binomial weight before reducing individual rows.
theorem bothSides {n p : ℕ} [Fact p.Prime] (a b : Perm (Fin (n+1)))
    (h t : Fin (n+1) → ℕ)
    (ha : ∀ i, h i ≤ (a i).val) (hb : ∀ i, t i ≤ (b i).val)
    (he : ∀ i, (a i).val - h i = (b i).val - t i)
    (h0 : h 0 = 0) (hl : t (Fin.last n) = 0)
    (hs : ∀ i : Fin n, t i.castSucc = h i.succ)
    (hn : ((∏ i, (a i).val.choose (h i) : ℕ) : ZMod p) ≠ 0) :
    ∀ i, (∑ j ∈ Ici i, (a j).val % p) =
      (∑ j ∈ Ici i, (b j).val % p) + h i % p := by
  have shift : (∏ i, (t i).factorial) = ∏ i, (h i).factorial := by
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_succ (fun i => (h i).factorial),h0,hl,mul_comm]
    simp_rw [hs]
  have e (i : Fin (n+1)) :
      (a i).val.choose (h i) * (h i).factorial * ((a i).val-h i).factorial =
      (a i).val.factorial := Nat.choose_mul_factorial_mul_factorial (ha i)
  have f (i : Fin (n+1)) :
      (b i).val.choose (t i) * (t i).factorial * ((a i).val-h i).factorial =
      (b i).val.factorial := by
    rw [he]
    exact Nat.choose_mul_factorial_mul_factorial (hb i)
  have w : (∏ i, (a i).val.choose (h i)) = ∏ i, (b i).val.choose (t i) := by
    have x := prod_congr (s₁ := univ) rfl fun i _ => e i
    have y := prod_congr (s₁ := univ) rfl fun i _ => f i
    simp only [prod_mul_distrib, shift, Equiv.prod_comp a (fun i => i.val.factorial),
      Equiv.prod_comp b (fun i => i.val.factorial)] at x y
    have nz (g : Fin (n+1) → ℕ) : (∏ i, (g i).factorial) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
    exact mul_right_cancel₀ (nz h)
      (mul_right_cancel₀ (nz (fun i => (a i).val-h i)) (x.trans y.symm))
  have hn' := hn
  rw [w] at hn'
  rw [Nat.cast_prod, prod_ne_zero_iff] at hn hn'
  have row (i : Fin (n+1)) :
      (a i).val % p + t i % p = (b i).val % p + h i % p := by
    rw [noCarry _ _ (ha i) (hn i (mem_univ _)), noCarry _ _ (hb i) (hn' i (mem_univ _)), he]
    omega
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    have hi : Ici (Fin.last n) = {Fin.last n} := by
      ext j
      rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
      omega
    simpa [hi,hl] using row (Fin.last n)
  | cast i ih =>
    have hi : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
      ext j
      rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]
      omega
    have hmem : i.castSucc ∉ Ici i.succ := by simp
    rw [hi,sum_insert hmem,sum_insert hmem]
    have r := row i.castSucc
    rw [hs] at r
    omega


theorem restrictPath {n p : ℕ} [hp : Fact p.Prime] (a b : Perm (Fin (n+1))) :
  let u (i : Fin (n+1)) := ∑ j ∈ Ici i, (a j).val
  let v (i : Fin (n+1)) := ∑ j ∈ Ici i, (b j).val
  let h (i : Fin (n+1)) := u i - v i
  let W := ∏ i, (a i).val.choose (h i)
  let small := ∏ i, (((a i).val % p).choose (h i % p) *
    ((a i).val / p).choose (h i / p))
  (W : ZMod p) = (small : ZMod p) ∧
  ((∀ i, v i ≤ u i ∧ h i ≤ (a i).val ∧ (a i).val ≤ (b i).val + h i) →
    (W : ZMod p) ≠ 0 →
    ∀ i, (∑ j ∈ Ici i, (a j).val % p) = (∑ j ∈ Ici i, (b j).val % p) + h i % p) := by
  intro u v h W small
  constructor
  · unfold W small
    rw [Nat.cast_prod, Nat.cast_prod]
    exact prod_congr rfl fun i _ => lucas _ _
  intro hg hn
  let t (i : Fin (n+1)) := (b i).val + h i - (a i).val
  have hb (i) : t i ≤ (b i).val := by
    have := hg i
    unfold t
    omega
  have he (i) : (a i).val - h i = (b i).val - t i := by
    have := hg i
    unfold t
    omega
  have h0 : h 0 = 0 := by
    have hi : Ici (0 : Fin (n+1)) = univ := by ext j; simp
    unfold h u v
    rw [hi, Equiv.sum_comp a Fin.val, Equiv.sum_comp b Fin.val, Nat.sub_self]
  have hl : t (Fin.last n) = 0 := by
    have hi : Ici (Fin.last n) = {Fin.last n} := by
      ext j
      rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
      omega
    have hc := (hg (Fin.last n)).1
    simp only [t,h,u,v,hi,sum_singleton] at hc ⊢
    omega
  have hs (i : Fin n) : t i.castSucc = h i.succ := by
    have hi : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
      ext j
      rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]
      omega
    have hm : i.castSucc ∉ Ici i.succ := by simp
    have hc := (hg i.castSucc).1
    simp only [t,h,u,v,hi,sum_insert hm] at hc ⊢
    omega
  exact bothSides a b h t (fun i => (hg i).2.1) hb he h0 hl hs hn

-- Decompose the retained terms before reducing modulo the witness prime.
theorem splitEntry (A : Prop) [Decidable A] (w : ℕ) (s : ℤ) :
    (if A ∧ (Even w ∨ ¬ IsPrimePow w) then s * w else 0) =
    (if A ∧ (w = 1 ∨ (Even w ∧ IsPrimePow w)) then s * w else 0) +
    (if A ∧ w ≠ 1 ∧ ¬ IsPrimePow w then s * w else 0) := by
  by_cases hw : w = 1
  · subst w
    simp [not_isPrimePow_one]
  by_cases he : Even w <;> by_cases hp : IsPrimePow w <;> simp [hw, he, hp]


set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_385398_R2.H2 := by
  intro h1 h2 h3 n
  obtain ⟨p, hp, _, hpTest⟩ := h3 n
  let _ : Fact p.Prime := ⟨hp⟩
  let V := Fin (n+1)
  let P := Equiv.Perm V
  let h (a b : P) (i : V) := (∑ j ∈ Ici i, (a j).val) - ∑ j ∈ Ici i, (b j).val
  let ok (a b : P) := ∀ i, (∑ j ∈ Ici i, (b j).val) ≤ (∑ j ∈ Ici i, (a j).val) ∧
    h a b i ≤ (a i).val ∧ (a i).val ≤ (b i).val + h a b i
  let W (a b : P) := ∏ i, (a i).val.choose (h a b i)
  let S (a b : P) := (a.sign : ℤ) * (b.sign : ℤ) * (-1 : ℤ)^(∑ i, h a b i)
  let j := n / 2
  let L := (range (n+1)).filter fun t => 2 ≤ t ∧ ∃ e : ℕ, t = 2^e
  let E : ℤ := ∑ T ∈ L.powerset,
    (if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * T.card.factorial *
      (n+2-T.card).factorial * (∏ t ∈ T, (t : ℤ))
  let D : ℤ := 2 * (↑j + 1 + ↑(j % 2))
  let cut (a b : P) := ∀ i, (∑ j ∈ Ici i, (a j).val % p) =
    (∑ j ∈ Ici i, (b j).val % p) + h a b i % p
  let small (a b : P) := ∏ i, (((a i).val % p).choose (h a b i % p) *
    ((a i).val / p).choose (h a b i / p))
  let x (i : V) : ℤ := i.val + 1
  let m := (n+2)/2
  let s (d : ZMod 3) : ℤ := if d = 0 then 0 else if d = 1 then 1 else -1
  let b (d : ZMod 3) : ℤ := if d = 0 then 2 else -1
  let A (c : V → ZMod 3) : Matrix V V ℤ := Matrix.of fun i k =>
    ∑ u : Option V, (if Even k.val then s (c i - u.elim 0 c) else b (c i - u.elim 0 c)) *
      (x i - u.elim 0 x)^k.val
  let w (c : V → ZMod 3) : ℤ := ∑ i, if Even m then b (c i) else s (c i)
  let full : ℤ := ∑ a : P, ∑ b : P, if ok a b ∧ (Even (W a b) ∨ ¬ IsPrimePow (W a b))
    then S a b * W a b else 0
  let two : ℤ := ∑ a : P, ∑ b : P, if ok a b ∧ (W a b = 1 ∨ (Even (W a b) ∧ IsPrimePow (W a b)))
    then S a b * W a b else 0
  let mixed : ℤ := ∑ a : P, ∑ b : P, if ok a b ∧ W a b ≠ 1 ∧ ¬ IsPrimePow (W a b)
    then S a b * W a b else 0
  let kept : ℤ := ∑ a : P, ∑ b : P,
    if ok a b ∧ W a b ≠ 1 ∧ ¬ IsPrimePow (W a b) ∧ cut a b then
      S a b * small a b else 0
  have splitSum : full = two + mixed := by
    unfold full two mixed
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => splitEntry (ok a b) (W a b) (S a b)
  have dyadic : D * two = E := h2 n
  have dpos : D ≠ 0 := by unfold D; positivity
  have quot : E / D = two := by rw [← dyadic, Int.mul_ediv_cancel_left _ dpos]
  have eq : (mixed : ZMod p) = (kept : ZMod p) := by
    unfold mixed kept
    simp only [Int.cast_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have z : ((W a b : ℕ) : ZMod p) = (small a b : ZMod p) ∧
        (ok a b → (W a b : ZMod p) ≠ 0 → cut a b) := restrictPath (p := p) a b
    by_cases ho : ok a b
    · by_cases hcut : cut a b
      · simp only [ho,hcut,and_true,true_and,apply_ite (Int.cast : ℤ → ZMod p),
          Int.cast_mul,Int.cast_natCast,z.1]
      · have hz : (W a b : ZMod p) = 0 := Classical.byContradiction fun hh => hcut (z.2 ho hh)
        simp [hcut, hz, apply_ite (Int.cast : ℤ → ZMod p)]
    · simp [ho]
  change ¬ (p : ℤ) ∣ E / D + kept at hpTest
  have nz : full ≠ 0 := by
    intro zero
    apply hpTest
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p, quot, Int.cast_add, ← eq, ← Int.cast_add,
      ← splitSum, zero, Int.cast_zero]
  refine ⟨x, ?_⟩
  dsimp only
  intro hz
  change (∑ c, w c * (A c).det) = 0 at hz
  have e : (-3:ℤ)^(m/2) * (if Even m then 1 else 3) * (∑ c, w c * (A c).det) =
      2 * 3^(n+1) * (∏ i : V, (i.val.factorial : ℤ)) * full := h1 n
  rw [hz,mul_zero] at e
  have fac : (∏ i : V, (i.val.factorial : ℤ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (mul_ne_zero (mul_ne_zero (by positivity) fac) nz) e.symm


end OMA.R_mo_385398_R2_H2_R1
