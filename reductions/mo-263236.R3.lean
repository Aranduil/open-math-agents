import OMAStatements.S_mo_263236

/-!
# A dyadic prefix comparison for symmetric reciprocal sums

For an index `2n+b`, split the generating product into its even and odd
factors. Scaling the variable by two makes the degree-j contribution from
the odd factors divisible by `2^j`. A coefficient whose order is strictly
smaller than all possible positive-degree corrections retains its order
across the split; it is then too small for `H(2n+b,k)` to be 2-integral.
The hypotheses ask for finiteness only among indices where this comparison
does not settle the question, separately in degrees through five and above.

The dyadic split is related to Leonetti and Sanna's analysis of reciprocal
sums (arXiv:1605.07424). The coefficient comparison uses every lower degree
of the same parent polynomial and applies independently of the degree.
-/

namespace OMA.R_mo_263236_R3

open Finset

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩


lemma value_two : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (p := 2) (by decide)

/-- Zero has infinite valuation for purposes of a lower bound. -/
private def AtLeast (k : ℤ) (q : ℚ) : Prop := q = 0 ∨ k ≤ padicValRat 2 q

lemma high_add {k : ℤ} {x y : ℚ} (hx : AtLeast k x) (hy : AtLeast k y) :
    AtLeast k (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simpa [AtLeast] using (Or.inr hx : x = 0 ∨ k ≤ padicValRat 2 x)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

lemma high_mul {k l : ℤ} {x y : ℚ} (hx : AtLeast k x) (hy : AtLeast l y) :
    AtLeast (k+l) (x*y) := by
  rcases hx with rfl | hx
  · exact Or.inl (by simp)
  rcases hy with rfl | hy
  · exact Or.inl (by simp)
  by_cases hn : x*y = 0
  · exact Or.inl hn
  · rw [AtLeast, padicValRat.mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    exact Or.inr (add_le_add hx hy)

lemma high_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (k : ℤ)
    (h : ∀ i ∈ s, AtLeast k (f i)) : AtLeast k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact Or.inl (by simp)
  | cons i s hi ih =>
    rw [sum_cons]
    exact high_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

lemma value_stable {k : ℤ} {x y : ℚ} (hx : x ≠ 0) (h : AtLeast k (y-x))
    (hval : padicValRat 2 x < k) : padicValRat 2 y = padicValRat 2 x := by
  rcases h with h | h
  · rw [sub_eq_zero.mp h]
  by_cases hz : y-x = 0
  · rw [sub_eq_zero.mp hz]
  have hy : y ≠ 0 := by
    intro hy
    rw [hy, zero_sub, padicValRat.neg] at h
    omega
  have e : x + (y-x) = y := by ring
  have hb : padicValRat 2 x < padicValRat 2 (y-x) := hval.trans_le h
  simpa only [e] using padicValRat.add_eq_of_lt (by rwa [e]) hx hz hb

private def odd (i : ℕ) : ℚ := ((2*i+1 : ℕ) : ℚ)

lemma odd_pos (i : ℕ) : 0 < odd i := by unfold odd; positivity

lemma odd_order (i : ℕ) : padicValRat 2 (odd i) = 0 := by
  rw [odd, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*i+1)]
  rfl

open Polynomial

private noncomputable def linear (a : ℚ) : ℚ[X] := 1 + C a * X

/-- The product whose coefficient at `k` is `a^k * H(n,k)`. -/
private noncomputable def reciprocalProduct (a : ℚ) (n : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, linear (a / ((i+1 : ℕ) : ℚ))

private noncomputable def oddProduct (a : ℚ) (n : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, linear (a / odd i)

lemma succ_range_eq_Icc (n : ℕ) :
    (range n).map ⟨Nat.succ, Nat.succ_injective⟩ = Icc 1 n := by
  ext i
  simp only [mem_map, mem_range, Function.Embedding.coeFn_mk, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hi
    exact ⟨i-1, by omega, by omega⟩

theorem reciprocalProduct_coeff (a : ℚ) (n k : ℕ) :
    (reciprocalProduct a n).coeff k =
      a^k * (∑ s ∈ (Icc 1 n).powersetCard k, ∏ i ∈ s, (1/(i:ℚ))) := by
  have hp : reciprocalProduct a n = ∏ i ∈ Icc 1 n, linear (a/(i:ℚ)) := by
    rw [← succ_range_eq_Icc n, prod_map]
    rfl
  have hf (s : Finset ℕ) :
      (∏ i ∈ s, C (a/(i:ℚ))*X).coeff k =
        if s.card = k then a^k*(∏ i ∈ s, (1/(i:ℚ))) else 0 := by
    rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul_X_pow]
    by_cases hs : s.card = k
    · simp only [hs, if_true, div_eq_mul_inv, one_mul, prod_mul_distrib, prod_const]
    · simp [hs, Ne.symm hs]
  rw [hp]
  simp_rw [linear]
  rw [prod_one_add, finsetSum_coeff]
  simp_rw [hf]
  rw [← sum_filter, ← powersetCard_eq_filter, mul_sum]

lemma linear_zero (a : ℚ) : (linear a).coeff 0 = 1 := by simp [linear]

lemma prod_coeff_zero {p q : ℚ[X]} : (p*q).coeff 0 = p.coeff 0*q.coeff 0 := by
  rw [coeff_mul]
  simp

lemma reciprocalProduct_zero (a : ℚ) (n : ℕ) : (reciprocalProduct a n).coeff 0 = 1 := by
  rw [reciprocalProduct_coeff]
  simp

lemma oddProduct_zero (a : ℚ) (n : ℕ) : (oddProduct a n).coeff 0 = 1 := by
  unfold oddProduct
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, prod_coeff_zero, ih, linear_zero, mul_one]

lemma reciprocalProduct_succ (a : ℚ) (n : ℕ) :
    reciprocalProduct a (n+1) = reciprocalProduct a n * linear (a / ((n+1 : ℕ) : ℚ)) := by
  exact prod_range_succ _ _

lemma oddProduct_succ (a : ℚ) (n : ℕ) :
    oddProduct a (n+1) = oddProduct a n * linear (a / odd n) := by
  exact prod_range_succ _ _

theorem reciprocalProduct_double (a : ℚ) (n : ℕ) :
    reciprocalProduct (2*a) (2*n) = reciprocalProduct a n * oddProduct (2*a) n := by
  induction n with
  | zero => simp [reciprocalProduct, oddProduct]
  | succ n ih =>
    have hd : (2*a) / ((2*n+1+1 : ℕ) : ℚ) = a / ((n+1 : ℕ) : ℚ) := by
      push_cast
      have hn : (n:ℚ)+1 ≠ 0 := by positivity
      field_simp
      ring
    rw [show 2*(n+1)=(2*n+1)+1 by omega, reciprocalProduct_succ, reciprocalProduct_succ,
      ih, hd, reciprocalProduct_succ, oddProduct_succ]
    change reciprocalProduct a n * oddProduct (2*a) n * linear ((2*a) / odd n) * _ = _
    ac_rfl

theorem reciprocalProduct_double_add_one (a : ℚ) (n : ℕ) :
    reciprocalProduct (2*a) (2*n+1) = reciprocalProduct a n * oddProduct (2*a) (n+1) := by
  rw [reciprocalProduct_succ, reciprocalProduct_double, oddProduct_succ, mul_assoc]
  rfl

lemma weighted_mul {p q : ℚ[X]} (m : ℤ)
    (hp : ∀ j : ℕ, AtLeast (j*m) (p.coeff j))
    (hq : ∀ j : ℕ, AtLeast (j*m) (q.coeff j)) (k : ℕ) :
    AtLeast (k*m) ((p*q).coeff k) := by
  rw [coeff_mul]
  apply high_sum
  intro j hj
  have he := mem_antidiagonal.mp hj
  have hcast : (j.1 : ℤ)+j.2 = k := by exact_mod_cast he
  have h := high_mul (hp j.1) (hq j.2)
  rwa [← add_mul, hcast] at h

lemma weighted_linear {a : ℚ} (m : ℤ) (ha : AtLeast m a) (j : ℕ) :
    AtLeast (j*m) ((linear a).coeff j) := by
  rcases j with _ | _ | j
  · simp [linear, AtLeast]
  · simpa [linear, coeff_one] using ha
  · exact Or.inl (by simp [linear, coeff_one])

theorem oddProduct_weighted (r n k : ℕ) :
    AtLeast (k*r) ((oddProduct ((2:ℚ)^r) n).coeff k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [oddProduct, AtLeast]
    | succ k => exact Or.inl (by simp [oddProduct, coeff_one])
  | succ n ih =>
    rw [oddProduct_succ]
    apply weighted_mul _ ih
    apply weighted_linear
    right
    rw [padicValRat.div (by positivity) (odd_pos n).ne', odd_order, sub_zero,
      padicValRat.pow, value_two, mul_one]

theorem coeff_sub_mul_of_tail_bound (p g : ℚ[X]) (k : ℕ) (m h : ℤ)
    (hg0 : g.coeff 0 = 1) (hg : ∀ j : ℕ, AtLeast (j*m) (g.coeff j))
    (hp : ∀ j : ℕ, 0 < j → j ≤ k → AtLeast (h-j*m) (p.coeff (k-j))) :
    AtLeast h ((p*g).coeff k-p.coeff k) := by
  classical
  let idx := (antidiagonal k).erase (k,0)
  let f := fun j : ℕ × ℕ => p.coeff j.1 * g.coeff j.2
  have hmem : (k,0) ∈ antidiagonal k := by simp
  have he : (p*g).coeff k-p.coeff k = ∑ j ∈ idx, f j := by
    rw [coeff_mul]
    change (∑ j ∈ antidiagonal k, f j) - p.coeff k = _
    rw [← sum_erase_add _ _ hmem]
    simp [f, idx, hg0]
  rw [he]
  apply high_sum
  intro j hj
  have hj' := mem_erase.mp hj
  have hsum := mem_antidiagonal.mp hj'.2
  have hj₀ : 0 < j.2 := by
    by_contra! hh
    obtain ⟨a,b⟩ := j
    simp only at hsum hh
    have hb : b = 0 := by omega
    subst b
    have ha : a = k := by omega
    subst a
    exact hj'.1 rfl
  have hj₁ : j.2 ≤ k := by omega
  have ha : j.1 = k-j.2 := by omega
  have hv := high_mul (hp j.2 hj₀ hj₁) (hg j.2)
  rw [sub_add_cancel, ← ha] at hv
  exact hv

/-- A strict lower bound for every possible positive-degree correction. -/
private def Stable (p : ℚ[X]) (k : ℕ) (m : ℤ) : Prop :=
  p.coeff k ≠ 0 ∧ ∀ j : ℕ, 0 < j → j ≤ k →
    AtLeast (padicValRat 2 (p.coeff k)+1-j*m) (p.coeff (k-j))

theorem no_integral_child (r n k b : ℕ) (hk : 0 < k) (hb : b ≤ 1)
    (stable : Stable (reciprocalProduct ((2:ℚ)^r) n) k (r+1)) :
    padicValRat 2 (∑ s ∈ (Icc 1 (2*n+b)).powersetCard k, ∏ i ∈ s, (1/(i:ℚ))) < 0 := by
  let p := reciprocalProduct ((2:ℚ)^r) n
  let g := oddProduct ((2:ℚ)^(r+1)) (n+b)
  have factored : reciprocalProduct ((2:ℚ)^(r+1)) (2*n+b) = p*g := by
    have hp : (2:ℚ)^(r+1)=2*(2:ℚ)^r := by rw [pow_succ']
    have cases : b=0 ∨ b=1 := by omega
    rcases cases with rfl | rfl
    · simpa [p,g,hp] using reciprocalProduct_double ((2:ℚ)^r) n
    · simpa [p,g,hp] using reciprocalProduct_double_add_one ((2:ℚ)^r) n
  obtain ⟨hn, hterms⟩ := stable
  change p.coeff k ≠ 0 at hn
  have hlead : padicValRat 2 (p.coeff k) < (k:ℤ)*(r+1) := by
    have hh := hterms k hk le_rfl
    change AtLeast (padicValRat 2 (p.coeff k)+1-(k:ℤ)*(r+1)) (p.coeff (k-k)) at hh
    have hzero : p.coeff 0 = 1 := reciprocalProduct_zero _ _
    rw [Nat.sub_self, hzero] at hh
    rcases hh with hh | hh
    · norm_num at hh
    · simp only [padicValRat.one] at hh
      omega
  have hnear : AtLeast (padicValRat 2 (p.coeff k)+1) ((p*g).coeff k-p.coeff k) := by
    apply coeff_sub_mul_of_tail_bound p g k (r+1) _ (oddProduct_zero _ _)
    · intro j
      simpa [g, Nat.cast_add] using oddProduct_weighted (r+1) (n+b) j
    · exact hterms
  have hcoeff := value_stable hn hnear (by omega)
  have hnon : (p*g).coeff k ≠ 0 := by
    intro hzero
    rw [hzero, zero_sub] at hnear
    rcases hnear with h | h
    · exact hn (neg_eq_zero.mp h)
    · simp only [padicValRat.neg] at h
      omega
  rw [← factored, reciprocalProduct_coeff] at hcoeff hnon
  rw [padicValRat.mul (by positivity) (right_ne_zero_of_mul hnon), padicValRat.pow,
    padicValRat.pow, value_two, mul_one] at hcoeff
  push_cast at hcoeff
  omega


/-- A child index survives the strict dyadic coefficient comparison. -/
private def surviving (n k : ℕ) : Prop := ¬ Stable (reciprocalProduct 1 (n/2)) k 1

/-- The remaining cases in the first five degrees. -/
def H1 : Prop :=
  {p : ℕ × ℕ | 2 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≤ 5 ∧ surviving p.1 p.2 ∧
    0 ≤ padicValRat 2 (OMA.S_mo_263236.H p.1 p.2)}.Finite

/-- The remaining cases in degree at least six. -/
def H2 : Prop :=
  {p : ℕ × ℕ | 2 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ 5 < p.2 ∧ surviving p.1 p.2 ∧
    0 ≤ padicValRat 2 (OMA.S_mo_263236.H p.1 p.2)}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_263236.main := by
  intro h1 h2
  have hs : ({(1, 1)} : Set (ℕ × ℕ)).Finite := Set.finite_singleton _
  apply (hs.union (h1.union h2)).subset
  rintro ⟨n,k⟩ ⟨hk,hkn,hv⟩
  by_cases hn : 2 ≤ n
  · have ha : surviving n k := by
      intro h
      have hb : n%2 ≤ 1 := by omega
      have hneg := no_integral_child 0 (n/2) k (n%2) (by omega) hb (by simpa using h)
      have he : 2*(n/2)+n%2 = n := by omega
      rw [he] at hneg
      exact not_lt_of_ge hv hneg
    right
    by_cases hK : k ≤ 5
    · exact Or.inl ⟨hn,hk,hkn,hK,ha,hv⟩
    · exact Or.inr ⟨hn,hk,hkn,lt_of_not_ge hK,ha,hv⟩
  · left
    have nn : n=1 := by omega
    have kk : k=1 := by omega
    simp [nn,kk]

end OMA.R_mo_263236_R3
