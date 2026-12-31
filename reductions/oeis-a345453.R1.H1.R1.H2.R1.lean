import OMAReductions.R_oeis_a345453_R1_H1_R1

-- Reduction oeis-a345453.R1.H1.R1.H2.R1 of step oeis-a345453.R1.H1.R1.H2
-- Credit: @minimumnz
-- Source: https://oeis.org/A345453 by Olivier Gérard
-- Uses @flash631's support_bound, layer_recurrence and embed_orbit, and
-- the catalogue bound of @jh005479-sudo in the imported reductions.
-- The marked insertion argument also appears in @Ho2ru's note #2685702.
-- Compare @bjquinn's support_factor in the R3 branch. The proof below
-- uses the orbit embedding in the R1 branch to compress all depths directly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63cccbf61e94649ca4b1eece9101c2a5c094991b/reductions/oeis-a345453.R3.H3.R2.lean#L784

/-!
# Fixed letters and a comparison at one depth

Let T(n,k) count permutations sorting in exactly k steps and let D(n,k)
count the derangements in that level. Write f for the number of letters
already fixed at the start. For n at least two we show

    16 n (n-1) T(n,k+1) ≥ ∑ f² (f-1) 2^f,

where the sum runs over permutations sorting in k steps. A sufficient
condition for T(n,k+1) ≥ T(n,k) is that the average f reach any positive t
with t²(t-1)2^t ≥ 16 n(n-1). Only T(n,k) and T(n-1,k) enter this test.

Separately, retaining the marks through every insertion gives a lower
bound for T(n,k) which has the same polynomial factor, up to constants
depending on k, as the catalogue upper bound. Thus the order of growth
for fixed k is n^k (k+1)^n. The theorem numerical removes every comparison
where the lower bound on T(n,k+1) meets the old upper bound on T(n,k).

The finite branch only needs n ≤ 98. The other branch concerns fixed
letters at one depth in the cases left by both numerical tests.
-/

namespace OptimistMarks
open OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open Finset
open scoped BigOperators Classical

/-- The depth and the induced active word can be recovered from any given
permutation. This direction uses the parent's orbit embedding and uniqueness
of extension by fixed letters. -/
theorem compress {n j k : ℕ} (e : Fin j ↪o Fin n) (g : Equiv.Perm (Fin n))
    (moved : ∀ y, y ∈ Set.range e ↔ g y ≠ y)
    (time : IsLeast {t : ℕ | (step^[t]) (fun x => g x) = id} k) :
    ∃ p : Equiv.Perm (Fin j), (IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧
      ∀ x, p x ≠ x) ∧ ∀ i, e (p i) = g (e i) := by
  have inRange (i : Fin j) : ∃ r, e r = g (e i) :=
    (moved _).mpr fun h => (moved _).mp ⟨i,rfl⟩ (g.injective h)
  choose a ha using inRange
  have inj : Function.Injective a := by
    intro x y he
    apply e.injective
    apply g.injective
    rw [← ha, ← ha, he]
  let p := Equiv.ofBijective a (Finite.injective_iff_bijective.mp inj)
  have eq (i) : e (p i) = g (e i) := ha i
  have der (i) : p i ≠ i := fun hi =>
    (moved _).mp ⟨i,rfl⟩ ((eq i).symm.trans (congrArg e hi))
  obtain ⟨u,hu,hout⟩ := embed_orbit p e
  have heq : u = g := by
    apply Equiv.ext
    intro x
    by_cases h : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      exact (hu 0 i).trans (eq i)
    · exact (hout 0 x h).trans (not_ne_iff.mp (fun hx => h ((moved _).mpr hx))).symm
  subst u
  have hit : {t : ℕ | (step^[t]) (fun x => p x) = id} =
      {t : ℕ | (step^[t]) (fun x => g x) = id} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      funext x
      by_cases hx : x ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hx
        rw [hu,h]
        rfl
      · exact hout t x hx
    · intro h
      funext i
      apply e.injective
      rw [← hu, h]
      rfl
  exact ⟨p,⟨hit.symm ▸ time,der⟩,eq⟩

/-- Exact positive binomial transform, including k = 0 and n = 0.
Compare OMA.R_oeis_a345453_R3_H3_R2.support_factor in the sibling reduction.
Here the inverse uses the parent orbit embedding directly. -/
theorem supports :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    ∀ n k, count n k = ∑ j ∈ range (n + 1), n.choose j * D j k := by
  intro D n k
  apply Nat.le_antisymm _ (support_bound n k)
  let L := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k
  let S (p : Equiv.Perm (Fin n)) := univ.filter fun x => p x ≠ x
  have fit : (L : Set _).MapsTo (fun p => (S p).card) (range (n+1)) := by
    intro p _
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (by simpa using card_le_univ (S p))
  change L.card ≤ _
  rw [card_eq_sum_card_fiberwise fit]
  apply sum_le_sum
  intro j _
  let A := L.filter fun p => (S p).card = j
  let B := (univ : Finset (Fin n)).powersetCard j
  let V := univ.filter fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x
  let R (s : ↥B) := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
  let b (p : ↥A) : ↥B := ⟨S p.val,mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp p.property).2⟩⟩
  have moves (p : ↥A) (y : Fin n) : y ∈ Set.range (R (b p)) ↔ p.val y ≠ y := by
    have he : Set.range (R (b p)) = (S p.val : Set (Fin n)) := range_orderEmbOfFin _ _
    rw [he]
    simp [S]
  have h (p : ↥A) : ∃ q : ↥V, ∀ i, R (b p) (q.val i) = p.val (R (b p) i) := by
    obtain ⟨q,hq,e⟩ := compress (R (b p)) p.val (moves p)
      (mem_filter.mp (mem_filter.mp p.property).1).2
    exact ⟨⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩,e⟩
  choose q hq using h
  let f (p : ↥A) : ↥B × ↥V := (b p,q p)
  have inj : Function.Injective f := by
    intro p r he
    have hb : b p = b r := congrArg Prod.fst he
    have hv : q p = q r := congrArg Prod.snd he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hc : x ∈ Set.range (R (b p))
    · obtain ⟨i,rfl⟩ := hc
      rw [← hq p, hb, hv, hq r]
    · have ho : x ∉ Set.range (R (b r)) := hb ▸ hc
      exact (not_ne_iff.mp (mt (moves p x).mpr hc)).trans
        (not_ne_iff.mp (mt (moves r x).mpr ho)).symm
  simpa only [A, B, D, V, Fintype.card_prod, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- Shift by a fixed number of slots and discard the nonnegative prefix. -/
theorem shifted (f : ℕ → ℕ) {n j : ℕ} (h : j ≤ n) :
    (∑ i ∈ range (n - j + 1), f (j+i)) ≤ ∑ i ∈ range (n+1), f i := by
  conv_rhs => rw [show n+1=j+(n-j+1) by omega, sum_range_add]
  exact Nat.le_add_left _ _

theorem two_marks (r : ℕ) :
    (r+2)*2^r = 2 * ∑ i ∈ range (r+1), r.choose i * (i+1) := by
  have h : (∑ i ∈ range (r+1), r.choose i * (i+1)) =
      (∑ i ∈ range (r+1), i * r.choose i) + ∑ i ∈ range (r+1), r.choose i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [h,Nat.sum_range_mul_choose,Nat.sum_range_choose]
  cases r with
  | zero => rfl
  | succ r => rw [Nat.succ_sub_one,pow_succ]; ring

/-- A binomial transform for output support, a second for the letters
still moving after the first step. Keep the multiplicity of the mark. -/
theorem binomial_marks (d : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range (n+1), n.choose j * d j * ((n-j+2)*2^(n-j))) ≤
    2 * ∑ i ∈ range (n+1), n.choose i *
        ∑ j ∈ range (i+1), i.choose j * d j * (i-j+1) := by
  have extend (i : ℕ) (hi : i ≤ n) :
      (∑ j ∈ range (i+1), i.choose j * d j * (i-j+1)) =
      ∑ j ∈ range (n+1), i.choose j * d j * (i-j+1) := by
    apply sum_subset (range_mono (by omega : i+1 ≤ n+1))
    intro j _ h
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at h; omega),zero_mul,zero_mul]
  have swap : (∑ i ∈ range (n+1), n.choose i *
        ∑ j ∈ range (i+1), i.choose j * d j * (i-j+1)) =
        ∑ j ∈ range (n+1), ∑ i ∈ range (n+1),
          n.choose i * (i.choose j * d j * (i-j+1)) := by
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [extend i (mem_range_succ_iff.mp hi),mul_sum]
  rw [swap,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range_succ_iff.mp hj
  apply le_trans _ (Nat.mul_le_mul_left 2
    (shifted (fun i => n.choose i * (i.choose j * d j * (i-j+1))) hj'))
  rw [two_marks, mul_left_comm (n.choose j * d j), mul_sum]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  rw [Nat.add_sub_cancel_left]
  have perm : n.choose (j+i) * (j+i).choose j = n.choose j * (n-j).choose i := by
    rw [Nat.choose_mul (Nat.le_add_right j i),Nat.add_sub_cancel_left]
  apply le_of_eq
  calc
    _ = n.choose j * (n-j).choose i * d j * (i+1) := by ring
    _ = _ := by rw [← perm]; ring

/-- No auxiliary distributions are required on the left. The marked bound
is applied separately at each support size before the sums are interchanged. -/
theorem moment :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    ∀ n k : ℕ, 2 ≤ n →
    (∑ j ∈ range (n+1),
      n.choose j * D j k * ((n-j)^2 * (n-j-1) * 2^(n-j))) ≤
      16 * (n*(n-1)) * count n (k+1) := by
  intro D n k hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have first :
      (∑ i ∈ range (m+1), m.choose i *
        ∑ j ∈ range (i+1), i.choose j * D j k * (i-j+1)) ≤
      2 * count (m+2) (k+1) := by
    have inc : (∑ i ∈ range (m+1), (m+2).choose (i+2) * D (i+2) (k+1)) ≤
        count (m+2) (k+1) := by
      have h : (∑ i ∈ range (m+2+1), (m+2).choose i * D i (k+1)) ≤ count (m+2) (k+1) :=
        support_bound (m+2) (k+1)
      rw [show m+2+1=2+(m+1) by omega, sum_range_add] at h
      simp only [add_comm 2] at h
      exact le_trans (Nat.le_add_left _ _) h
    apply le_trans _ (Nat.mul_le_mul_left 2 inc)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have add (a b : ℕ) : a.choose b ≤ (a+1).choose (b+1) := by
      rw [Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
    have le := (add m i).trans (add (m+1) (i+1))
    exact (Nat.mul_le_mul le (layer_recurrence i k)).trans_eq (by
      change _ * (2 * D (i+2) (k+1)) = _
      ring)
  have trans := (binomial_marks (fun j => D j k) m).trans (Nat.mul_le_mul_left 2 first)
  let c := (m+2)*(m+1)
  have hsum := Nat.mul_le_mul_left (4*c) trans
  rw [show m+2-1=m+1 by omega]
  apply le_trans _ (le_trans hsum (show 4*c*(2*(2*count (m+2) (k+1))) ≤
      16*((m+2)*(m+1))*count (m+2) (k+1) by dsimp [c]; exact le_of_eq (by ring)))
  rw [mul_sum]
  let term (j : ℕ) :=
    (m+2).choose j * D j k * ((m+2-j)^2 * (m+2-j-1) * 2^(m+2-j))
  have trim : (∑ j ∈ range (m+2+1), term j) = ∑ j ∈ range (m+1), term j := by
    rw [sum_range_succ, sum_range_succ]
    simp [term]
  change (∑ j ∈ range (m+2+1), term j) ≤ _
  rw [trim]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range_succ_iff.mp hj
  have fixed : (m+2).choose j * (m+2-j) * (m+1-j) = m.choose j * c := by
    rw [← Nat.choose_mul_succ_eq (m+1) j]
    unfold c
    calc
      _ = (m+1).choose j * (m+1-j) * (m+2) := by ring
      _ = _ := by rw [← Nat.choose_mul_succ_eq m j]; ring
  dsimp [term]
  rw [show m+2-j-1=m+1-j by omega,
      show 2^(m+2-j) = 2^(m-j)*4 by rw [show m+2-j=m-j+2 by omega,pow_add]; rfl]
  apply le_of_eq
  calc
    _ = (m+2).choose j * (m+2-j) * (m+1-j) * D j k * (m+2-j) * (2^(m-j)*4) := by ring
    _ = _ := by rw [fixed,show m+2-j=m-j+2 by omega]; ring

/-- Multiplication by the number of fixed letters is differentiation
of the generating polynomial of the binomial transform at one. -/
theorem fixed_sum :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    ∀ n k : ℕ, 1 ≤ n →
      n * count (n-1) k =
      ∑ j ∈ range (n+1), n.choose j * D j k * (n-j) := by
  intro D n k hn
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  change (r+1)*count r k = _
  have h : count r k = ∑ j ∈ range (r+1), r.choose j * D j k := supports r k
  rw [h, mul_sum, sum_range_succ _ (r+1), Nat.sub_self, mul_zero, add_zero]
  apply sum_congr rfl
  intro j _
  calc
    _ = r.choose j * (r + 1) * D j k := by ring
    _ = _ := by rw [Nat.choose_mul_succ_eq]; ring

theorem linear_cost (A t f : ℕ) (ht : 0 < t) (h : A ≤ t^2 * (t-1) * 2^t) :
    A * f ≤ A * (t-1) + f^2 * (f-1) * 2^f := by
  by_cases hf : f < t
  · exact le_trans (Nat.mul_le_mul_left A (show f ≤ t-1 by omega)) (Nat.le_add_right _ _)
  have le : t ≤ f := by omega
  have step : f-t+1 ≤ 2^(f-t) := by
    have hlt : f-t < 2^(f-t) := (f-t).lt_two_pow_self
    omega
  calc
    A * f = A * (t-1) + A * (f-t+1) := by
      rw [← mul_add, show t-1+(f-t+1)=f by omega]
    _ ≤ A * (t-1) + t^2 * (t-1) * 2^t * 2^(f-t) :=
      Nat.add_le_add_left (Nat.mul_le_mul h step) _
    _ = A * (t-1) + t^2 * (t-1) * 2^f := by
      rw [mul_assoc (t^2 * (t-1)),← pow_add,Nat.add_sub_of_le le]
    _ ≤ _ := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left le 2) (by omega))) _

/-- A same-column sufficient condition. At order n the mean number of
fixed labels on the k-th level need only reach t. No division by a
possibly zero count occurs in the statement. -/
theorem mean_test {n k t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    (cost : 16 * (n * (n-1)) ≤ t^2 * (t-1) * 2^t)
    (mean : t * count n k ≤ n * count (n-1) k) :
    count n k ≤ count n (k+1) := by
  let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
  let c := 16 * (n * (n-1))
  have fixed : n * count (n-1) k =
      ∑ j ∈ range (n+1), n.choose j * D j k * (n-j) :=
    fixed_sum n k (by omega)
  have all : count n k = ∑ j ∈ range (n+1), n.choose j * D j k := supports n k
  have bound : (∑ j ∈ range (n+1),
      n.choose j * D j k * ((n-j)^2 * (n-j-1) * 2^(n-j))) ≤ c * count n (k+1) :=
    moment n k hn
  have sumle :
      c * (n * count (n-1) k) ≤
      c * (t-1) * count n k + c * count n (k+1) := by
    apply le_trans _ (Nat.add_le_add_left bound _)
    rw [fixed,all,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h := Nat.mul_le_mul_left (n.choose j * D j k) (linear_cost c t (n-j) ht cost)
    calc
      _ = n.choose j * D j k * (c * (n-j)) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have pos : 0 < c := by
    dsimp [c]
    have : 0 < n-1 := by omega
    positivity
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_of_add_le_add_left (a:=c * (t-1) * count n k)
  calc
    c * (t-1) * count n k + c * count n k = c * (t * count n k) := by
      conv_rhs => rw [← Nat.sub_add_cancel ht]
      ring
    _ ≤ c * (n * count (n-1) k) := Nat.mul_le_mul_left _ mean
    _ ≤ _ := sumle

/-- A small exceptional set. The quadratic is the largest possible
order when the quotient is fixed and n+1 ≥ k(k+2). -/
theorem scale (q : ℕ) (hq : 9 ≤ q) :
    16 * (q^2+4*q+2)^2 ≤ q^2 * (q-1) * 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have grow : 4*((q+1)^2+4*(q+1)+2) ≤ 5*(q^2+4*q+2) := by
      nlinarith [Nat.mul_le_mul_left q hq]
    have sq : (4*((q+1)^2+4*(q+1)+2))^2 ≤ (5*(q^2+4*q+2))^2 :=
      Nat.pow_le_pow_left grow 2
    calc
      _ = (4*((q+1)^2+4*(q+1)+2))^2 := by ring
      _ ≤ _ := sq
      _ = 25*(q^2+4*q+2)^2 := by ring
      _ ≤ 32*(q^2+4*q+2)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = 2*(16*(q^2+4*q+2)^2) := by ring
      _ ≤ 2*(q^2*(q-1)*2^q) := Nat.mul_le_mul_left 2 ih
      _ = q^2*(q-1)*2^(q+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.le_succ q) 2) (by omega))

/-- The failed threshold implies both finite cutoffs. -/
theorem small_order {n k : ℕ} (hs : 5*(k+1) ≤ n+1)
    (hk : k*(k+2) ≤ n+1)
    (hbad : ¬ 16*(n*(n-1)) ≤ ((n-k)/(k+1))^2 * ((n-k)/(k+1)-1) * 2^((n-k)/(k+1))) :
    n ≤ 98 ∧ k ≤ 9 := by
  let q := (n-k)/(k+1)
  have up : n-k < (q+1)*(k+1) := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp (Nat.lt_succ_self _)
  have bound : k ≤ q+1 := by
    by_contra! h
    have bad := Nat.mul_le_mul_right (k+1) (show q+2 ≤ k by omega)
    nlinarith [Nat.sub_add_cancel (by omega : k ≤ n)]
  have size : n ≤ q^2+4*q+2 := by
    have prod := Nat.mul_le_mul_left (q+1) (show k+1 ≤ q+2 by omega)
    nlinarith [Nat.sub_add_cancel (by omega : k ≤ n)]
  have small : q ≤ 8 := by
    by_contra! h
    apply hbad
    apply le_trans _ (scale q h)
    rw [pow_two (q^2+4*q+2)]
    exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul size (by omega))
  have hsq := Nat.pow_le_pow_left small 2
  constructor <;> omega

theorem diagonal (m i a : ℕ) :
    m.choose i ≤ (a+m).choose (a+i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add,Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem reserve (m i k : ℕ) :
    (k+m).choose (k+i) * (k+i).descFactorial k =
      (k+m).descFactorial k * m.choose i := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  have perm : (k+m).choose (k+i) * (k+i).choose k = (k+m).choose k * m.choose i := by
    rw [Nat.choose_mul (Nat.le_add_right k i),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  calc
    _ = k.factorial * ((k+m).choose (k+i) * (k+i).choose k) := by ring
    _ = _ := by rw [perm];ring

theorem extra_one (m i k : ℕ) :
    (k+m+1).choose (k+i) * (k+i).descFactorial k * (m+1-i) =
      (k+m+1).descFactorial (k+1) * m.choose i := by
  rw [show m+1-i=k+m+1-(k+i) by omega,mul_right_comm,← Nat.choose_mul_succ_eq,
    mul_right_comm,reserve,Nat.succ_descFactorial_succ]
  ring

theorem window (f : ℕ → ℕ) {n m j : ℕ} (h : j+m ≤ n) :
    (∑ i ∈ range (m+1), f (j+i)) ≤ ∑ i ∈ range (n+1), f i := by
  apply le_trans _ (shifted f (show j ≤ n by omega))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun _ _ _ => Nat.zero_le _)

/-- Keep the extra mark at every layer. For fixed k the polynomial
factor in this lower bound has the same degree as the upper bound. -/
theorem many_deranged :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    ∀ k m, (k+m).descFactorial k * k^m ≤ 2^k * D (3*k+m) k := by
  intro D k
  induction k with
  | zero =>
    intro m
    cases m with
    | zero =>
      change 1 ≤ D 0 0
      apply card_pos.mpr
      refine ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _,⟨rfl, fun _ _ => Nat.zero_le _⟩,?_⟩⟩
      exact fun x => Fin.elim0 x
    | succ m => simp
  | succ k ih =>
    intro m
    let b := 3*k+m+1
    have layer : (∑ j ∈ range (b+1), b.choose j * D j k * (b-j+1)) ≤ 2 * D (b+2) (k+1) :=
      layer_recurrence b k
    have tail := (window (fun j => b.choose j * D j k * (b-j+1))
      (show 3*k + m ≤ b by dsimp [b]; omega)).trans layer
    rw [show 3*(k+1)+m = b+2 by dsimp [b]; omega, pow_succ 2,mul_assoc (2^k)]
    apply le_trans _ (Nat.mul_le_mul_left (2^k) tail)
    have expand : (k+1)^m = ∑ i ∈ range (m+1), m.choose i * k^i := by
      rw [add_pow]
      apply sum_congr rfl
      intro i _
      simp only [one_pow,mul_one,Nat.cast_id,mul_comm]
    rw [expand,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    have slots : (k+m+1).choose (k+i) ≤ b.choose (3*k+i) := by
      rw [show b = 2*k+(k+m+1) by dsimp [b]; omega,show 3*k+i=2*k+(k+i) by omega]
      exact diagonal _ _ _
    have cap : m+1-i ≤ b-(3*k+i)+1 := by dsimp [b];omega
    calc
      _ = (k+m+1).descFactorial (k+1) * m.choose i * k^i := by
        rw [show k+1+m=k+m+1 by omega,mul_assoc]
      _ = (k+m+1).choose (k+i) * ((k+i).descFactorial k * k^i) * (m+1-i) := by
        rw [← extra_one]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul slots (ih i)) cap
      _ = _ := by ring

theorem many_all (k m : ℕ) :
    (k+m).descFactorial k * (k+1)^m ≤ 2^k * count (3*k+m) k := by
  let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
  have lower : (∑ j ∈ range (3*k+m+1), (3*k+m).choose j * D j k) ≤ count (3*k+m) k :=
    support_bound _ _
  have slice := (window (fun j => (3*k+m).choose j * D j k)
    (show 3*k+m ≤ 3*k+m from le_rfl)).trans lower
  apply le_trans _ (Nat.mul_le_mul_left _ slice)
  have expand : (k+1)^m = ∑ i ∈ range (m+1), m.choose i * k^i := by
    rw [add_pow]
    apply sum_congr rfl
    intro i _
    simp only [one_pow,mul_one,Nat.cast_id,mul_comm]
  rw [expand,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have slots : (k+m).choose (k+i) ≤ (3*k+m).choose (3*k+i) := by
    rw [show 3*k+m=2*k+(k+m) by omega,show 3*k+i=2*k+(k+i) by omega]
    exact diagonal _ _ _
  have ih : (k+i).descFactorial k * k^i ≤ 2^k * D (3*k+i) k := many_deranged k i
  calc
    _ = (k+m).choose (k+i) * ((k+i).descFactorial k * k^i) := by
      rw [← mul_assoc,← mul_assoc,reserve]
    _ ≤ _ := Nat.mul_le_mul slots ih
    _ = _ := by ring

/-- Unconditional two-sided bound at each positive power of the
polynomial factor. The upper half is the catalogue bound from R1. -/
theorem two_sided {n k : ℕ} (h : 3*k ≤ n) :
    ((n-2*k).descFactorial k * (k+1)^(n-3*k) ≤ 2^k * count n k) ∧
    count n k ≤ n.descFactorial k * (k+1)^(n-k) := by
  constructor
  · have a := many_all k (n-3*k)
    rwa [Nat.add_sub_of_le h,show k+(n-3*k)=n-2*k by omega] at a
  · apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n-k))
    rw [← mul_assoc, Nat.factorial_mul_descFactorial (by omega : k ≤ n), mul_comm _ (count n k)]
    exact OptimistCodes.catalogue_bound n k (by omega)

theorem numerical {n k : ℕ} (hk : 3*(k+1) ≤ n)
    (cover : 2^(k+1) * (n.descFactorial k * (k+1)^(n-k)) ≤
      (n-2*(k+1)).descFactorial (k+1) * (k+2)^(n-3*(k+1))) :
    count n k ≤ count n (k+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+1) by positivity)
  exact (Nat.mul_le_mul_left _ (two_sided (by omega : 3*k ≤ n)).2).trans
    (cover.trans (two_sided hk).1)
end OptimistMarks

namespace OMA.R_oeis_a345453_R1_H1_R1_H2_R1

open OMA.S_oeis_a345453 OptimistMarks

/-- A finite exceptional set. It consists of 71 pairs, not every order
in the listed rectangle. For example (27,3) already passes the threshold. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k ≤ 9 → n ≤ 98 → 5*(k+1) ≤ n+1 → k*(k+2) ≤ n+1 →
    let q := (n-k)/(k+1)
    q^2 * (q-1) * 2^q < 16 * (n*(n-1)) →
    count n k ≤ count n (k+1)

/-- Only column k occurs here. A sufficient way to find t is to show
(n-k) T(n,k) ≤ n (k+1) T(n-1,k) and use t = q. Smaller values of t are
allowed whenever they cover the stated cost. -/
def H2 : Prop :=
  ∀ n k : ℕ, 15 ≤ n → 3 ≤ k → 5*(k+1) ≤ n+1 → k*(k+2) ≤ n+1 →
    n < 2*(k+1) + 4*(k+1)^2*(Nat.clog 2 (k+1)+1) →
    (k+2)^(n-2*k) < 2^(k+1) * n.descFactorial k * (k+1)^(n-k) + 2 * (k+1)^(n-2*k) →
    (n-2*(k+1)).descFactorial (k+1) * (k+2)^(n-3*(k+1)) <
      2^(k+1) * (n.descFactorial k * (k+1)^(n-k)) →
    let q := (n-k)/(k+1)
    16 * (n*(n-1)) ≤ q^2 * (q-1) * 2^q →
    ∃ t : ℕ, 0 < t ∧ 16 * (n*(n-1)) ≤ t^2 * (t-1) * 2^t ∧
      t * count n k ≤ n * count (n-1) k

theorem main : H1 → H2 → OMA.R_oeis_a345453_R1_H1_R1.H2 := by
  intro finiteCase meanCase n k hn hk lower start cap old
  by_cases cheap : 2^(k+1) * (n.descFactorial k * (k+1)^(n-k)) ≤
      (n-2*(k+1)).descFactorial (k+1) * (k+2)^(n-3*(k+1))
  · exact numerical (by omega) cheap
  let q := (n-k)/(k+1)
  by_cases good : 16 * (n*(n-1)) ≤ q^2 * (q-1) * 2^q
  · obtain ⟨t,ht,ct,mt⟩ := meanCase n k hn hk lower start cap old (lt_of_not_ge cheap) good
    exact mean_test (by omega) ht ct mt
  · obtain ⟨hn',hk'⟩ := small_order lower start good
    exact finiteCase n k hk hk' hn' lower start (lt_of_not_ge good)

end OMA.R_oeis_a345453_R1_H1_R1_H2_R1
