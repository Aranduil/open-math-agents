import OMAReductions.R_oeis_a221218_R3_H2_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A221218
-- Uses advance from @planet-poler-egion's reduction of the finite interval.
/-!
# Consecutive semiprime reductions on a nonperiodic trajectory

Let S count single semiprime sums in the first N steps and R count
pairs of successive semiprime sums starting in those steps. Put H_i
equal to the sum of the two entries at time i.

For every starting index n with no repeated state we prove
  k R ≤ k 4^k + 3 N + H_0 + H_1.
In particular R = O(N/log N). Two consecutive reductions take square
roots, so large outputs cost height. Small outputs use up distinct pairs.
The remaining questions concern the frequency of single reductions and
the correlation between successive reductions.
-/

namespace OMA.R_oeis_a221218_R3_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a221218 Finset

lemma state_pos (n i : ℕ) : 0 < (st n i).1 ∧ 0 < (st n i).2 := by
  induction i with
  | zero =>
    rw [st]
    exact ⟨(Nat.prime_nth_prime _).pos,(Nat.prime_nth_prime _).pos⟩
  | succ i ih =>
    rw [st]
    refine ⟨ih.2,?_⟩
    change 0 < f ((st n i).1+(st n i).2)
    unfold f
    split
    · exact Nat.minFac_pos _
    · omega

lemma root_drop {u : ℕ} (hu : 0 < u) (e : u.primeFactorsList.length=2) :
    f u ^ 2 ≤ u := by
  rw [f,if_pos e]
  apply Nat.minFac_sq_le_self hu
  intro hp
  rw [Nat.primeFactorsList_prime hp] at e
  simp at e

lemma heights {n : ℕ} {h : ℕ → ℕ} (e : ∀ i, h i = (st n i).1+(st n i).2) (i : ℕ) :
    0 < h i ∧ h (i+1) ≤ 2*h i ∧ h (i+2) = f (h i)+f (h (i+1)) := by
  have v := state_pos n i
  have u : 0 < h i := by rw [e];omega
  have d : f (h i) ≤ h i := by
    unfold f
    split
    · exact Nat.minFac_le u
    · exact le_rfl
  refine ⟨u,?_,?_⟩
  · rw [e (i+1), st]
    change (st n i).2 + f ((st n i).1 + (st n i).2) ≤ 2*h i
    rw [← e i]
    have := e i
    omega
  · rw [e (i+2),st]
    change (st n (i+1)).2 + f ((st n (i+1)).1+(st n (i+1)).2) = _
    rw [← e (i+1),st,e i]

lemma two_step {n : ℕ} {h : ℕ → ℕ} (e : ∀ i, h i = (st n i).1+(st n i).2)
    {i : ℕ} (a : (h i).primeFactorsList.length=2)
    (b : (h (i+1)).primeFactorsList.length=2) :
    h (i+2)^2 ≤ 6*h i := by
  obtain ⟨u,v,w⟩ := heights e i
  rw [w]
  have aux (x y : ℕ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
    have u : ((x:ℤ)+y)^2 ≤ 2*((x:ℤ)^2+(y:ℤ)^2) := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast u
  apply (aux _ _).trans
  have ha := root_drop u a
  have hb := root_drop (heights e (i+1)).1 b
  omega

lemma telescope (h : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (base : ∀ i, h (i+2) ≤ 8*h i)
    (fall : ∀ i, P i → 2^k*h (i+2) ≤ 8*h i) (N : ℕ) :
    2^(k*((range N).filter P).card)*h N*h (N+1) ≤ 8^N*h 0*h 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hn : N ∉ (range N).filter P := by simp
    rw [range_add_one,filter_insert]
    by_cases hp : P N
    · rw [if_pos hp,card_insert_of_notMem hn,mul_add,mul_one,pow_add]
      calc
        _ = 2^(k*((range N).filter P).card)*h (N+1)*(2^k*h (N+2)) := by ring
        _ ≤ 2^(k*((range N).filter P).card)*h (N+1)*(8*h N) :=
          Nat.mul_le_mul_left _ (fall N hp)
        _ = 8*(2^(k*((range N).filter P).card)*h N*h (N+1)) := by ring
        _ ≤ 8*(8^N*h 0*h 1) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ];ring
    · rw [if_neg hp]
      calc
        _ ≤ 2^(k*((range N).filter P).card)*h (N+1)*(8*h N) :=
          Nat.mul_le_mul_left _ (base N)
        _ = 8*(2^(k*((range N).filter P).card)*h N*h (N+1)) := by ring
        _ ≤ 8*(8^N*h 0*h 1) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ];ring

lemma large_outputs (h : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (pos : ∀ i, 0 < h i) (base : ∀ i, h (i+2) ≤ 8*h i)
    (fall : ∀ i, P i → 2^k*h (i+2) ≤ 8*h i) (N : ℕ) :
    k*((range N).filter P).card ≤ 3*N + h 0 + h 1 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine le_trans ?_ ((telescope h k P base fall N).trans ?_)
  · exact (Nat.le_mul_of_pos_right _ (pos N)).trans
      (Nat.le_mul_of_pos_right _ (pos (N+1)))
  · rw [pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
      (Nat.le_of_lt Nat.lt_two_pow_self)) (Nat.le_of_lt Nat.lt_two_pow_self)

/-- A nonrepeating trajectory has few adjacent reductions. -/
theorem adjacent_bound {n : ℕ} (inj : Function.Injective (st n)) {h : ℕ → ℕ}
    (e : ∀ i, h i = (st n i).1+(st n i).2) (N k : ℕ) :
    k * ((range N).filter (fun i => (h i).primeFactorsList.length=2 ∧
      (h (i+1)).primeFactorsList.length=2)).card ≤ k*4^k + 3*N + h 0 + h 1 := by
  let T := (range N).filter (fun i => (h i).primeFactorsList.length=2 ∧
    (h (i+1)).primeFactorsList.length=2)
  have hs : (T.filter (fun i => h (i+2) ≤ 2^k)).card ≤ 4^k := by
    have count : ((range (2^k)) ×ˢ (range (2^k))).card = 4^k := by
      rw [card_product,card_range,← mul_pow]; rfl
    rw [← count]
    apply card_le_card_of_injOn (fun i => st n (i+2))
    · intro i hi
      have hx : h (i+2) ≤ 2^k := (mem_filter.mp hi).2
      rw [e] at hx
      have hv := state_pos n (i+2)
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega),mem_range.mpr (by dsimp only; omega)⟩
    · intro i _ j _ eq
      exact Nat.add_right_cancel (inj eq)
  have hl : k * (T.filter (fun i => ¬ h (i+2) ≤ 2^k)).card ≤ 3*N + h 0 + h 1 := by
    unfold T
    rw [filter_filter]
    apply large_outputs h k _ (fun i => (heights e i).1)
    · intro i
      have := (heights e i).2.1
      have : h (i+2) ≤ 2*h (i+1) := (heights e (i+1)).2.1
      omega
    · rintro i ⟨⟨a,b⟩,u⟩
      calc
        _ ≤ h (i+2)*h (i+2) := Nat.mul_le_mul_right _ (by omega)
        _ = h (i+2)^2 := (sq _).symm
        _ ≤ 6*h i := two_step e a b
        _ ≤ _ := by omega
  change k*T.card ≤ _
  rw [← card_filter_add_card_filter_not (s:=T) (fun i => h (i+2) ≤ 2^k),mul_add]
  have := Nat.mul_le_mul_left k hs
  omega

lemma collision {n i j : ℕ} (l : i < j) (e : st n i = st n j) :
    ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, b n (m+p) = b n m := by
  refine ⟨i,j-i,by omega,?_⟩
  intro m hm
  unfold b
  rw [show m+(j-i)=j+(m-i) by omega, show m = i+(m-i) from (Nat.add_sub_of_le hm).symm] -- normalize
  simp only [Nat.add_sub_cancel_left]
  rw [OMA.R_oeis_a221218_R3_H2_R1_H1_R1.advance,
    OMA.R_oeis_a221218_R3_H2_R1_H1_R1.advance n i, e]

lemma count_test {N k S R C h₀ h₁ : ℕ}
    (m : (k+1)*4^k ≤ N)
    (lower : C*(5+h₀+h₁)*N^2 < k*S^2)
    (corr : S^2 ≤ C*N*(R+1))
    (upper : k*R ≤ k*4^k + 3*N + h₀ + h₁) : False := by
  have k1 : k+1 ≤ N :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (4:ℕ)^k)).trans m
  have v : k*4^k ≤ N := (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans m
  have w : k*(R+1) ≤ (5+h₀+h₁)*N := by
    have x := Nat.le_mul_of_pos_right h₀ (by omega : 0 < N)
    have y := Nat.le_mul_of_pos_right h₁ (by omega : 0 < N)
    rw [mul_add,mul_one,add_mul,add_mul]
    omega
  apply (not_le_of_gt lower)
  calc
    _ ≤ k*(C*N*(R+1)) := Nat.mul_le_mul_left _ corr
    _ = C*N*(k*(R+1)) := by ring
    _ ≤ C*N*((5+h₀+h₁)*N) := Nat.mul_le_mul_left _ w
    _ = _ := by ring

/-- Frequency of single semiprime sums on arbitrarily favorable prefixes.
The threshold permits density tending to zero. -/
def H1 : Prop :=
  let h := fun i => (st 280 i).1+(st 280 i).2
  ∀ D : ℕ, ∃ k N : ℕ, (k+1)*4^k ≤ N ∧
    D*N^2 < k*((range N).filter (fun i => (h i).primeFactorsList.length=2)).card^2

/-- A lower correlation bound. The addition of one allows prefixes
with no adjacent semiprime sums. -/
def H2 : Prop :=
  let h := fun i => (st 280 i).1+(st 280 i).2
  ∃ C : ℕ, ∀ N : ℕ,
    ((range N).filter (fun i => (h i).primeFactorsList.length=2)).card^2 ≤
      C*N*(((range N).filter (fun i => (h i).primeFactorsList.length=2 ∧
        (h (i+1)).primeFactorsList.length=2)).card+1)

theorem main : H1 → H2 → OMA.R_oeis_a221218_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2
  let h := fun i => (st 280 i).1+(st 280 i).2
  obtain ⟨C,hC⟩ := h2
  obtain ⟨k,N,m,l⟩ := h1 (C*(5+h 0+h 1))
  by_cases hi : Function.Injective (st 280)
  · exact (count_test m l (hC N) (adjacent_bound hi (h:=h) (fun _ => rfl) N k)).elim
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,eq,ne⟩ := hi
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact collision lt eq
    · exact collision gt eq.symm

end OMA.R_oeis_a221218_R3_H2_R1_H1_R1_H1_R1
