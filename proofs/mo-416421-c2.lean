import OMAStatements.S_mo_416421_c2

-- Upstream: lefttosolve statements/mo-416421-c2.lean (declaration OMA.S_mo_416421_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (the route of Darij Grinberg's comment on the question): Newton's identity
-- (n+1) h_(n+1) = ∑_(i ≤ n) p_(i+1) h_(n-i), proved here by comparing monomial coefficients
-- (a monomial x^D of degree n+1 is counted ∑_a D_a = n+1 times); multiplied by n! it reads
-- (n+1)! h_(n+1) = ∑_i C(n,i) (i! p_(i+1)) ((n-i)! h_(n-i)), and strong induction gives both inclusions.

namespace OMA.P_mo_416421_c2

open MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Total degree of an exponent vector. -/
noncomputable def deg (D : σ →₀ ℕ) : ℕ := Multiset.card (Finsupp.toMultiset D)

lemma deg_eq_sum (D : σ →₀ ℕ) : deg D = ∑ a, D a := by
  unfold deg
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype]
  · rfl
  · intro; rfl

lemma deg_add (D E : σ →₀ ℕ) : deg (D + E) = deg D + deg E := by
  simp [deg, map_add]

lemma deg_single (a : σ) (k : ℕ) : deg (Finsupp.single a k) = k := by
  simp [deg]

lemma prod_X_eq (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ ℤ)).prod = monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul, one_mul]

lemma coeff_hsymm (m : ℕ) (D : σ →₀ ℕ) :
    coeff D (hsymm σ ℤ m) = if deg D = m then 1 else 0 := by
  unfold hsymm
  rw [coeff_sum]
  simp only [prod_X_eq, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (Sym.mk (Finsupp.toMultiset D) h) (Finset.mem_univ _)]
    · simp
    · intro s _ hs
      rw [if_neg]
      intro hD
      apply hs
      apply Sym.ext
      change (s : Multiset σ) = Finsupp.toMultiset D
      rw [← hD, Multiset.toFinsupp_toMultiset]
      rfl
  · refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [if_neg]
    intro hD
    apply h
    rw [← hD, deg, Multiset.toFinsupp_toMultiset]
    exact s.2

lemma psum_eq (k : ℕ) : psum σ ℤ k = ∑ a, monomial (Finsupp.single a k) 1 := by
  simp [psum, X_pow_eq_monomial]

lemma count_le (d n : ℕ) (hd : d ≤ n + 1) :
    (∑ i ∈ Finset.range (n + 1), if i + 1 ≤ d then (1 : ℤ) else 0) = d := by
  rw [Finset.sum_boole]
  have : (Finset.range (n + 1)).filter (fun i => i + 1 ≤ d) = Finset.range d := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

/-- Newton's identity for the complete homogeneous symmetric polynomials. -/
lemma newton_h (n : ℕ) :
    C ((n + 1 : ℕ) : ℤ) * hsymm σ ℤ (n + 1) =
      ∑ i ∈ Finset.range (n + 1), psum σ ℤ (i + 1) * hsymm σ ℤ (n - i) := by
  ext D
  rw [coeff_C_mul, coeff_hsymm, coeff_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1), coeff D (psum σ ℤ (i + 1) * hsymm σ ℤ (n - i)) =
      ∑ a, if i + 1 ≤ D a then (if deg D = n + 1 then 1 else 0) else 0 := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [psum_eq, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [coeff_monomial_mul', one_mul]
    by_cases hle : i + 1 ≤ D a
    · have hs : Finsupp.single a (i + 1) ≤ D := Finsupp.single_le_iff.2 hle
      rw [if_pos hs, if_pos hle, coeff_hsymm]
      have hdeg : deg D = deg (D - Finsupp.single a (i + 1)) + (i + 1) := by
        conv_lhs => rw [← tsub_add_cancel_of_le hs]
        rw [deg_add, deg_single]
      congr 1
      apply propext
      omega
    · rw [if_neg (fun hs => hle (Finsupp.single_le_iff.1 hs)), if_neg hle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  split_ifs with h
  · have hD : ∀ a, D a ≤ n + 1 := by
      intro a
      rw [← h, deg_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [Finset.sum_congr rfl (fun a _ => count_le (D a) n (hD a)), ← Nat.cast_sum,
      ← deg_eq_sum, h, mul_one]
  · simp

/-- Newton's identity multiplied by `n!`. -/
lemma scaled (n : ℕ) :
    ((n + 1).factorial : MvPolynomial σ ℤ) * hsymm σ ℤ (n + 1) =
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : MvPolynomial σ ℤ) *
        ((i.factorial : MvPolynomial σ ℤ) * psum σ ℤ (i + 1)) *
        (((n - i).factorial : MvPolynomial σ ℤ) * hsymm σ ℤ (n - i)) := by
  have hN := congrArg (fun q => (n.factorial : MvPolynomial σ ℤ) * q) (newton_h (σ := σ) n)
  rw [Finset.mul_sum] at hN
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : MvPolynomial σ ℤ), mul_assoc,
    ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) (n + 1)]
  rw [show ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) from rfl] at hN
  rw [hN]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hf := Nat.choose_mul_factorial_mul_factorial hi'
  have hf' : ((n.factorial : ℕ) : MvPolynomial σ ℤ) =
      (n.choose i : MvPolynomial σ ℤ) * (i.factorial : MvPolynomial σ ℤ) *
        ((n - i).factorial : MvPolynomial σ ℤ) := by
    rw [← hf]; push_cast; ring
  rw [hf']
  ring

theorem closure_eq :
    Subring.closure (Set.range fun n : ℕ =>
        (n.factorial : MvPolynomial σ ℤ) * psum σ ℤ (n + 1)) =
      Subring.closure (Set.range fun n : ℕ =>
        ((n + 1).factorial : MvPolynomial σ ℤ) * hsymm σ ℤ (n + 1)) := by
  set A := Subring.closure (Set.range fun n : ℕ =>
        (n.factorial : MvPolynomial σ ℤ) * psum σ ℤ (n + 1)) with hA
  set B := Subring.closure (Set.range fun n : ℕ =>
        ((n + 1).factorial : MvPolynomial σ ℤ) * hsymm σ ℤ (n + 1)) with hB
  have hB0 : ∀ m : ℕ, (m.factorial : MvPolynomial σ ℤ) * hsymm σ ℤ m ∈ B := by
    intro m
    cases m with
    | zero => simp [hsymm_zero, B]
    | succ n => exact Subring.subset_closure ⟨n, rfl⟩
  have hAh : ∀ m : ℕ, (m.factorial : MvPolynomial σ ℤ) * hsymm σ ℤ m ∈ A := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      cases m with
      | zero => simp [hsymm_zero, A]
      | succ n =>
        rw [scaled]
        refine Subring.sum_mem _ (fun i hi => ?_)
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        refine Subring.mul_mem _ (Subring.mul_mem _ (natCast_mem _ _)
          (Subring.subset_closure ⟨i, rfl⟩)) (IH (n - i) (by omega))
  apply le_antisymm
  · rw [hA, Subring.closure_le]
    rintro _ ⟨n, rfl⟩
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      have hs := scaled (σ := σ) n
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.factorial_zero,
        hsymm_zero] at hs
      have : (n.factorial : MvPolynomial σ ℤ) * psum σ ℤ (n + 1) =
          ((n + 1).factorial : MvPolynomial σ ℤ) * hsymm σ ℤ (n + 1) -
            ∑ i ∈ Finset.range n, ((n.choose i : ℕ) : MvPolynomial σ ℤ) *
              ((i.factorial : MvPolynomial σ ℤ) * psum σ ℤ (i + 1)) *
              (((n - i).factorial : MvPolynomial σ ℤ) * hsymm σ ℤ (n - i)) := by
        rw [hs]; push_cast; ring
      show (n.factorial : MvPolynomial σ ℤ) * psum σ ℤ (n + 1) ∈ B
      rw [this]
      refine Subring.sub_mem _ (Subring.subset_closure ⟨n, rfl⟩)
        (Subring.sum_mem _ (fun i hi => ?_))
      exact Subring.mul_mem _ (Subring.mul_mem _ (natCast_mem _ _)
        (IH i (Finset.mem_range.1 hi))) (hB0 (n - i))
  · rw [hB, Subring.closure_le]
    rintro _ ⟨n, rfl⟩
    exact hAh (n + 1)

end OMA.P_mo_416421_c2

open OMA.S_mo_416421_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_416421_c2.main := by
  refine ⟨fun x y => ⟨?_, ?_, ?_⟩, fun σ _ _ => OMA.P_mo_416421_c2.closure_eq⟩ <;>
    simp only [h₁, h₂, h₃, p₁, p₂, p₃] <;> ring
