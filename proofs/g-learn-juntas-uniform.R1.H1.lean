import OMAReductions.R_g_learn_juntas_uniform_R1

/-!
# A finite covering estimate for Boolean tables

Credit: @mikkolaaks0
Source: https://www.cs.cmu.edu/~odonnell/papers/juntas.pdf
The sampling subproblem is from @iKzN's reduction of the junta problem.
We allow all 2^n full assignments per column set, counting a pattern
several times. Each block of 2^(2k) rows halves the number of tables
missing any fixed pattern, relative to the total number of tables.
No interpolation or circuit construction is needed for this estimate.
-/

namespace TableCount
open Finset

private lemma split (α : Type) [Fintype α] (p : α → Prop) :
    Nat.card {x // ¬p x} + Nat.card {x // p x} = Nat.card α := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  exact Nat.sub_add_cancel (Fintype.card_subtype_le p)

-- A form of Bernoulli that uses no subtraction, including at a = 0.
private lemma two_terms (a b j : ℕ) :
    a^(j+1) + (j+1)*b*a^j ≤ (a+b)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right a ih
    have g := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (Nat.le_add_right a b) (j+1))
    rw [pow_succ (a+b) (j+1), pow_succ a (j+1)]
    rw [pow_succ a j] at h g ⊢
    linarith only [h, g]

private lemma blocks (a b u d m : ℕ) (hu : 0 < u) (enough : a ≤ u * b)
    (hm : d*u ≤ m) : 2^d * a^m ≤ (a+b)^m := by
  have one : 2 * a^u ≤ (a+b)^u := by
    obtain ⟨j, rfl⟩ : ∃ j, u = j+1 := ⟨u-1, by omega⟩
    apply le_trans _ (two_terms a b j)
    rw [two_mul, pow_succ']
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ enough) _
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [mul_comm d u, pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left one d) (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)

-- Any row can be recovered from a matching row and the lost bits on U.
private lemma count_matching (n k : ℕ) (U : Finset (Fin n)) (h : U.card ≤ 2*k)
    (x : Fin n → Bool) :
    Nat.card (Fin n → Bool) ≤
      2^(2*k) * Nat.card {y : Fin n → Bool // ∀ j ∈ U, y j = x j} := by
  classical
  let f : (Fin n → Bool) → (U → Bool) × {y : Fin n → Bool // ∀ j ∈ U, y j = x j} :=
    fun z => ⟨fun j => z j, ⟨fun j => if j ∈ U then x j else z j,
      fun j hj => if_pos hj⟩⟩
  have inj : Function.Injective f := by
    intro z w e
    funext j
    by_cases hj : j ∈ U
    · exact congrFun (congrArg Prod.fst e) ⟨j,hj⟩
    · have h' := congrFun (congrArg (fun r => r.2.val) e) j
      simpa only [f, if_neg hj] using h'
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod] at hc
  apply hc.trans
  refine Nat.mul_le_mul_right _ ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) h

private lemma miss (n k m : ℕ) (hm : (2*n+2) * 2^(2*k) ≤ m)
    (U : Finset (Fin n)) (h : U.card ≤ 2*k) (x : Fin n → Bool) :
    2^(2*n+2) * Nat.card (Fin m → {y : Fin n → Bool // ¬∀ j ∈ U, y j = x j}) ≤
      Nat.card (Fin m → Fin n → Bool) := by
  have s := split (Fin n → Bool) (fun y => ∀ j ∈ U, y j = x j)
  have f := count_matching n k U h x
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← s]
  apply blocks _ _ _ _ _ (by positivity) _ hm
  exact (Nat.le_add_right _ _).trans (s.le.trans f)

-- In a bad table choose a missed pattern. Conversely any table
-- witnessing a missed pattern fails the covering predicate.
private lemma coverage (n k m : ℕ) (hm : (2*n+2) * 2^(2*k) ≤ m) :
    2 * 2 ^ (m*n) ≤ 3 * Nat.card {xs : Fin m → Fin n → Bool //
      ∀ U : Finset (Fin n), U.card ≤ 2*k → ∀ x : Fin n → Bool,
        ∃ i, ∀ j ∈ U, xs i j = x j} := by
  classical
  let α := Fin m → Fin n → Bool
  let β := Finset (Fin n) × (Fin n → Bool)
  let good (xs : α) := ∀ U : Finset (Fin n), U.card ≤ 2*k →
    ∀ x : Fin n → Bool, ∃ i, ∀ j ∈ U, xs i j = x j
  let W (b : β) := {xs : α // b.1.card ≤ 2*k ∧ ∀ i, ¬∀ j ∈ b.1, xs i j = b.2 j}
  let forget : (Σ b : β, W b) → {xs : α // ¬good xs} := fun ⟨b,w⟩ =>
    ⟨w.val, fun g => by
      obtain ⟨i,hi⟩ := g b.1 w.property.1 b.2
      exact w.property.2 i hi⟩
  have sur : Function.Surjective forget := by
    rintro ⟨xs,h⟩
    unfold good at h
    obtain ⟨U,h⟩ := not_forall.mp h
    obtain ⟨hu,h⟩ := not_forall.mp h
    obtain ⟨x,h⟩ := not_forall.mp h
    have hx := not_exists.mp h
    exact ⟨⟨(U,x), xs, hu, hx⟩, rfl⟩
  have per (b : β) : 2^(2*n+2) * Nat.card (W b) ≤ Nat.card α := by
    by_cases h : b.1.card ≤ 2*k
    · let f : W b → (Fin m → {y : Fin n → Bool // ¬∀ j ∈ b.1, y j = b.2 j}) :=
        fun z i => ⟨z.val i, z.property.2 i⟩
      have inj : Function.Injective f := fun _ _ e =>
        Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
      exact (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f inj)).trans
        (miss n k m hm b.1 h b.2)
    · have : IsEmpty (W b) := ⟨fun w => h w.property.1⟩
      simp
  have hβ : Fintype.card β = 2^(2*n) := by
    unfold β
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, two_mul, pow_add]
  have hα : Nat.card α = 2^(m*n) := by
    unfold α
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_bool, ← pow_mul, mul_comm]
  have bad : 4 * Nat.card {xs : α // ¬good xs} ≤ Nat.card α := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(2*n) by positivity)
    rw [← mul_assoc, show (4:ℕ)=2^2 by decide, ← pow_add]
    apply (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective forget sur)).trans
    rw [Nat.card_sigma, mul_sum]
    exact (sum_le_sum (fun b _ => per b)).trans_eq (by rw [sum_const, card_univ, hβ, nsmul_eq_mul, Nat.cast_id])
  change 2*2^(m*n) ≤ 3*Nat.card {xs : α // good xs}
  have eq := split α good
  omega

end TableCount

theorem OMA.solution : OMA.R_g_learn_juntas_uniform_R1.H1 := by
  exact TableCount.coverage
