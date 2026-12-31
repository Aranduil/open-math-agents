import OMAStatements.S_e_pm_nc
import Mathlib

-- Reduction e-pm-nc.R1 of Is perfect matching in deterministic NC?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_e_pm_nc_R1

open OMA.S_e_pm_nc
open scoped Classical Polynomial
open Polynomial

/- We use the Tutte determinant in characteristic two and the isolation
   approach of Mulmuley, Vazirani and Vazirani. The primary weights only
   need to expose one cost level with a polynomial list of exchanges.
   The proof constructs the second weights and proves bitwise recovery. -/

-- Produce a list of weight tables from the order alone. In a nonempty
-- level S, any distinct p and q must allow a swap staying in S whose
-- changed rows are represented by a pair in D. The circuit never needs
-- S or D. For a small level take D equal to the square of S. Independent
-- swaps can also cover a level with exponentially many matchings.
def H1 : Prop :=
  ∃ (W : ∀ n, List (Fin n → Fin n → ℕ)) (d : ℕ) (M : Machine) (b : ℕ),
  (∀ n, (W n).length ≤ (n+2)^d ∧
    (∀ w ∈ W n, ∀ i j, w i j = w j i ∧ w i j ≤ (n+2)^d) ∧
    ∃ t, let a := run M (List.replicate n true) t;
         a.halted = some true ∧ a.visited.card ≤ (b+1)*(Nat.log2 (n+2)+1) ∧
         a.output = (W n).flatMap fun w => true :: (List.finRange n).flatMap fun i =>
           (List.finRange n).flatMap fun j => codeNat (w i j)) ∧
  ∀ n (G : SimpleGraph (Fin n)),
    (∃ p : Equiv.Perm (Fin n), p⁻¹ = p ∧ ∀ i, G.Adj i (p i)) →
    ∃ w ∈ W n, ∃ k : ℕ, ∃ S : Finset (Equiv.Perm (Fin n)),
      S.Nonempty ∧
      (∀ p, p ∈ S ↔ p⁻¹ = p ∧ (∀ i, G.Adj i (p i)) ∧ k = ∑ i, w (p i) i) ∧
      ∃ D : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)), D.card ≤ (n+2)^d ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        ∃ a b, (a,b) ∈ D ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
        ∃ p' ∈ S, ∃ q' ∈ S, ∀ i,
          (p i = p' i ∧ q i = q' i ∧ a i = b i) ∨
          (p i = a i ∧ q i = b i ∧ p' i = b i ∧ q' i = a i)

-- Compute a batch of polynomial determinant coefficients for arbitrary
-- uniform weight tables. Each block starts with a marker even at order
-- zero. The trial moduli, evaluation points and coefficient indices
-- run over polynomial ranges. No isolation promise is needed here.
def H2 : Prop :=
  ∀ (W : ∀ n, List (Fin n → Fin n → ℕ)) (d : ℕ) (M : Machine) (b : ℕ),
  (∀ n, (W n).length ≤ (n+2)^d ∧
    (∀ w ∈ W n, ∀ i j, w i j = w j i ∧ w i j ≤ (n+2)^d) ∧
    ∃ t, let a := run M (List.replicate n true) t;
         a.halted = some true ∧ a.visited.card ≤ (b+1)*(Nat.log2 (n+2)+1) ∧
         a.output = (W n).flatMap fun w => true :: (List.finRange n).flatMap fun i =>
           (List.finRange n).flatMap fun j => codeNat (w i j)) →
  ∃ (D : ℕ → Circuit) (N : Machine) (B e l : ℕ), (∀ n, ∃ t, let a := run N (List.replicate n true) t;
            a.halted = some true ∧ a.output = encodeCircuit (D n) ∧
            a.visited.card ≤ (B+1)*(Nat.log2 (n+2)+1) ∧
            (D n).Valid (n*n) ∧ (D n).gates.length ≤ (B+1)*(n+2)^e ∧
            circuitDepth (D n) ≤ (B+1)*(Nat.log2 (n+2)+1)^l ∧
            (D n).outs.length ≤ (B+1)*(n+2)^e) ∧
  ∀ n (G : SimpleGraph (Fin n)), let R := 2*(n+2)*((n+2)^d+1);
    evalCircuit (D n) (adjBits G) = (W n).flatMap fun w =>
      (List.range R).flatMap fun s => (List.range R).flatMap fun x =>
      (List.range (R^3)).flatMap fun k => true :: (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => decide (
        (Matrix.det (Matrix.of fun i j : Fin n =>
          @ite _ (G.Adj j i ∧ (j = u → i = v) ∧ (i = u → j = v))
            (Classical.propDecidable _) ((X : (ZMod 2)[X]) ^
              (R^2 * w i j + (i.val*x^j.val + j.val*x^i.val) % (s+1))) 0)).coeff k = 1)

-- For a circuit emitting a marked list of simple graphs, select a block
-- with exactly one set bit per row, reporting failure if none qualifies.
-- Whether a block has any relation to the input graph is irrelevant here.
def H3 : Prop :=
  ∀ (D : ℕ → Circuit) (N : Machine) (B e l : ℕ), (∀ n, ∃ t, let a := run N (List.replicate n true) t;
            a.halted = some true ∧ a.output = encodeCircuit (D n) ∧
            a.visited.card ≤ (B+1)*(Nat.log2 (n+2)+1) ∧
            (D n).Valid (n*n) ∧ (D n).gates.length ≤ (B+1)*(n+2)^e ∧
            circuitDepth (D n) ≤ (B+1)*(Nat.log2 (n+2)+1)^l ∧
            (D n).outs.length ≤ (B+1)*(n+2)^e) →
  ∃ (M : Machine) (b d k : ℕ), ∀ n, ∃ C t, let a := run M (List.replicate n true) t;
    a.halted = some true ∧ a.output = encodeCircuit C ∧
    a.visited.card ≤ (b+1)*(Nat.log2 (n+2)+1) ∧
    C.Valid (n*n) ∧ C.gates.length ≤ (b+1)*(n+2)^d ∧
    circuitDepth C ≤ (b+1)*(Nat.log2 (n+2)+1)^k ∧ C.outs.length = 1+n*n ∧
    ∀ (G : SimpleGraph (Fin n)) (L : List (SimpleGraph (Fin n))),
      evalCircuit (D n) (adjBits G) = (L.flatMap fun H => true :: adjBits H) →
      (∃ H ∈ L, (∀ i, ∃! j, H.Adj i j) ∧ evalCircuit C (adjBits G) = true :: adjBits H) ∨
      ((evalCircuit C (adjBits G)).head? = some false ∧
        ¬ ∃ H ∈ L, ∀ i, ∃! j, H.Adj i j)

-- Each pair of distinct inverse permutations contributes zero.
lemma inverse_parity {n : ℕ} (f : Equiv.Perm (Fin n) → ZMod 2)
    (hf : ∀ p, f (p⁻¹) = f p) :
    (∑ p, f p) = ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p⁻¹ = p), f p := by
  classical
  let P := fun p : Equiv.Perm (Fin n) => p⁻¹ = p
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P f]
  suffices (∑ p ∈ Finset.univ.filter (fun p => ¬ P p), f p) = 0 by
    rw [this, add_zero]
  refine Finset.sum_involution (fun p _ => p⁻¹) ?_ ?_ ?_ ?_
  · intro p _
    rw [hf, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, inv_inv] at hp ⊢
    exact Ne.symm hp
  · intro p _
    exact inv_inv p

lemma symm_weight {n : ℕ} (w : Fin n → Fin n → ℕ)
    (hw : ∀ i j, w i j = w j i) (p : Equiv.Perm (Fin n)) :
    (∑ i, w i (p⁻¹ i)) = ∑ i, w i (p i) := by
  rw [← Equiv.sum_comp p (fun i => w i (p⁻¹ i))]
  apply Finset.sum_congr rfl
  intro i _
  change w (p i) (p.symm (p i)) = _
  rw [p.symm_apply_apply, hw]

lemma perm_of_matching {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : IsPerfectMatching G H) :
    ∃ p : Equiv.Perm (Fin n), p⁻¹ = p ∧ ∀ i, G.Adj i (p i) := by
  choose f hf hu using h.2
  have hinv : Function.Involutive f := fun i =>
    (hu (f i) i (hf i).symm).symm
  exact ⟨⟨f, f, hinv, hinv⟩, rfl, fun i => h.1 _ _ (hf i)⟩

-- A surviving permutation contributes one monomial of its total weight.
lemma det_entry_coeff {n : ℕ} (R : Fin n → Fin n → Prop)
    (w : Fin n → Fin n → ℕ) (k : ℕ) :
    (Matrix.det (Matrix.of fun i j : Fin n =>
      if R i j then (X : (ZMod 2)[X]) ^ w i j else 0)).coeff k =
    ∑ p : Equiv.Perm (Fin n),
      if (∀ i, R (p i) i) ∧ k = ∑ i, w (p i) i then (1 : ZMod 2) else 0 := by
  classical
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro p _
  have hs : (((Equiv.Perm.sign p : ℤˣ) : ℤ) : (ZMod 2)[X]) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simp [h]
    · have hneg := congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (ZMod.neg_eq_self_mod_two 1)
      rw [map_neg, map_one] at hneg
      simpa [h] using hneg
  simp only [hs, one_mul, Matrix.of_apply, Finset.prod_ite_zero, Finset.mem_univ, true_implies]
  by_cases h : ∀ i, R (p i) i
  · rw [if_pos h, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow]
    simp [h]
  · simp [h]

lemma symm_det_coeff {n : ℕ} (R : Fin n → Fin n → Prop)
    (hr : ∀ i j, R i j → R j i) (w : Fin n → Fin n → ℕ)
    (hw : ∀ i j, w i j = w j i) (k : ℕ) :
    (Matrix.det (Matrix.of fun i j : Fin n =>
      if R i j then (X : (ZMod 2)[X]) ^ w i j else 0)).coeff k =
    ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p⁻¹ = p),
      if (∀ i, R (p i) i) ∧ k = ∑ i, w (p i) i then (1 : ZMod 2) else 0 := by
  classical
  rw [det_entry_coeff]
  apply inverse_parity
  intro p
  have hi (q : Equiv.Perm (Fin n)) (h : ∀ i, R (q i) i) : ∀ i, R (q⁻¹ i) i := by
    intro i
    have t := h (q.symm i)
    rw [q.apply_symm_apply] at t
    exact hr _ _ t
  have he : (∀ i, R (p⁻¹ i) i) ↔ ∀ i, R (p i) i :=
    ⟨fun h => by simpa only [inv_inv] using hi p⁻¹ h, hi p⟩
  have hs := symm_weight (fun i j => w j i) (fun i j => hw j i) p
  simp only [he, hs]

-- Encode the image of each index as a coefficient. Every listed pair
-- of distinct permutations rules out at most n evaluation points.
lemma perm_poly_sep {n r : ℕ} [Fact r.Prime] (hn : n < r)
    (S : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) (hs : S.card * n < r) :
    ∃ x : ZMod r, ∀ q p, (q,p) ∈ S →
      (∑ i : Fin n, ((q i).val : ZMod r) * x ^ i.val) =
      (∑ i : Fin n, ((p i).val : ZMod r) * x ^ i.val) → q = p := by
  classical
  let F := fun q : Equiv.Perm (Fin n) =>
    ∑ i : Fin n, Polynomial.monomial i.val ((q i).val : ZMod r)
  have cf (q : Equiv.Perm (Fin n)) (i : Fin n) :
      (F q).coeff i.val = ((q i).val : ZMod r) := by
    simp [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj]
  have inj (q p : Equiv.Perm (Fin n)) (h : F q - F p = 0) : q = p := by
    apply Equiv.Perm.ext
    intro i
    have e := congrArg (fun t : (ZMod r)[X] => t.coeff i.val) (sub_eq_zero.mp h)
    change (F q).coeff _ = (F p).coeff _ at e
    rw [cf, cf] at e
    apply Fin.ext
    have hq := (q i).isLt.trans hn
    have hp := (p i).isLt.trans hn
    simpa only [ZMod.val_natCast_of_lt hq, ZMod.val_natCast_of_lt hp] using congrArg ZMod.val e
  have deg (q : Equiv.Perm (Fin n)) : (F q).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_monomial_le _).trans i.isLt.le
  let bad := fun a : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => (F a.1 - F a.2).roots.toFinset
  have bd : (S.biUnion bad).card < (Finset.univ : Finset (ZMod r)).card := by
    rw [Finset.card_univ, ZMod.card]
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans ?_) hs
    calc
      _ ≤ ∑ _q ∈ S, n := by
        refine Finset.sum_le_sum fun q _ => ?_
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (deg q.1) (deg q.2))))
      _ = _ := by simp
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card bd
  refine ⟨x, fun q p hq he => ?_⟩
  by_contra hne
  apply hx
  refine Finset.mem_biUnion.mpr ⟨(q,p), hq, Multiset.mem_toFinset.mpr ?_⟩
  rw [Polynomial.mem_roots (fun h => hne (inj q p h)), Polynomial.IsRoot, Polynomial.eval_sub]
  simpa [F, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using sub_eq_zero.mpr he

-- Symmetrizing the edge weights doubles the evaluation for an involution.
lemma hash_eval {n r : ℕ} [Fact r.Prime] (x : ZMod r) (q : Equiv.Perm (Fin n))
    (hq : q⁻¹ = q) :
    ((∑ i : Fin n, (((q i).val*x.val^i.val + i.val*x.val^(q i).val) % r) : ℕ) : ZMod r) =
    2 * ∑ i : Fin n, ((q i).val : ZMod r) * x ^ i.val := by
  rw [Nat.cast_sum]
  have h (i : Fin n) :
      ((((q i).val*x.val^i.val + i.val*x.val^(q i).val) % r : ℕ) : ZMod r) =
      (q i).val * x^i.val + i.val * x^(q i).val := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  simp_rw [h]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  rw [← Equiv.sum_comp q (fun i => (i.val : ZMod r) * x^(q i).val)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : q (q i) = i := by
    calc
      _ = q⁻¹ (q i) := by rw [hq]
      _ = i := q.symm_apply_apply i
  rw [hi]

-- The low part of a total weight cannot carry into the primary cost.
lemma packed_cost {n A R : ℕ} (hR : R = 2*(n+2)*(A+1))
    (w u : Fin n → Fin n → ℕ) (hw : ∀ i j, w i j ≤ A) (hu : ∀ i j, u i j ≤ R)
    (p : Equiv.Perm (Fin n)) :
    let t := ∑ i, (R^2 * w (p i) i + u (p i) i)
    t < R^3 ∧ t / R^2 = ∑ i, w (p i) i ∧ t % R^2 = ∑ i, u (p i) i := by
  have hn : n < R := by rw [hR]; nlinarith
  have hr : 0 < R := by omega
  have hsmall : (∑ i, u (p i) i) < R^2 := by
    calc
      _ ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ => hu (p i) i
      _ = n*R := by simp
      _ < R^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hn hr
  have hbig : (∑ i, w (p i) i) < R := by
    calc
      _ ≤ ∑ _i : Fin n, A := Finset.sum_le_sum fun i _ => hw (p i) i
      _ = n*A := by simp
      _ < R := by rw [hR]; nlinarith
  dsimp only
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ < R^2 * ((∑ i, w (p i) i) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_left hsmall _
      _ ≤ R^2*R := Nat.mul_le_mul_left _ hbig
      _ = R^3 := (pow_succ R 2).symm
  · rw [Nat.mul_add_div (by positivity : 0 < R^2), Nat.div_eq_of_lt hsmall, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsmall]

-- Two minima would swap into two more minima by conservation of cost.
-- The representative pair would then have equal secondary costs.
lemma separated_min {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) (hs : S.Nonempty)
    (D : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)))
    (ex : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        ∃ a b, (a,b) ∈ D ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
        ∃ p' ∈ S, ∃ q' ∈ S, ∀ i,
          (p i = p' i ∧ q i = q' i ∧ a i = b i) ∨
          (p i = a i ∧ q i = b i ∧ p' i = b i ∧ q' i = a i))
    (u : Fin n → Fin n → ℕ)
    (sep : ∀ a b, (a,b) ∈ D → a ∈ S → b ∈ S →
      (∑ i, u (a i) i) = ∑ i, u (b i) i → a = b) :
    ∃ p ∈ S, ∀ q ∈ S, (∑ i, u (q i) i) = ∑ i, u (p i) i → q = p := by
  classical
  let c := fun p : Equiv.Perm (Fin n) => ∑ i, u (p i) i
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S c hs
  refine ⟨p, hp, fun q hq he => ?_⟩
  by_contra hne
  obtain ⟨a, b, hd, ha, hb, hab, p', hp', q', hq', h⟩ := ex p hp q hq (Ne.symm hne)
  have h₁ : c p + c q = c p' + c q' := by
    unfold c
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,h₃,h₄⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, h₃, h₄, add_comm]
  have h₂ : c p + c b = c p' + c a := by
    unfold c
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with ⟨h₁,_,h₃⟩ | ⟨h₁,_,h₃,_⟩
    · rw [h₁, h₃]
    · rw [h₁, h₃, add_comm]
  have h₃ := hmin p' hp'
  have h₄ := hmin q' hq'
  change c q = c p at he
  apply hab
  apply sep a b hd ha hb
  change c a = c b
  omega

-- A prime in the upper half of the trial range suffices. The uniqueness
-- is global at the packed cost because division recovers the old level.
lemma refine_bucket {n A R : ℕ} (G : SimpleGraph (Fin n))
    (hR : R = 2*(n+2)*(A+1)) (hA : 0 < A) (w : Fin n → Fin n → ℕ)
    (hw : ∀ i j, w i j ≤ A) (k : ℕ) (S : Finset (Equiv.Perm (Fin n)))
    (hs : S.Nonempty)
    (D : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) (hb : D.card ≤ A)
    (ex : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        ∃ a b, (a,b) ∈ D ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
        ∃ p' ∈ S, ∃ q' ∈ S, ∀ i,
          (p i = p' i ∧ q i = q' i ∧ a i = b i) ∨
          (p i = a i ∧ q i = b i ∧ p' i = b i ∧ q' i = a i))
    (hm : ∀ p, p ∈ S ↔ p⁻¹ = p ∧ (∀ i, G.Adj i (p i)) ∧ k = ∑ i, w (p i) i) :
    ∃ s < R, ∃ x < R, ∃ t < R^3, ∃! p : Equiv.Perm (Fin n),
      p⁻¹ = p ∧ (∀ i, G.Adj i (p i)) ∧
      t = ∑ i, (R^2 * w (p i) i + ((p i).val*x^i.val + i.val*x^(p i).val) % (s+1)) := by
  classical
  obtain ⟨r, pr, hr, hr'⟩ := Nat.exists_prime_lt_and_le_two_mul ((n+2)*(A+1)) (by positivity)
  have : Fact r.Prime := ⟨pr⟩
  have hmax : r ≤ R := by rw [hR, mul_assoc]; exact hr'
  have hr2 : 2 < r := by nlinarith
  obtain ⟨x, hx⟩ := perm_poly_sep (by nlinarith : n < r) D (by nlinarith)
  let u := fun i j : Fin n => (i.val*x.val^j.val + j.val*x.val^i.val) % r
  have hu (i j) : u i j ≤ R := (Nat.mod_lt _ pr.pos).le.trans hmax
  have htwo : (2 : ZMod r) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hr2
    norm_num at h
    intro h0
    simp [h0] at h
  have sep (a b) (hd : (a,b) ∈ D) (ha : a ∈ S) (hb : b ∈ S)
      (h : (∑ i, u (a i) i) = ∑ i, u (b i) i) : a = b := by
    apply hx a b hd
    apply mul_left_cancel₀ htwo
    rw [← hash_eval x a ((hm a).mp ha).1, ← hash_eval x b ((hm b).mp hb).1]
    exact congrArg (Nat.cast : ℕ → ZMod r) h
  obtain ⟨p, hp, hpuniq⟩ := separated_min S hs D ex u sep
  obtain ⟨hi, ha, he⟩ := (hm p).mp hp
  let T := fun q : Equiv.Perm (Fin n) => ∑ i, (R^2 * w (q i) i + u (q i) i)
  have ht (q) : T q < R^3 ∧ T q / R^2 = ∑ i, w (q i) i ∧ T q % R^2 = ∑ i, u (q i) i :=
    packed_cost hR w u hw hu q
  refine ⟨r-1, by omega, x.val, (ZMod.val_lt _).trans_le hmax, T p, (ht p).1, ?_⟩
  rw [Nat.sub_add_cancel pr.pos]
  refine ⟨p, ⟨hi, ha, rfl⟩, ?_⟩
  rintro q ⟨hqi, hqa, heq⟩
  change T p = T q at heq
  have hmem : q ∈ S := by
    apply (hm q).mpr
    refine ⟨hqi, hqa, ?_⟩
    rw [he, ← (ht p).2.1, heq, (ht q).2.1]
  have eq : (∑ i, u (q i) i) = ∑ i, u (p i) i := by
    rw [← (ht q).2.2, ← (ht p).2.2, heq]
  exact hpuniq q hmem eq

-- Restrict all edges incident to u to the edge uv. The determinant
-- coefficient now gives the parity of matchings containing that edge.
lemma forced_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℕ) (hw : ∀ i j, w i j = w j i) (k : ℕ) (u v : Fin n) :
    (Matrix.det (Matrix.of fun i j : Fin n =>
      @ite _ (G.Adj j i ∧ (j = u → i = v) ∧ (i = u → j = v))
        (Classical.propDecidable _) ((X : (ZMod 2)[X]) ^ w i j) 0)).coeff k =
    ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      p⁻¹ = p ∧ (∀ i, G.Adj i (p i)) ∧ k = ∑ i, w (p i) i),
      if p u = v then (1 : ZMod 2) else 0 := by
  let R := fun i j => G.Adj j i ∧ (j = u → i = v) ∧ (i = u → j = v)
  have hr : ∀ i j, R i j → R j i := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  rw [symm_det_coeff R hr w hw k, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p⁻¹ = p
  · have he : (∀ i, R (p i) i) ↔ (∀ i, G.Adj i (p i)) ∧ p u = v := by
      refine ⟨fun h => ⟨fun i => (h i).1, (h u).2.1 rfl⟩, ?_⟩
      rintro ⟨ha, e⟩ i
      refine ⟨ha i, fun h => h.symm ▸ e, ?_⟩
      intro h
      calc
        i = p⁻¹ (p i) := (p.symm_apply_apply i).symm
        _ = v := by rw [hp, h, e]
    simp only [hp, if_true, true_and, he]
    split_ifs <;> tauto
  · simp [hp]

-- Ties can produce extra candidates, but all are simple subgraphs.
lemma parity_graph {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℕ) (hw : ∀ i j, w i j = w j i) (k : ℕ) :
    ∃ H : SimpleGraph (Fin n), (∀ u v, H.Adj u v → G.Adj u v) ∧ ∀ u v,
      H.Adj u v ↔ (Matrix.det (Matrix.of fun i j : Fin n =>
        @ite _ (G.Adj j i ∧ (j = u → i = v) ∧ (i = u → j = v))
          (Classical.propDecidable _) ((X : (ZMod 2)[X]) ^ w i j) 0)).coeff k = 1 := by
  classical
  let T := Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
    p⁻¹ = p ∧ (∀ i, G.Adj i (p i)) ∧ k = ∑ i, w (p i) i)
  let F := fun u v => ∑ p ∈ T, if p u = v then (1 : ZMod 2) else 0
  have sub (u v) (h : F u v = 1) : G.Adj u v := by
    by_contra hn
    have hz : F u v = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      apply if_neg
      intro he
      apply hn
      rw [← he]
      exact (Finset.mem_filter.mp hp).2.2.1 u
    exact zero_ne_one (hz.symm.trans h)
  have sym (u v) : F u v = F v u := by
    apply Finset.sum_congr rfl
    intro p hp
    have hi : p⁻¹ = p := (Finset.mem_filter.mp hp).2.1
    have swap (a b) (h : p a = b) : p b = a := by
      rw [← h]
      calc
        _ = p⁻¹ (p a) := by rw [hi]
        _ = a := p.symm_apply_apply a
    simp only [show p u = v ↔ p v = u from ⟨swap u v, swap v u⟩]
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => F u v = 1
      symm := ⟨fun u v h => (sym u v).symm.trans h⟩
      loopless := ⟨fun u h => (sub u u h).ne rfl⟩ }
  refine ⟨H, sub, fun u v => ?_⟩
  rw [forced_sum G w hw k u v]

lemma isolated_det {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℕ) (hw : ∀ i j, w i j = w j i) (k : ℕ)
    (p : Equiv.Perm (Fin n)) (hp : p⁻¹ = p) (ha : ∀ i, G.Adj i (p i))
    (hk : k = ∑ i, w (p i) i)
    (hu : ∀ q : Equiv.Perm (Fin n), q⁻¹ = q ∧ (∀ i, G.Adj i (q i)) ∧
      k = ∑ i, w (q i) i → q = p) (u v : Fin n) :
    (Matrix.det (Matrix.of fun i j : Fin n =>
      @ite _ (G.Adj j i ∧ (j = u → i = v) ∧ (i = u → j = v))
        (Classical.propDecidable _) ((X : (ZMod 2)[X]) ^ w i j) 0)).coeff k = 1 ↔ p u = v := by
  classical
  rw [forced_sum G w hw k u v, Finset.sum_eq_single p]
  · by_cases h : p u = v <;> simp [h]
  · intro q hq hne
    exact False.elim (hne (hu q (Finset.mem_filter.mp hq).2))
  · exact fun h => False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ha, hk⟩))

-- Match the order of the determinant blocks with a list of graphs.
-- At least one block passes the row test whenever a matching exists.
lemma candidates {n d : ℕ} (G : SimpleGraph (Fin n))
    (W : List (Fin n → Fin n → ℕ))
    (hw : ∀ w ∈ W, ∀ i j, w i j = w j i ∧ w i j ≤ (n+2)^d)
    (hits : (∃ p : Equiv.Perm (Fin n), p⁻¹ = p ∧ ∀ i, G.Adj i (p i)) →
      ∃ w ∈ W, ∃ k : ℕ, ∃ S : Finset (Equiv.Perm (Fin n)),
        S.Nonempty ∧
        (∀ p, p ∈ S ↔ p⁻¹ = p ∧ (∀ i, G.Adj i (p i)) ∧ k = ∑ i, w (p i) i) ∧
        ∃ D : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)), D.card ≤ (n+2)^d ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          ∃ a b, (a,b) ∈ D ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
          ∃ p' ∈ S, ∃ q' ∈ S, ∀ i,
            (p i = p' i ∧ q i = q' i ∧ a i = b i) ∨
            (p i = a i ∧ q i = b i ∧ p' i = b i ∧ q' i = a i)) :
    let R := 2*(n+2)*((n+2)^d+1)
    ∃ L : List (SimpleGraph (Fin n)),
      (W.flatMap fun w =>
      (List.range R).flatMap fun s => (List.range R).flatMap fun x =>
      (List.range (R^3)).flatMap fun k => true :: (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => decide (
        (Matrix.det (Matrix.of fun i j : Fin n =>
          @ite _ (G.Adj j i ∧ (j = u → i = v) ∧ (i = u → j = v))
            (Classical.propDecidable _) ((X : (ZMod 2)[X]) ^
              (R^2 * w i j + (i.val*x^j.val + j.val*x^i.val) % (s+1))) 0)).coeff k = 1)) =
      (L.flatMap fun H => true :: adjBits H) ∧
      (∀ H ∈ L, ∀ u v, H.Adj u v → G.Adj u v) ∧
      ((∃ H, IsPerfectMatching G H) → ∃ H ∈ L, ∀ i, ∃! j, H.Adj i j) := by
  classical
  intro R
  let U := fun (w : Fin n → Fin n → ℕ) (s x : ℕ) (i j : Fin n) =>
    R^2 * w i j + (i.val*x^j.val + j.val*x^i.val) % (s+1)
  have us (w) (h : w ∈ W) (s x i j) : U w s x i j = U w s x j i := by
    unfold U
    rw [(hw w h i j).1, Nat.add_comm (i.val*x^j.val)]
  have existsH (w : Fin n → Fin n → ℕ) (s x k : ℕ) :
      ∃ H : SimpleGraph (Fin n), w ∈ W →
        (∀ u v, H.Adj u v → G.Adj u v) ∧ ∀ u v,
          H.Adj u v ↔ (Matrix.det (Matrix.of fun i j : Fin n =>
            @ite _ (G.Adj j i ∧ (j = u → i = v) ∧ (i = u → j = v))
              (Classical.propDecidable _) ((X : (ZMod 2)[X]) ^ U w s x i j) 0)).coeff k = 1 := by
    by_cases h : w ∈ W
    · obtain ⟨H, hH⟩ := parity_graph G (U w s x) (us w h s x) k
      exact ⟨H, fun _ => hH⟩
    · exact ⟨⊥, fun h' => False.elim (h h')⟩
  choose F hF using existsH
  let L := W.flatMap fun w => (List.range R).flatMap fun s =>
    (List.range R).flatMap fun x => (List.range (R^3)).map (F w s x)
  refine ⟨L, ?_, ?_, ?_⟩
  · simp only [L, List.flatMap_assoc, List.flatMap_map]
    apply List.flatMap_congr
    intro w h
    apply List.flatMap_congr
    intro s _
    apply List.flatMap_congr
    intro x _
    apply List.flatMap_congr
    intro k _
    rw [adjBits]
    congr 1
    apply List.flatMap_congr
    intro u _
    apply List.map_congr_left
    intro v _
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
      ((hF w s x k h).2 u v).symm)
  · intro H h
    simp only [L, List.mem_flatMap, List.mem_map] at h
    obtain ⟨w, h, s, _, x, _, k, _, rfl⟩ := h
    exact (hF w s x k h).1
  · rintro ⟨H, h⟩
    obtain ⟨w, h, k, S, hs, hm, D, hb, ex⟩ := hits (perm_of_matching h)
    obtain ⟨s, hsr, x, hxr, t, htr, p, ⟨hi, ha, he⟩, hu⟩ :=
      refine_bucket G (R := R) rfl (by positivity : 0 < (n+2)^d)
        w (fun i j => (hw w h i j).2) k S hs D hb ex hm
    refine ⟨F w s x t, ?_, ?_⟩
    · simp only [L, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨w, h, s, hsr, x, hxr, t, htr, rfl⟩
    · intro i
      have iffP (j) : (F w s x t).Adj i j ↔ p i = j :=
        ((hF w s x t h).2 i j).trans
          (isolated_det G (U w s x) (us w h s x) t p hi ha he hu i j)
      exact ⟨p i, (iffP _).mpr rfl, fun j hj => ((iffP j).mp hj).symm⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_pm_nc.main := by
  rintro ⟨W, d, M, b, hw, hh⟩ h2 h3
  obtain ⟨D, N, B, e, l, hd, he⟩ := h2 W d M b hw
  obtain ⟨P, c, f, k, hp⟩ := h3 D N B e l hd
  refine ⟨P, c, f, k, fun n => ?_⟩
  obtain ⟨C, t, halt, out, space, valid, size, depth, count, correct⟩ := hp n
  refine ⟨C, t, halt, out, space, valid, size, depth, count, fun G => ?_⟩
  obtain ⟨L, enc, sub, hit⟩ := candidates G (W n) (hw n).2.1 (hh n G)
  rcases correct G L ((he n G).trans enc) with ⟨H, hL, hdeg, eval⟩ | ⟨reject, miss⟩
  · exact Or.inl ⟨H, ⟨sub H hL, hdeg⟩, eval⟩
  · exact Or.inr ⟨reject, fun h => miss (hit h)⟩

end OMA.R_e_pm_nc_R1
