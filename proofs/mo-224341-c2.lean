import OMAStatements.S_mo_224341_c2

/-!
Proof for `mo-224341-c2`.
1. Since `sign (x i) ^ 2 = 1` and `G.trace = 0`, `quadForm G x = ∑_{i ≠ j} A i j * sign (x i) * sign (x j)`
   where `A` is the hollow symmetric matrix with zero diagonal.
2. Exact expectation of a product of `2m` Rademacher signs is `1` if every index appears an even
   number of times and `0` otherwise (bit-flip involution at any odd-multiplicity index).
3. `𝔼[Q] = 0`, `𝔼[Q^2] = 2 * ∑ A_{ij}^2 = 2 S`.
4. For `𝔼[Q^4]`: partition even 4-tuples of off-diagonal ordered pairs `(p₁, p₂, p₃, p₄)` into
   those with `same p₁ p₂ ∨ same p₁ p₃ ∨ same p₁ p₄` (union bound `3 * 4 S^2 = 12 S^2`) and
   the three pairwise-disjoint 4-cycle cases (each `16 * ∑_{distinct} A_{ab} A_{bc} A_{cd} A_{da}`,
   total `48 * ∑_{distinct} ≤ 48 * tr(A^4) ≤ 48 * (tr(A^2))^2 = 48 S^2` by Cauchy-Schwarz).
   Thus `𝔼[Q^4] ≤ 60 S^2 = 15 (𝔼[Q^2])^2`.
5. Two applications of Cauchy-Schwarz give `𝔼[Q^2]^3 ≤ 𝔼[|Q|]^2 * 𝔼[Q^4]`, so `𝔼[Q^2] ≤ 15 * 𝔼[|Q|]^2`.
   With `𝔼[Q] = 0`, `𝔼[max Q 0] = 𝔼[max (-Q) 0] = 𝔼[|Q|] / 2`, and one more Cauchy-Schwarz gives
   `1 / 60 ≤ ℙ[0 < Q]` and `1 / 60 ≤ ℙ[Q < 0]` whenever `𝔼[Q^2] > 0`.
6. The `n = 2` parent statement follows directly by checking the four Boolean pairs.
-/

namespace MO224341C2

open OMA.S_mo_224341_c2

private lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
private lemma sign_mul_self (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
private lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
private lemma sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

private lemma card_rad (n : ℕ) : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
  simp

private lemma radExp_const {n : ℕ} (c : ℝ) : radExp (n := n) (fun _ => c) = c := by
  unfold radExp
  rw [Finset.sum_const, card_rad, nsmul_eq_mul]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast; field_simp [hpos]

private lemma radExp_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    radExp (fun x => f x + g x) = radExp f + radExp g := by
  unfold radExp; rw [Finset.sum_add_distrib, add_div]

private lemma radExp_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    radExp (fun x => f x - g x) = radExp f - radExp g := by
  unfold radExp; rw [Finset.sum_sub_distrib, sub_div]

private lemma radExp_mul_const {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    radExp (fun x => c * f x) = c * radExp f := by
  unfold radExp; rw [← Finset.mul_sum, mul_div_assoc]

private lemma radExp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℝ) :
    radExp (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, radExp (f i) := by
  unfold radExp; rw [Finset.sum_comm, Finset.sum_div]

private lemma radExp_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ radExp f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)

private lemma radExp_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    radExp f ≤ radExp g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma radExp_cauchy_schwarz {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    (radExp (fun x => f x * g x)) ^ 2 ≤ radExp (fun x => (f x) ^ 2) * radExp (fun x => (g x) ^ 2) := by
  unfold radExp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (by positivity)

private lemma radExp_prod_pow {n : ℕ} (d : Fin n → ℕ) :
    radExp (fun x => ∏ k : Fin n, (sign (x k)) ^ (d k)) =
      if ∀ k : Fin n, Even (d k) then 1 else 0 := by
  by_cases he : ∀ k : Fin n, Even (d k)
  · rw [if_pos he]
    have h1 : ∀ x : Fin n → Bool, ∏ k : Fin n, (sign (x k)) ^ (d k) = 1 := fun x =>
      Finset.prod_eq_one fun k _ => by
        rcases he k with ⟨m, hm⟩
        rw [hm, ← two_mul, pow_mul, sign_sq, one_pow]
    simp_rw [h1]; exact radExp_const 1
  · rw [if_neg he]
    push Not at he
    rcases he with ⟨k0, hk0⟩
    have hodd : Odd (d k0) := Nat.not_even_iff_odd.mp hk0
    unfold radExp
    have hzero : ∑ x : Fin n → Bool, ∏ k : Fin n, (sign (x k)) ^ (d k) = 0 := by
      let flip (x : Fin n → Bool) : Fin n → Bool := Function.update x k0 (!x k0)
      have hinv : ∀ x, flip (flip x) = x := fun x => by
        funext k; by_cases h : k = k0
        · subst h; simp [flip]
        · simp [flip, h]
      have hneg : ∀ x, (∏ k : Fin n, (sign (flip x k)) ^ (d k)) =
          -(∏ k : Fin n, (sign (x k)) ^ (d k)) := fun x => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
        have hrest : ∏ k ∈ Finset.univ.erase k0, (sign (flip x k)) ^ (d k) =
            ∏ k ∈ Finset.univ.erase k0, (sign (x k)) ^ (d k) :=
          Finset.prod_congr rfl fun k hk => by simp [flip, Finset.ne_of_mem_erase hk]
        have hf0 : (sign (flip x k0)) ^ (d k0) = -((sign (x k0)) ^ (d k0)) := by
          simp only [flip, Function.update_self, sign_not]
          exact hodd.neg_pow _
        rw [hf0, hrest, neg_mul]
      have hsum_eq : ∑ x : Fin n → Bool, ∏ k : Fin n, (sign (x k)) ^ (d k) =
          ∑ x : Fin n → Bool, ∏ k : Fin n, (sign (flip x k)) ^ (d k) :=
        Finset.sum_bij (fun x _ => flip x) (fun _ _ => Finset.mem_univ _)
          (fun x1 _ x2 _ h => by have := congrArg flip h; rwa [hinv, hinv] at this)
          (fun y _ => ⟨flip y, Finset.mem_univ _, hinv y⟩) (fun x _ => by rw [hinv])
      simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
      linarith
    rw [hzero, zero_div]

private def cntList {n : ℕ} (l : List (Fin n)) (k : Fin n) : ℕ := l.count k

private lemma prod_list_eq_prod_pow {n : ℕ} (l : List (Fin n)) (x : Fin n → Bool) :
    (l.map fun i => sign (x i)).prod = ∏ k : Fin n, (sign (x k)) ^ (l.count k) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun k => (sign (x k)) ^ ((a :: t).count k)) (Finset.mem_univ a)]
    have hrest : ∏ k ∈ Finset.univ.erase a, (sign (x k)) ^ ((a :: t).count k) =
        ∏ k ∈ Finset.univ.erase a, (sign (x k)) ^ (t.count k) :=
      Finset.prod_congr rfl fun k hk => by rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hk).symm]
    rw [List.count_cons_self, pow_succ', hrest, mul_assoc]

private lemma radExp_list {n : ℕ} (l : List (Fin n)) :
    radExp (fun x => (l.map fun i => sign (x i)).prod) =
      if ∀ k : Fin n, Even (l.count k) then 1 else 0 := by
  simp_rw [prod_list_eq_prod_pow]
  exact radExp_prod_pow (fun k => l.count k)

private def hollow {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else G i j

private lemma hollow_symm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hs : G.IsSymm) (i j : Fin n) :
    hollow G j i = hollow G i j := by
  unfold hollow
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte]
    exact congrFun (congrFun hs i) j

private lemma hollow_diag {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    hollow G i i = 0 := by simp [hollow]

private lemma quadForm_eq_hollow {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (htr : G.trace = 0) (x : Fin n → Bool) :
    quadForm G x = ∑ p : Fin n × Fin n, hollow G p.1 p.2 * (sign (x p.1) * sign (x p.2)) := by
  unfold quadForm
  rw [Fintype.sum_prod_type]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, G i j * sign (x i) * sign (x j) =
      (∑ i : Fin n, G i i) + ∑ i : Fin n, ∑ j : Fin n, hollow G i j * (sign (x i) * sign (x j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j => G i j * sign (x i) * sign (x j)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => hollow G i j * (sign (x i) * sign (x j))) (Finset.mem_univ i)]
    simp only [hollow_diag, zero_mul, zero_add]
    have hd : G i i * sign (x i) * sign (x i) = G i i := by
      rw [mul_assoc, sign_mul_self, mul_one]
    rw [hd]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hollow, hij, ↓reduceIte]; ring
  rw [hsplit]
  have htr' : ∑ i : Fin n, G i i = 0 := htr
  rw [htr', zero_add]

private lemma radExp_quadForm_eq_zero {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (htr : G.trace = 0) :
    radExp (quadForm G) = 0 := by
  rw [show radExp (quadForm G) = radExp (fun x => ∑ p : Fin n × Fin n, hollow G p.1 p.2 * (sign (x p.1) * sign (x p.2))) from
    congrArg radExp (funext (quadForm_eq_hollow G htr))]
  rw [radExp_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [radExp_mul_const]
  by_cases h : p.1 = p.2
  · simp [hollow, h]
  · have he : radExp (fun x => sign (x p.1) * sign (x p.2)) = 0 := by
      have := radExp_list [p.1, p.2]
      have hne : ¬ ∀ k : Fin n, Even ([p.1, p.2].count k) := fun hall => by
        have := hall p.1
        rw [List.count_cons_self, List.count_cons_of_ne (Ne.symm h), List.count_nil, Nat.even_iff] at this
        omega
      simpa [hne] using this
    rw [he, mul_zero]

private def sameEdge {n : ℕ} (p q : Fin n × Fin n) : Prop := p = q ∨ p = q.swap

private instance {n : ℕ} (p q : Fin n × Fin n) : Decidable (sameEdge p q) := by
  unfold sameEdge; infer_instance

private lemma pair_even_iff {n : ℕ} (p q : Fin n × Fin n) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (∀ k : Fin n, Even ([p.1, p.2, q.1, q.2].count k)) ↔ sameEdge p q := by
  constructor
  · intro hall
    have h1 := hall p.1
    have h2 := hall p.2
    simp only [List.count_cons, List.count_nil] at h1 h2
    have hp1 : (p.1 == p.1) = true := by simp
    have hp2 : (p.2 == p.1) = false := by simp [Ne.symm hp]
    have hp3 : (p.1 == p.2) = false := by simp [hp]
    have hp4 : (p.2 == p.2) = true := by simp
    by_cases a1 : q.1 = p.1
    · by_cases b1 : q.2 = p.2
      · left; exact Prod.ext a1.symm b1.symm
      · simp [a1, b1, hp] at h2
    · by_cases a2 : q.2 = p.1
      · by_cases b1 : q.1 = p.2
        · right; exact Prod.ext a2.symm b1.symm
        · simp [a2, b1, hp] at h2
      · simp [a1, a2, Ne.symm hp] at h1
  · rintro (rfl | hsw) k
    · by_cases h1 : k = p.1
      · subst h1; simp [Ne.symm hp]
      · by_cases h2 : k = p.2
        · subst h2; simp [hp]
        · simp [Ne.symm h1, Ne.symm h2]
    · subst hsw
      by_cases h1 : k = q.2
      · subst h1; simp [hq]
      · by_cases h2 : k = q.1
        · subst h2; simp [Ne.symm hq]
        · simp [Ne.symm h1, Ne.symm h2]

private lemma radExp_sq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hs : G.IsSymm) (htr : G.trace = 0) :
    radExp (fun x => (quadForm G x) ^ 2) =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0 := by
  let A := hollow G
  have hS_eq : ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [A, hollow, h]
  rw [← hS_eq]
  have hq : ∀ x, (quadForm G x) ^ 2 =
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        (A p.1 p.2 * A q.1 q.2) * (sign (x p.1) * sign (x p.2) * sign (x q.1) * sign (x q.2)) := fun x => by
    rw [quadForm_eq_hollow G htr x, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hq, radExp_sum, radExp_mul_const]
  calc ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          A p.1 p.2 * A q.1 q.2 * radExp (fun x => sign (x p.1) * sign (x p.2) * sign (x q.1) * sign (x q.2))
      = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          if p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ sameEdge p q then A p.1 p.2 * A q.1 q.2 else 0 := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases hp : p.1 = p.2
        · simp [A, hollow, hp]
        · by_cases hq' : q.1 = q.2
          · simp [A, hollow, hq']
          · have h4 : radExp (fun x => sign (x p.1) * sign (x p.2) * sign (x q.1) * sign (x q.2)) =
                if sameEdge p q then 1 else 0 := by
              have hl := radExp_list [p.1, p.2, q.1, q.2]
              have hl' : (fun x : Fin n → Bool => ([p.1, p.2, q.1, q.2].map fun i => sign (x i)).prod) =
                  fun x => sign (x p.1) * sign (x p.2) * sign (x q.1) * sign (x q.2) := by
                funext x; simp [mul_assoc]
              rw [hl'] at hl
              by_cases hse : sameEdge p q
              · rw [if_pos hse, ← (if_pos ((pair_even_iff p q hp hq').mpr hse) : (if ∀ k : Fin n, Even ([p.1, p.2, q.1, q.2].count k) then (1 : ℝ) else 0) = 1)]; exact hl
              · rw [if_neg hse, ← (if_neg (mt (pair_even_iff p q hp hq').mp hse) : (if ∀ k : Fin n, Even ([p.1, p.2, q.1, q.2].count k) then (1 : ℝ) else 0) = 0)]; exact hl
            rw [h4]; by_cases hse : sameEdge p q <;> simp [hp, hq', hse]
    _ = ∑ p : Fin n × Fin n, 2 * (A p.1 p.2) ^ 2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = p.2
        · simp [A, hollow, hp]
        · have hne : p ≠ p.swap := fun h => hp (congrArg Prod.fst h)
          have hfilt : (Finset.univ.filter fun q : Fin n × Fin n => p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ sameEdge p q) =
              {p, p.swap} := by
            ext q; rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, sameEdge]
            constructor
            · rintro ⟨_, _, rfl | hsw⟩
              · left; rfl
              · right; exact (congrArg Prod.swap hsw).symm
            · rintro (rfl | rfl)
              · exact ⟨hp, hp, Or.inl rfl⟩
              · exact ⟨hp, Ne.symm hp, Or.inr rfl⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
          have hsw : A p.swap.1 p.swap.2 = A p.1 p.2 := hollow_symm hs p.1 p.2
          rw [hsw]; ring
    _ = 2 * ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2 := (Finset.mul_sum _ _ _).symm

-- Helper: count parity of 4 edges
private def even4 {n : ℕ} (p1 p2 p3 p4 : Fin n × Fin n) : Prop :=
  ∀ k : Fin n, Even ([p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2].count k)

private instance {n : ℕ} (p1 p2 p3 p4 : Fin n × Fin n) : Decidable (even4 p1 p2 p3 p4) := by
  unfold even4; infer_instance

private lemma cnt4_eq {n : ℕ} (p1 p2 p3 p4 : Fin n × Fin n) (k : Fin n) :
    [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2].count k =
    (if p1.1 = k then 1 else 0) + (if p1.2 = k then 1 else 0) +
    (if p2.1 = k then 1 else 0) + (if p2.2 = k then 1 else 0) +
    (if p3.1 = k then 1 else 0) + (if p3.2 = k then 1 else 0) +
    (if p4.1 = k then 1 else 0) + (if p4.2 = k then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega

private lemma even4_cancel_pair {n : ℕ} (p1 p2 p3 p4 : Fin n × Fin n)
    (hp3 : p3.1 ≠ p3.2) (hp4 : p4.1 ≠ p4.2) (h12 : sameEdge p1 p2) :
    even4 p1 p2 p3 p4 ↔ sameEdge p3 p4 := by
  have heq : even4 p1 p2 p3 p4 ↔ ∀ k : Fin n, Even ([p3.1, p3.2, p4.1, p4.2].count k) := by
    unfold even4; refine forall_congr' fun k => ?_
    rw [cnt4_eq]
    have hcnt2 : (if p1.1 = k then 1 else 0) + (if p1.2 = k then 1 else 0) +
        (if p2.1 = k then 1 else 0) + (if p2.2 = k then 1 else 0) =
        2 * ((if p1.1 = k then 1 else 0) + (if p1.2 = k then 1 else 0)) := by
      rcases h12 with rfl | hsw
      · omega
      · subst hsw; dsimp [Prod.swap]; omega
    have h34 : [p3.1, p3.2, p4.1, p4.2].count k =
        (if p3.1 = k then 1 else 0) + (if p3.2 = k then 1 else 0) +
        (if p4.1 = k then 1 else 0) + (if p4.2 = k then 1 else 0) := by
      simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega
    rw [h34, Nat.even_iff, Nat.even_iff]; omega
  rw [heq, pair_even_iff p3 p4 hp3 hp4]

private lemma even4_perm23 {n : ℕ} (p1 p2 p3 p4 : Fin n × Fin n) :
    even4 p1 p3 p2 p4 ↔ even4 p1 p2 p3 p4 := by
  unfold even4; refine forall_congr' fun k => by rw [cnt4_eq, cnt4_eq, Nat.even_iff, Nat.even_iff]; omega

private lemma even4_perm24 {n : ℕ} (p1 p2 p3 p4 : Fin n × Fin n) :
    even4 p1 p4 p3 p2 ↔ even4 p1 p2 p3 p4 := by
  unfold even4; refine forall_congr' fun k => by rw [cnt4_eq, cnt4_eq, Nat.even_iff, Nat.even_iff]; omega

-- Core characterization of non-pairing even 4-tuples: p1.2 appears in a UNIQUE partner among p2, p3, p4
private def hits (v : Fin n) (p : Fin n × Fin n) : Prop := p.1 = v ∨ p.2 = v

private instance {n : ℕ} (v : Fin n) (p : Fin n × Fin n) : Decidable (hits v p) := by
  unfold hits; infer_instance

private lemma cycle_case_equiv {n : ℕ} (p1 p2 p3 p4 : Fin n × Fin n)
    (h1 : p1.1 ≠ p1.2) (h2 : p2.1 ≠ p2.2) (h3 : p3.1 ≠ p3.2) (h4 : p4.1 ≠ p4.2)
    (hn12 : ¬ sameEdge p1 p2) (hn13 : ¬ sameEdge p1 p3) (hn14 : ¬ sameEdge p1 p4)
    (hev : even4 p1 p2 p3 p4) :
    (hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4) ∨
    (¬ hits p1.2 p2 ∧ hits p1.2 p3 ∧ ¬ hits p1.2 p4) ∨
    (¬ hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ hits p1.2 p4) := by
  have hno_pair : ¬ sameEdge p2 p3 ∧ ¬ sameEdge p2 p4 ∧ ¬ sameEdge p3 p4 := by
    refine ⟨fun hs => hn14 ?_, fun hs => hn13 ?_, fun hs => hn12 ?_⟩
    · have : even4 p2 p3 p1 p4 := by
        intro k; have := hev k; rw [cnt4_eq] at this ⊢; rw [Nat.even_iff] at this ⊢; omega
      exact (even4_cancel_pair p2 p3 p1 p4 h1 h4 hs).mp this
    · have : even4 p2 p4 p1 p3 := by
        intro k; have := hev k; rw [cnt4_eq] at this ⊢; rw [Nat.even_iff] at this ⊢; omega
      exact (even4_cancel_pair p2 p4 p1 p3 h1 h3 hs).mp this
    · have : even4 p3 p4 p1 p2 := by
        intro k; have := hev k; rw [cnt4_eq] at this ⊢; rw [Nat.even_iff] at this ⊢; omega
      exact (even4_cancel_pair p3 p4 p1 p2 h1 h2 hs).mp this
  have hcnt_b : (if hits p1.2 p2 then 1 else 0) + (if hits p1.2 p3 then 1 else 0) +
      (if hits p1.2 p4 then 1 else 0) = 1 ∨
      (if hits p1.2 p2 then 1 else 0) + (if hits p1.2 p3 then 1 else 0) +
      (if hits p1.2 p4 then 1 else 0) = 3 := by
    have hb := hev p1.2; rw [cnt4_eq, Nat.even_iff] at hb
    have hh : ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
        (if p.1 = p1.2 then 1 else 0) + (if p.2 = p1.2 then 1 else 0) = if hits p1.2 p then 1 else 0 :=
      fun p hp => by unfold hits; by_cases hx : p.1 = p1.2 <;> by_cases hy : p.2 = p1.2 <;> simp_all
    have hgrp : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℕ,
        x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 =
        x1 + x2 + (x3 + x4) + (x5 + x6) + (x7 + x8) := by intros; omega
    rw [hgrp, hh p2 h2, hh p3 h3, hh p4 h4] at hb
    have hp1a : (if p1.1 = p1.2 then 1 else 0) = 0 := by simp [h1]
    have hp1b : (if p1.2 = p1.2 then 1 else 0) = 1 := by simp
    rw [hp1a, hp1b] at hb
    split_ifs at hb ⊢ <;> omega
  rcases hcnt_b with h1b | h3b
  · by_cases hb2 : hits p1.2 p2 <;> by_cases hb3 : hits p1.2 p3 <;> by_cases hb4 : hits p1.2 p4 <;>
      simp_all
  · exfalso
    have hb2 : hits p1.2 p2 := by by_contra h; simp only [h, ↓reduceIte, zero_add] at h3b; split_ifs at h3b <;> omega
    have hb3 : hits p1.2 p3 := by by_contra h; simp only [h, ↓reduceIte, add_zero] at h3b; split_ifs at h3b <;> omega
    have hb4 : hits p1.2 p4 := by by_contra h; simp only [h, ↓reduceIte, add_zero] at h3b; split_ifs at h3b; omega
    let oth (p : Fin n × Fin n) : Fin n := if p.1 = p1.2 then p.2 else p.1
    have hoth_ne : ∀ p, p.1 ≠ p.2 → hits p1.2 p → oth p ≠ p1.2 := fun p hp hh => by
      unfold oth hits at *; rcases hh with hh | hh
      · simp only [hh, ↓reduceIte]; rw [hh] at hp; exact hp.symm
      · have hne : p.1 ≠ p1.2 := fun he => hp (he.trans hh.symm); simp [hne]
    have hoth_cnt : ∀ p k, p.1 ≠ p.2 → hits p1.2 p →
        (if p.1 = k then 1 else 0) + (if p.2 = k then 1 else 0) =
        (if p1.2 = k then 1 else 0) + (if oth p = k then 1 else 0) := fun p k hp hh => by
      unfold oth hits at *; rcases hh with hh | hh
      · simp [hh]
      · have hne : p.1 ≠ p1.2 := fun he => hp (he.trans hh.symm)
        simp only [hne, ↓reduceIte, hh, add_comm]
    have hsame_of_oth : ∀ p q, p.1 ≠ p.2 → q.1 ≠ q.2 → hits p1.2 p → hits p1.2 q →
        oth p = oth q → sameEdge p q := fun p q hp hq hh1 hh2 he => by
      unfold oth hits at *
      rcases hh1 with h1' | h1' <;> rcases hh2 with h2' | h2'
      · simp only [h1', h2', ↓reduceIte] at he; left; exact Prod.ext (h1'.trans h2'.symm) he
      · have hnq : q.1 ≠ p1.2 := fun hx => hq (hx.trans h2'.symm)
        simp only [h1', hnq, ↓reduceIte] at he; right; exact Prod.ext (h1'.trans h2'.symm) he
      · have hnp : p.1 ≠ p1.2 := fun hx => hp (hx.trans h1'.symm)
        simp only [h2', hnp, ↓reduceIte] at he; right; exact Prod.ext he (h1'.trans h2'.symm)
      · have hnp : p.1 ≠ p1.2 := fun hx => hp (hx.trans h1'.symm)
        have hnq : q.1 ≠ p1.2 := fun hx => hq (hx.trans h2'.symm)
        simp only [hnp, hnq, ↓reduceIte] at he; left; exact Prod.ext he (h1'.trans h2'.symm)
    have h2ne1 : oth p2 ≠ p1.1 := fun he => hn12 (by
      have := hsame_of_oth p1 p2 h1 h2 (Or.inr rfl) hb2 (by simp [oth, h1, he]); exact this)
    have h2ne3 : oth p2 ≠ oth p3 := fun he => hno_pair.1 (hsame_of_oth p2 p3 h2 h3 hb2 hb3 he)
    have h2ne4 : oth p2 ≠ oth p4 := fun he => hno_pair.2.1 (hsame_of_oth p2 p4 h2 h4 hb2 hb4 he)
    have h2neb : oth p2 ≠ p1.2 := hoth_ne p2 h2 hb2
    have hcnt2 := hev (oth p2)
    have hgrp : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℕ,
        x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 =
        x1 + x2 + (x3 + x4) + (x5 + x6) + (x7 + x8) := by intros; omega
    rw [cnt4_eq, hgrp, hoth_cnt p2 _ h2 hb2, hoth_cnt p3 _ h3 hb3, hoth_cnt p4 _ h4 hb4, Nat.even_iff] at hcnt2
    simp [h2ne1.symm, h2neb.symm, h2ne3.symm, h2ne4.symm] at hcnt2

-- Exact sum for the first 4-cycle subcase: hits p1.2 p2, ¬ hits p1.2 p3, ¬ hits p1.2 p4
private lemma cycle_subcase_sum {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, A j i = A i j) (_hdiag : ∀ i, A i i = 0) :
    ∑ p1 : Fin n × Fin n, ∑ p2 : Fin n × Fin n, ∑ p3 : Fin n × Fin n, ∑ p4 : Fin n × Fin n,
      (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
          ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧
          even4 p1 p2 p3 p4 ∧ hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
       then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) =
    16 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
      then A a b * A b c * A c d * A d a else 0 := by
  let P_lhs : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) → Prop :=
    fun ⟨p1, p2, p3, p4⟩ =>
      p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
      ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧
      even4 p1 p2 p3 p4 ∧ hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
  let g_lhs : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) → ℝ :=
    fun t => if P_lhs t then A t.1.1 t.1.2 * A t.2.1.1 t.2.1.2 * A t.2.2.1.1 t.2.2.1.2 * A t.2.2.2.1 t.2.2.2.2 else 0
  let S_lhs := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n))).filter P_lhs
  let P_rhs : Fin n × Fin n × Fin n × Fin n → Prop :=
    fun ⟨a, b, c, d⟩ => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  let g_rhs : Fin n × Fin n × Fin n × Fin n → ℝ :=
    fun q => if P_rhs q then A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1 else 0
  let D := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter P_rhs
  have hLHS : (∑ p1, ∑ p2, ∑ p3, ∑ p4,
      if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
         ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧
         even4 p1 p2 p3 p4 ∧ hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
      then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) =
      ∑ t ∈ S_lhs, A t.1.1 t.1.2 * A t.2.1.1 t.2.1.2 * A t.2.2.1.1 t.2.2.1.2 * A t.2.2.2.1 t.2.2.2.2 := by
    rw [Finset.sum_filter]
    symm
    change ∑ t, g_lhs t = ∑ p1, ∑ p2, ∑ p3, ∑ p4, g_lhs (p1, p2, p3, p4)
    rw [Fintype.sum_prod_type g_lhs]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Fintype.sum_prod_type (fun x => g_lhs (p1, x))]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    exact Fintype.sum_prod_type (fun x => g_lhs (p1, p2, x))
  have hRHS : (∑ a, ∑ b, ∑ c, ∑ d,
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
      then A a b * A b c * A c d * A d a else 0) =
      ∑ q ∈ D, A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1 := by
    rw [Finset.sum_filter]
    symm
    change ∑ q, g_rhs q = ∑ a, ∑ b, ∑ c, ∑ d, g_rhs (a, b, c, d)
    rw [Fintype.sum_prod_type g_rhs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type (fun x => g_rhs (a, x))]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Fintype.sum_prod_type (fun x => g_rhs (a, b, x))
  rw [hLHS, hRHS]
  let mkP (a b : Fin n) (sw : Bool) : Fin n × Fin n := if sw then (b, a) else (a, b)
  have hmkP_A : ∀ a b sw, A (mkP a b sw).1 (mkP a b sw).2 = A a b := fun a b sw => by
    cases sw <;> simp [mkP, hsym]
  let φ : ((Fin n × Fin n × Fin n × Fin n) × (Bool × Bool × Bool × Bool)) →
      ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) :=
    fun ⟨⟨a, b, c, d⟩, ⟨o2, sw, o3, o4⟩⟩ =>
      let p1 := (a, b)
      let p2 := mkP b c o2
      let p3 := if sw then mkP d a o3 else mkP c d o3
      let p4 := if sw then mkP c d o4 else mkP d a o4
      (p1, p2, p3, p4)
  have hcard16 : 16 * ∑ q ∈ D, A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1 =
      ∑ x ∈ D ×ˢ (Finset.univ : Finset (Bool × Bool × Bool × Bool)),
        A x.1.1 x.1.2.1 * A x.1.2.1 x.1.2.2.1 * A x.1.2.2.1 x.1.2.2.2 * A x.1.2.2.2 x.1.1 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ : Finset (Bool × Bool × Bool × Bool)).card : ℝ) = 16 := by norm_num
    rw [hc]
  rw [hcard16]
  refine (Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨a, b, c, d⟩, ⟨o2, sw, o3, o4⟩⟩ hx
    rcases (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2 with ⟨hab, hac, had, hbc, hbd, hcd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, ?_⟩
    have hm_ne : ∀ u v o, u ≠ v → (mkP u v o).1 ≠ (mkP u v o).2 := fun u v o h => by
      cases o <;> simp [mkP, h, h.symm]
    have hm_hits : ∀ x u v o, hits x (mkP u v o) ↔ x = u ∨ x = v := fun x u v o => by
      cases o <;> simp [mkP, hits, eq_comm, or_comm]
    have hm_nsame : ∀ u v w z o, ¬ (u = w ∧ v = z ∨ u = z ∧ v = w) → ¬ sameEdge (u, v) (mkP w z o) :=
      fun u v w z o hn hs => by
        cases o <;> simp only [mkP, sameEdge, Prod.swap, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at hs
        · exact hn hs
        · exact hn hs.symm
    have hev_mk : even4 (a, b) (mkP b c o2)
        (if sw then mkP d a o3 else mkP c d o3)
        (if sw then mkP c d o4 else mkP d a o4) := fun k => by
      rw [cnt4_eq, Nat.even_iff]
      have hm : ∀ (u v : Fin n) (o : Bool),
          (if (mkP u v o).1 = k then 1 else 0) + (if (mkP u v o).2 = k then 1 else 0) =
          (if u = k then 1 else 0) + (if v = k then 1 else 0) := fun u v o => by
        cases o <;> simp only [mkP, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hgrp : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℕ,
          x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 =
          (x1 + x2) + (x3 + x4) + (x5 + x6) + (x7 + x8) := by intros; omega
      rw [hgrp, hm b c o2]
      cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, hm] <;> omega
    refine ⟨hab, hm_ne b c o2 hbc, ?_, ?_, ?_, ?_, ?_, hev_mk, ?_, ?_, ?_⟩
    · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hm_ne c d o3 hcd
      · exact hm_ne d a o3 had.symm
    · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hm_ne d a o4 had.symm
      · exact hm_ne c d o4 hcd
    · exact hm_nsame a b b c o2 (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction)
    · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hm_nsame a b c d o3 (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction)
      · exact hm_nsame a b d a o3 (by rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> contradiction)
    · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hm_nsame a b d a o4 (by rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> contradiction)
      · exact hm_nsame a b c d o4 (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction)
    · exact (hm_hits b b c o2).mpr (Or.inl rfl)
    · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, hm_hits, not_or]
      · exact ⟨hbc, hbd⟩
      · exact ⟨hbd, hab.symm⟩
    · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, hm_hits, not_or]
      · exact ⟨hbd, hab.symm⟩
      · exact ⟨hbc, hbd⟩
  · rintro ⟨⟨a1, b1, c1, d1⟩, ⟨o21, sw1, o31, o41⟩⟩ hx1 ⟨⟨a2, b2, c2, d2⟩, ⟨o22, sw2, o32, o42⟩⟩ hx2 heq
    rcases (Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).2 with ⟨hab1, hac1, had1, hbc1, hbd1, hcd1⟩
    rcases (Finset.mem_filter.mp (Finset.mem_product.mp hx2).1).2 with ⟨hab2, hac2, had2, hbc2, hbd2, hcd2⟩
    have h1 : (a1, b1) = (a2, b2) := congrArg Prod.fst heq
    have ha : a1 = a2 := congrArg Prod.fst h1
    have hb : b1 = b2 := congrArg Prod.snd h1
    subst ha; subst hb
    have h2 : mkP b1 c1 o21 = mkP b1 c2 o22 := congrArg (fun t => t.2.1) heq
    have hc_o2 : c1 = c2 ∧ o21 = o22 := by
      cases o21 <;> cases o22 <;> simp only [mkP, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h2
      · exact ⟨h2.2, rfl⟩
      · exact absurd h2.1 hbc2
      · exact absurd h2.1.symm hbc1
      · exact ⟨h2.1, rfl⟩
    rcases hc_o2 with ⟨rfl, rfl⟩
    have h3 : (if sw1 then mkP d1 a1 o31 else mkP c1 d1 o31) =
        (if sw2 then mkP d2 a1 o32 else mkP c1 d2 o32) := congrArg (fun t => t.2.2.1) heq
    have h4 : (if sw1 then mkP c1 d1 o41 else mkP d1 a1 o41) =
        (if sw2 then mkP c1 d2 o42 else mkP d2 a1 o42) := congrArg (fun t => t.2.2.2) heq
    have hmk_left : ∀ (u v1 v2 : Fin n) (o1 o2 : Bool), u ≠ v1 → u ≠ v2 →
        mkP u v1 o1 = mkP u v2 o2 → v1 = v2 ∧ o1 = o2 := fun u v1 v2 o1 o2 h1 h2 he => by
      cases o1 <;> cases o2 <;> simp only [mkP, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
      · exact ⟨he.2, rfl⟩
      · exact absurd he.1 h2
      · exact absurd he.1.symm h1
      · exact ⟨he.1, rfl⟩
    have hmk_right : ∀ (u1 u2 v : Fin n) (o1 o2 : Bool), u1 ≠ v → u2 ≠ v →
        mkP u1 v o1 = mkP u2 v o2 → u1 = u2 ∧ o1 = o2 := fun u1 u2 v o1 o2 h1 h2 he => by
      cases o1 <;> cases o2 <;> simp only [mkP, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
      · exact ⟨he.1, rfl⟩
      · exact absurd he.2 h2.symm
      · exact absurd he.2.symm h1.symm
      · exact ⟨he.2, rfl⟩
    have hsw : sw1 = sw2 := by
      cases sw1 <;> cases sw2
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3
        cases o31 <;> cases o32 <;> simp only [mkP, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h3
        · exact absurd h3.2 had1.symm
        · exact absurd h3.1 hac1.symm
        · exact absurd h3.2 hac1.symm
        · exact absurd h3.1 had1.symm
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3
        cases o31 <;> cases o32 <;> simp only [mkP, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h3
        · exact absurd h3.2 had2
        · exact absurd h3.2 hac1
        · exact absurd h3.1 hac1
        · exact absurd h3.1 had2
      · rfl
    subst hsw
    cases sw1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3 h4
      obtain ⟨rfl, rfl⟩ := hmk_left c1 d1 d2 o31 o32 hcd1 hcd2 h3
      obtain ⟨_, rfl⟩ := hmk_right d1 d1 a1 o41 o42 had1.symm had1.symm h4
      rfl
    · simp only [↓reduceIte] at h3 h4
      obtain ⟨rfl, rfl⟩ := hmk_right d1 d2 a1 o31 o32 had1.symm had2.symm h3
      obtain ⟨_, rfl⟩ := hmk_left c1 d1 d1 o41 o42 hcd1 hcd1 h4
      rfl
  · rintro ⟨p1, p2, p3, p4⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3, h4, hn12, hn13, hn14, hev, hb2, hnb3, hnb4⟩
    have hmk_of_hits : ∀ (u : Fin n) (p : Fin n × Fin n), p.1 ≠ p.2 → hits u p →
        p = mkP u (if p.1 = u then p.2 else p.1) (decide (p.1 ≠ u)) := fun u ⟨x, y⟩ hpne hh => by
      rcases hh with rfl | rfl
      · simp [mkP]
      · simp [mkP, hpne]
    have hmk_of_hits_rev : ∀ (u : Fin n) (p : Fin n × Fin n), p.1 ≠ p.2 → hits u p →
        p = mkP (if p.2 = u then p.1 else p.2) u (decide (p.2 ≠ u)) := fun u ⟨x, y⟩ hpne hh => by
      rcases hh with rfl | rfl
      · simp [mkP, hpne.symm]
      · simp [mkP]
    have hmk_cnt : ∀ (u v k : Fin n) (o : Bool),
        (if (mkP u v o).1 = k then 1 else 0) + (if (mkP u v o).2 = k then 1 else 0) =
        (if u = k then 1 else 0) + (if v = k then 1 else 0) := fun u v k o => by
      cases o <;> simp only [mkP, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hmk_ne_out : ∀ (u v : Fin n) (o : Bool), (mkP u v o).1 ≠ (mkP u v o).2 → u ≠ v :=
      fun u v o h he => by cases o <;> simp [mkP, he] at h
    have hmk_hits_iff : ∀ (x u v : Fin n) (o : Bool), hits x (mkP u v o) ↔ x = u ∨ x = v :=
      fun x u v o => by cases o <;> simp [mkP, hits, eq_comm, or_comm]
    have hhit_cnt : ∀ (u : Fin n) (p : Fin n × Fin n), p.1 ≠ p.2 →
        (if p.1 = u then 1 else 0) + (if p.2 = u then 1 else 0) = if hits u p then 1 else 0 :=
      fun u p hpne => by
        unfold hits
        by_cases hx : p.1 = u
        · have hy : p.2 ≠ u := fun hy => hpne (hx.trans hy.symm)
          simp [hx, hy]
        · by_cases hy : p.2 = u <;> simp [hx, hy]
    have hgrp8 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℕ,
        x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 =
        (x1 + x2) + (x3 + x4) + (x5 + x6) + (x7 + x8) := by intros; omega
    have hsame_ab : ∀ u v : Fin n, ∀ o : Bool, u = p1.1 → v = p1.2 → sameEdge p1 (mkP u v o) :=
      fun u v o hu hv => by
        cases o
        · left; exact Prod.ext hu.symm hv.symm
        · right; exact Prod.ext hu.symm hv.symm
    have hsame_ba : ∀ u v : Fin n, ∀ o : Bool, u = p1.2 → v = p1.1 → sameEdge p1 (mkP u v o) :=
      fun u v o hu hv => by
        cases o
        · right; exact Prod.ext hv.symm hu.symm
        · left; exact Prod.ext hv.symm hu.symm
    let a := p1.1; let b := p1.2
    let c := if p2.1 = b then p2.2 else p2.1
    let o2 : Bool := decide (p2.1 ≠ b)
    have hp2_eq : p2 = mkP b c o2 := hmk_of_hits b p2 h2 hb2
    have hbc : b ≠ c := hmk_ne_out b c o2 (hp2_eq ▸ h2)
    have hac : a ≠ c := fun he => hn12 (hp2_eq ▸ hsame_ba b c o2 rfl he.symm)
    have ha_sum : (if hits a p3 then 1 else 0) + (if hits a p4 then 1 else 0) = 1 := by
      have hcnt := hev a; rw [cnt4_eq, hgrp8, Nat.even_iff] at hcnt
      have h1a : (if p1.1 = a then 1 else 0) + (if p1.2 = a then 1 else 0) = 1 := by
        change (if a = a then 1 else 0) + (if b = a then 1 else 0) = 1
        rw [if_pos rfl, if_neg h1.symm]
      have h2a : (if p2.1 = a then 1 else 0) + (if p2.2 = a then 1 else 0) = 0 := by
        rw [hp2_eq, hmk_cnt, if_neg h1.symm, if_neg hac.symm]
      rw [h1a, h2a, hhit_cnt a p3 h3, hhit_cnt a p4 h4] at hcnt
      split_ifs at hcnt ⊢ <;> omega
    have hc_sum : (if hits c p3 then 1 else 0) + (if hits c p4 then 1 else 0) = 1 := by
      have hcnt := hev c; rw [cnt4_eq, hgrp8, Nat.even_iff] at hcnt
      have h1c : (if p1.1 = c then 1 else 0) + (if p1.2 = c then 1 else 0) = 0 := by
        change (if a = c then 1 else 0) + (if b = c then 1 else 0) = 0
        rw [if_neg hac, if_neg hbc]
      have h2c : (if p2.1 = c then 1 else 0) + (if p2.2 = c then 1 else 0) = 1 := by
        rw [hp2_eq, hmk_cnt, if_neg hbc, if_pos rfl]
      rw [h1c, h2c, hhit_cnt c p3 h3, hhit_cnt c p4 h4] at hcnt
      split_ifs at hcnt ⊢ <;> omega
    have hno_ac : ∀ (q r : Fin n × Fin n), q.1 ≠ q.2 → r.1 ≠ r.2 →
        ¬ hits b r → ¬ hits a r → ¬ hits c r → even4 p1 p2 q r →
        hits a q → hits c q → False := fun q r hq hr hbr har hcr hevq haq hcq => by
      have hcnt := hevq r.1; rw [cnt4_eq, hgrp8, Nat.even_iff] at hcnt
      have hra : r.1 ≠ a := fun he => har (Or.inl he)
      have hrb : r.1 ≠ b := fun he => hbr (Or.inl he)
      have hrc : r.1 ≠ c := fun he => hcr (Or.inl he)
      have h1r : (if p1.1 = r.1 then 1 else 0) + (if p1.2 = r.1 then 1 else 0) = 0 := by
        rw [if_neg hra.symm, if_neg hrb.symm]
      have h2r : (if p2.1 = r.1 then 1 else 0) + (if p2.2 = r.1 then 1 else 0) = 0 := by
        rw [hp2_eq, hmk_cnt, if_neg hrb.symm, if_neg hrc.symm]
      have hqr : (if q.1 = r.1 then 1 else 0) + (if q.2 = r.1 then 1 else 0) = 0 := by
        have hq1 : q.1 ≠ r.1 := fun he => by
          rcases haq with hA | hA <;> rcases hcq with hC | hC
          · exact hac (hA.symm.trans hC)
          · exact hra (he.symm.trans hA)
          · exact hrc (he.symm.trans hC)
          · exact hac (hA.symm.trans hC)
        have hq2 : q.2 ≠ r.1 := fun he => by
          rcases haq with hA | hA <;> rcases hcq with hC | hC
          · exact hac (hA.symm.trans hC)
          · exact hrc (he.symm.trans hC)
          · exact hra (he.symm.trans hA)
          · exact hac (hA.symm.trans hC)
        rw [if_neg hq1, if_neg hq2]
      have hrr : (if r.1 = r.1 then 1 else 0) + (if r.2 = r.1 then 1 else 0) = 1 := by
        rw [if_pos rfl, if_neg hr.symm]
      rw [h1r, h2r, hqr, hrr] at hcnt
      omega
    have hev_swap : even4 p1 p2 p4 p3 := fun k => by
      have hk := hev k
      rw [cnt4_eq, hgrp8] at hk ⊢
      have : (if p1.1 = k then 1 else 0) + (if p1.2 = k then 1 else 0) +
          ((if p2.1 = k then 1 else 0) + (if p2.2 = k then 1 else 0)) +
          ((if p4.1 = k then 1 else 0) + (if p4.2 = k then 1 else 0)) +
          ((if p3.1 = k then 1 else 0) + (if p3.2 = k then 1 else 0)) =
          (if p1.1 = k then 1 else 0) + (if p1.2 = k then 1 else 0) +
          ((if p2.1 = k then 1 else 0) + (if p2.2 = k then 1 else 0)) +
          ((if p3.1 = k then 1 else 0) + (if p3.2 = k then 1 else 0)) +
          ((if p4.1 = k then 1 else 0) + (if p4.2 = k then 1 else 0)) := by omega
      rwa [this]
    have hcases : (hits c p3 ∧ ¬ hits a p3 ∧ hits a p4 ∧ ¬ hits c p4) ∨
        (hits a p3 ∧ ¬ hits c p3 ∧ hits c p4 ∧ ¬ hits a p4) := by
      have hno_ac3 : ¬ (hits a p3 ∧ hits c p3) := fun ⟨ha3, hc3⟩ =>
        hno_ac p3 p4 h3 h4 hnb4 (by by_contra hx; simp [ha3, hx] at ha_sum)
          (by by_contra hx; simp [hc3, hx] at hc_sum) hev ha3 hc3
      have hno_ac4 : ¬ (hits a p4 ∧ hits c p4) := fun ⟨ha4, hc4⟩ =>
        hno_ac p4 p3 h4 h3 hnb3 (by by_contra hx; simp [ha4, hx] at ha_sum)
          (by by_contra hx; simp [hc4, hx] at hc_sum) hev_swap ha4 hc4
      by_cases ha3 : hits a p3
      · have hna4 : ¬ hits a p4 := by by_contra hx; simp [ha3, hx] at ha_sum
        have hnc3 : ¬ hits c p3 := fun hc3 => hno_ac3 ⟨ha3, hc3⟩
        have hc4 : hits c p4 := by by_contra hx; simp [hnc3, hx] at hc_sum
        exact Or.inr ⟨ha3, hnc3, hc4, hna4⟩
      · have ha4 : hits a p4 := by by_contra hx; simp [ha3, hx] at ha_sum
        have hnc4 : ¬ hits c p4 := fun hc4 => hno_ac4 ⟨ha4, hc4⟩
        have hc3 : hits c p3 := by by_contra hx; simp [hx, hnc4] at hc_sum
        exact Or.inl ⟨hc3, ha3, ha4, hnc4⟩
    have hpair_complete : ∀ (q r : Fin n × Fin n), q.1 ≠ q.2 → r.1 ≠ r.2 →
        hits c q → ¬ hits a q → ¬ hits b q → hits a r → ¬ hits c r → ¬ hits b r →
        even4 p1 p2 q r →
        ∃ (d : Fin n) (oq or' : Bool),
          a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ q = mkP c d oq ∧ r = mkP d a or' :=
      fun q r hq hr hcq hnaq hnbq har hncr hnbr hevq => by
        let d := if q.1 = c then q.2 else q.1
        let oq : Bool := decide (q.1 ≠ c)
        let or' : Bool := decide (r.2 ≠ a)
        have hq_eq : q = mkP c d oq := hmk_of_hits c q hq hcq
        have hda : d ≠ a := fun he => hnaq (by rw [hq_eq, hmk_hits_iff]; exact Or.inr he.symm)
        have hdb : d ≠ b := fun he => hnbq (by rw [hq_eq, hmk_hits_iff]; exact Or.inr he.symm)
        have hdc : d ≠ c := (hmk_ne_out c d oq (hq_eq ▸ hq)).symm
        have hhd : hits d r := by
          have hcnt := hevq d; rw [cnt4_eq, hgrp8, Nat.even_iff] at hcnt
          have h1d : (if p1.1 = d then 1 else 0) + (if p1.2 = d then 1 else 0) = 0 := by
            rw [if_neg hda.symm, if_neg hdb.symm]
          have h2d : (if p2.1 = d then 1 else 0) + (if p2.2 = d then 1 else 0) = 0 := by
            rw [hp2_eq, hmk_cnt, if_neg hdb.symm, if_neg hdc.symm]
          have hqd : (if q.1 = d then 1 else 0) + (if q.2 = d then 1 else 0) = 1 := by
            rw [hq_eq, hmk_cnt, if_neg hdc.symm, if_pos rfl]
          rw [h1d, h2d, hqd, hhit_cnt d r hr] at hcnt
          split_ifs at hcnt ⊢ <;> omega
        have hr_eq : r = mkP d a or' := by
          have h0 := hmk_of_hits_rev a r hr har
          have hif : (if r.2 = a then r.1 else r.2) = d := by
            rcases har with hA | hA <;> rcases hhd with hD | hD
            · exact absurd (hA.symm.trans hD) hda.symm
            · have hne : r.2 ≠ a := fun he => hr (hA.trans he.symm)
              rw [if_neg hne, hD]
            · rw [if_pos hA, hD]
            · exact absurd (hA.symm.trans hD) hda.symm
          rwa [hif] at h0
        exact ⟨d, oq, or', hda.symm, hdb.symm, hdc.symm, hq_eq, hr_eq⟩
    rcases hcases with ⟨hc3, hna3, ha4, hnc4⟩ | ⟨ha3, hnc3, hc4, hna4⟩
    · obtain ⟨d, o3, o4, had, hbd, hcd, hp3_eq, hp4_eq⟩ :=
        hpair_complete p3 p4 h3 h4 hc3 hna3 hnb3 ha4 hnc4 hnb4 hev
      refine ⟨⟨(a, b, c, d), (o2, false, o3, o4)⟩, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hac, had, hbc, hbd, hcd⟩,
          Finset.mem_univ _⟩, ?_⟩
      simp only [φ, Bool.false_eq_true, ↓reduceIte, ← hp2_eq, ← hp3_eq, ← hp4_eq, a, b, Prod.mk.eta]
    · obtain ⟨d, o4, o3, had, hbd, hcd, hp4_eq, hp3_eq⟩ :=
        hpair_complete p4 p3 h4 h3 hc4 hna4 hnb4 ha3 hnc3 hnb3 hev_swap
      refine ⟨⟨(a, b, c, d), (o2, true, o3, o4)⟩, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hac, had, hbc, hbd, hcd⟩,
          Finset.mem_univ _⟩, ?_⟩
      simp only [φ, ↓reduceIte, ← hp2_eq, ← hp3_eq, ← hp4_eq, a, b, Prod.mk.eta]
  · rintro ⟨⟨a, b, c, d⟩, ⟨o2, sw, o3, o4⟩⟩ _
    dsimp only [φ]
    cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, hmkP_A] <;> ring

private lemma trace_A4_le_S2 {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, A j i = A i j) (hdiag : ∀ i, A i i = 0) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
      then A a b * A b c * A c d * A d a else 0) ≤
    (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ^ 2 := by
  have h1 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
      then A a b * A b c * A c d * A d a else 0) ≤
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, A a b * A b c * A c d * A d a := by
    have hdiff : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ((A a b * A b c * A c d * A d a) -
         (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
          then A a b * A b c * A c d * A d a else 0)) ≥ 0 := by
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => ?_
      by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
      · simp [h]
      · simp only [h, ↓reduceIte, sub_zero]
        by_cases hab : a = b
        · subst hab; simp [hdiag]
        · by_cases hbc : b = c
          · subst hbc; simp [hdiag]
          · by_cases hcd : c = d
            · subst hcd; simp [hdiag]
            · by_cases hda : d = a
              · subst hda; simp [hdiag]
              · have hac_or_hbd : a = c ∨ b = d := by
                  by_contra hno; push Not at hno
                  exact h ⟨hab, hno.1, Ne.symm hda, hbc, hno.2, hcd⟩
                rcases hac_or_hbd with rfl | rfl
                · have : A a b * A b a * A a d * A d a = (A a b * A a d) ^ 2 := by
                    rw [hsym b a, hsym d a]; ring
                  rw [this]; exact sq_nonneg _
                · rw [show A a b * A b c * A c b * A b a = (A a b * A b c) ^ 2 by
                    rw [hsym c b, hsym b a]; ring]
                  exact sq_nonneg _
    have hsub : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, A a b * A b c * A c d * A d a) -
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
          then A a b * A b c * A c d * A d a else 0) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          ((A a b * A b c * A c d * A d a) -
           (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
            then A a b * A b c * A c d * A d a else 0)) := by
      simp_rw [Finset.sum_sub_distrib]
    linarith
  have h2 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, A a b * A b c * A c d * A d a) =
      ∑ a : Fin n, ∑ c : Fin n, (∑ b : Fin n, A a b * A b c) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ b, ∑ c, ∑ d, A a b * A b c * A c d * A d a
        = ∑ c, ∑ b, ∑ d, A a b * A b c * A c d * A d a := Finset.sum_comm
      _ = ∑ c, (∑ b, A a b * A b c) * (∑ d, A c d * A d a) :=
          Finset.sum_congr rfl fun c _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ c, (∑ b, A a b * A b c) ^ 2 :=
          Finset.sum_congr rfl fun c _ => by
            have : ∑ d, A c d * A d a = ∑ b, A a b * A b c :=
              Finset.sum_congr rfl fun d _ => by rw [hsym d a, hsym c d]; ring
            rw [this, sq]
  have h3 : ∑ a : Fin n, ∑ c : Fin n, (∑ b : Fin n, A a b * A b c) ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ^ 2 := by
    have hcs : ∀ a c : Fin n, (∑ b : Fin n, A a b * A b c) ^ 2 ≤
        (∑ b : Fin n, (A a b) ^ 2) * (∑ b : Fin n, (A b c) ^ 2) := fun a c =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => A a b) (fun b => A b c)
    calc ∑ a : Fin n, ∑ c : Fin n, (∑ b : Fin n, A a b * A b c) ^ 2
        ≤ ∑ a : Fin n, ∑ c : Fin n, (∑ b : Fin n, (A a b) ^ 2) * (∑ b : Fin n, (A b c) ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hcs a c
      _ = (∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2) * (∑ c : Fin n, ∑ b : Fin n, (A b c) ^ 2) := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ = (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ^ 2 := by
          have : ∑ c : Fin n, ∑ b : Fin n, (A b c) ^ 2 = ∑ b : Fin n, ∑ c : Fin n, (A b c) ^ 2 :=
            Finset.sum_comm
          rw [this, sq]
  linarith


private lemma sum4_add {α : Type*} [Fintype α] (f g : α → α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, (f a b c d + g a b c d)) =
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) + (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) := by
  simp_rw [Finset.sum_add_distrib]

private lemma sum4_swap23 {α : Type*} [Fintype α] (f : α → α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a c b d) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum4_perm24 {α : Type*} [Fintype α] (f : α → α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a d c b) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a d c b
      = ∑ a, ∑ b, ∑ d, ∑ c, f a d c b := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a d c b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b, f a d c b := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma pairTerm_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ) (hsym : ∀ i j, A j i = A i j)
    (q1 q2 q3 q4 : Fin n × Fin n) (h12 : sameEdge q1 q2) (h34 : sameEdge q3 q4) :
    0 ≤ A q1.1 q1.2 * A q2.1 q2.2 * A q3.1 q3.2 * A q4.1 q4.2 := by
  have he : ∀ p q : Fin n × Fin n, sameEdge p q → A q.1 q.2 = A p.1 p.2 := fun p q h => by
    rcases h with rfl | hsw
    · rfl
    · subst hsw; exact hsym _ _
  rw [he q1 q2 h12, he q3 q4 h34]
  have : A q1.1 q1.2 * A q1.1 q1.2 * A q3.1 q3.2 * A q3.1 q3.2 = (A q1.1 q1.2 * A q3.1 q3.2) ^ 2 := by ring
  rw [this]; exact sq_nonneg _

private lemma even4_pointwise_le {n : ℕ} (A : Fin n → Fin n → ℝ) (hsym : ∀ i j, A j i = A i j)
    (p1 p2 p3 p4 : Fin n × Fin n) :
    (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
     then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) ≤
    (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p1 p2 ∧ sameEdge p3 p4
     then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) +
    (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p1 p3 ∧ sameEdge p2 p4
     then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) +
    (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ sameEdge p1 p4 ∧ sameEdge p3 p2
     then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) +
    (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
        ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
        hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
     then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) +
    (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
        ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
        hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
     then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) +
    (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
        ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
        hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
     then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) := by
  let w := A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2
  have hpair_nn : ∀ q1 q2 q3 q4 : Fin n × Fin n,
      0 ≤ (if q1.1 ≠ q1.2 ∧ q2.1 ≠ q2.2 ∧ q3.1 ≠ q3.2 ∧ q4.1 ≠ q4.2 ∧ sameEdge q1 q2 ∧ sameEdge q3 q4
           then A q1.1 q1.2 * A q2.1 q2.2 * A q3.1 q3.2 * A q4.1 q4.2 else 0) := fun q1 q2 q3 q4 => by
    split_ifs with h
    · exact pairTerm_nonneg A hsym q1 q2 q3 q4 h.2.2.2.2.1 h.2.2.2.2.2
    · exact le_rfl
  have ht1_nn := hpair_nn p1 p2 p3 p4
  have ht2_nn := hpair_nn p1 p3 p2 p4
  have ht3_nn := hpair_nn p1 p4 p3 p2
  by_cases hall : p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
  · rcases hall with ⟨h1, h2, h3, h4, hev⟩
    have hperm3 := (even4_perm23 p1 p2 p3 p4).mpr hev
    have hperm4 := (even4_perm24 p1 p2 p3 p4).mpr hev
    have hL : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
               then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = w :=
      if_pos ⟨h1, h2, h3, h4, hev⟩
    by_cases h12 : sameEdge p1 p2
    · have h34 := (even4_cancel_pair p1 p2 p3 p4 h3 h4 h12).mp hev
      have ht1 : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p1 p2 ∧ sameEdge p3 p4
                  then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = w :=
        if_pos ⟨h1, h2, h3, h4, h12, h34⟩
      have hc1_z : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
          ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
          hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
          then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = 0 :=
        if_neg (fun h => h.2.2.2.2.1 h12)
      have hc2_z : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
          ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
          hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
          then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = 0 :=
        if_neg (fun h => h.2.2.2.2.2.1 h12)
      have hc3_z : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
          ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
          hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
          then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = 0 :=
        if_neg (fun h => h.2.2.2.2.2.2.1 h12)
      linarith
    · by_cases h13 : sameEdge p1 p3
      · have h24 := (even4_cancel_pair p1 p3 p2 p4 h2 h4 h13).mp hperm3
        have ht2 : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p1 p3 ∧ sameEdge p2 p4
                    then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = w := by
          rw [if_pos ⟨h1, h3, h2, h4, h13, h24⟩]; dsimp only [w]; ring
        have hc1_z : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
            ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
            hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
            then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = 0 :=
          if_neg (fun h => h.2.2.2.2.2.1 h13)
        have hc2_z : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
            ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
            hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
            then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = 0 :=
          if_neg (fun h => h.2.2.2.2.1 h13)
        have hc3_z : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
            ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
            hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
            then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = 0 :=
          if_neg (fun h => h.2.2.2.2.2.1 h13)
        linarith
      · by_cases h14 : sameEdge p1 p4
        · have h32 := (even4_cancel_pair p1 p4 p3 p2 h3 h2 h14).mp hperm4
          have ht3 : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ sameEdge p1 p4 ∧ sameEdge p3 p2
                      then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = w := by
            rw [if_pos ⟨h1, h4, h3, h2, h14, h32⟩]; dsimp only [w]; ring
          have hc1_z : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
              ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
              hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
              then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = 0 :=
            if_neg (fun h => h.2.2.2.2.2.2.1 h14)
          have hc2_z : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
              ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
              hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
              then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = 0 :=
            if_neg (fun h => h.2.2.2.2.2.2.1 h14)
          have hc3_z : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
              ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
              hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
              then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = 0 :=
            if_neg (fun h => h.2.2.2.2.1 h14)
          linarith
        · rcases cycle_case_equiv p1 p2 p3 p4 h1 h2 h3 h4 h12 h13 h14 hev with
            ⟨hb2, hnb3, hnb4⟩ | ⟨hnb2, hb3, hnb4⟩ | ⟨hnb2, hnb3, hb4⟩
          · have hc1_w : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
                ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
                hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
                then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = w :=
              if_pos ⟨h1, h2, h3, h4, h12, h13, h14, hev, hb2, hnb3, hnb4⟩
            have hc2_z : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
                ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
                hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
                then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = 0 :=
              if_neg (fun h => hnb3 h.2.2.2.2.2.2.2.2.1)
            have hc3_z : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
                ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
                hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
                then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = 0 :=
              if_neg (fun h => hnb4 h.2.2.2.2.2.2.2.2.1)
            linarith
          · have hc1_z : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
                ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
                hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
                then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = 0 :=
              if_neg (fun h => hnb2 h.2.2.2.2.2.2.2.2.1)
            have hc2_w : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
                ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
                hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
                then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = w := by
              rw [if_pos ⟨h1, h3, h2, h4, h13, h12, h14, hperm3, hb3, hnb2, hnb4⟩]; dsimp only [w]; ring
            have hc3_z : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
                ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
                hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
                then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = 0 :=
              if_neg (fun h => hnb4 h.2.2.2.2.2.2.2.2.1)
            linarith
          · have hc1_z : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
                ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
                hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
                then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = 0 :=
              if_neg (fun h => hnb2 h.2.2.2.2.2.2.2.2.1)
            have hc2_z : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
                ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
                hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
                then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = 0 :=
              if_neg (fun h => hnb3 h.2.2.2.2.2.2.2.2.1)
            have hc3_w : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
                ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
                hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
                then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = w := by
              rw [if_pos ⟨h1, h4, h3, h2, h14, h13, h12, hperm4, hb4, hnb3, hnb2⟩]; dsimp only [w]; ring
            linarith
  · have hL : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
               then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = 0 :=
      if_neg hall
    have hc1_z : (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧
        ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p2 p3 p4 ∧
        hits p1.2 p2 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p4
        then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) = 0 :=
      if_neg (fun h => hall ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
    have hc2_z : (if p1.1 ≠ p1.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧ p4.1 ≠ p4.2 ∧
        ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ ¬ sameEdge p1 p4 ∧ even4 p1 p3 p2 p4 ∧
        hits p1.2 p3 ∧ ¬ hits p1.2 p2 ∧ ¬ hits p1.2 p4
        then A p1.1 p1.2 * A p3.1 p3.2 * A p2.1 p2.2 * A p4.1 p4.2 else 0) = 0 :=
      if_neg (fun h => hall ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, (even4_perm23 p1 p2 p3 p4).mp h.2.2.2.2.2.2.2.1⟩)
    have hc3_z : (if p1.1 ≠ p1.2 ∧ p4.1 ≠ p4.2 ∧ p3.1 ≠ p3.2 ∧ p2.1 ≠ p2.2 ∧
        ¬ sameEdge p1 p4 ∧ ¬ sameEdge p1 p3 ∧ ¬ sameEdge p1 p2 ∧ even4 p1 p4 p3 p2 ∧
        hits p1.2 p4 ∧ ¬ hits p1.2 p3 ∧ ¬ hits p1.2 p2
        then A p1.1 p1.2 * A p4.1 p4.2 * A p3.1 p3.2 * A p2.1 p2.2 else 0) = 0 :=
      if_neg (fun h => hall ⟨h.1, h.2.2.2.1, h.2.2.1, h.2.1, (even4_perm24 p1 p2 p3 p4).mp h.2.2.2.2.2.2.2.1⟩)
    linarith

private lemma pair_diag_sum {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, A j i = A i j) (hdiag : ∀ i, A i i = 0) :
    (∑ p1 : Fin n × Fin n, ∑ p2 : Fin n × Fin n, ∑ p3 : Fin n × Fin n, ∑ p4 : Fin n × Fin n,
      if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p1 p2 ∧ sameEdge p3 p4
      then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) =
    4 * (∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2) ^ 2 := by
  let S := ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2
  have h1 : ∀ p : Fin n × Fin n, (∑ r : Fin n × Fin n,
      if p.1 ≠ p.2 ∧ r.1 ≠ r.2 ∧ sameEdge p r then A p.1 p.2 * A r.1 r.2 else 0) =
      2 * (A p.1 p.2) ^ 2 := fun p => by
    by_cases hp : p.1 = p.2
    · simp [hdiag, hp]
    · have hne : p ≠ p.swap := fun h => hp (congrArg Prod.fst h)
      have hfilt : (Finset.univ.filter fun r : Fin n × Fin n => p.1 ≠ p.2 ∧ r.1 ≠ r.2 ∧ sameEdge p r) =
          {p, p.swap} := by
        ext r; rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, sameEdge]
        constructor
        · rintro ⟨_, _, rfl | hsw⟩
          · left; rfl
          · right; exact (congrArg Prod.swap hsw).symm
        · rintro (rfl | rfl)
          · exact ⟨hp, hp, Or.inl rfl⟩
          · exact ⟨hp, Ne.symm hp, Or.inr rfl⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne, Prod.fst_swap, Prod.snd_swap, hsym p.1 p.2]
      ring
  have hfact : ∀ p1 p2 p3 p4 : Fin n × Fin n,
      (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p1 p2 ∧ sameEdge p3 p4
       then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) =
      (if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ sameEdge p1 p2 then A p1.1 p1.2 * A p2.1 p2.2 else 0) *
      (if p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p3 p4 then A p3.1 p3.2 * A p4.1 p4.2 else 0) :=
    fun p1 p2 p3 p4 => by
      by_cases hL : p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ sameEdge p1 p2
      · by_cases hR : p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ sameEdge p3 p4
        · rw [if_pos ⟨hL.1, hL.2.1, hR.1, hR.2.1, hL.2.2, hR.2.2⟩, if_pos hL, if_pos hR]; ring
        · rw [if_neg (fun h => hR ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩), if_pos hL, if_neg hR, mul_zero]
      · rw [if_neg (fun h => hL ⟨h.1, h.2.1, h.2.2.2.2.1⟩), if_neg hL, zero_mul]
  simp_rw [hfact, ← Finset.mul_sum, ← Finset.sum_mul, h1]
  simp_rw [← Finset.mul_sum]
  change (2 * S) * (2 * S) = 4 * S ^ 2
  ring

private lemma radExp_pow4_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hs : G.IsSymm) (htr : G.trace = 0) :
    radExp (fun x => (quadForm G x) ^ 4) ≤ 15 * (radExp (fun x => (quadForm G x) ^ 2)) ^ 2 := by
  let A := hollow G
  let S := ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2
  have hS_eq : S = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := Fintype.sum_prod_type _
  have hE2 : radExp (fun x => (quadForm G x) ^ 2) = 2 * S := by
    rw [radExp_sq G hs htr]; congr 1
    rw [show S = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 from hS_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [A, hollow, h]
  rw [hE2]
  have hq4 : ∀ x, (quadForm G x) ^ 4 =
      ∑ p1 : Fin n × Fin n, ∑ p2 : Fin n × Fin n, ∑ p3 : Fin n × Fin n, ∑ p4 : Fin n × Fin n,
        (A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2) *
        ([p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2].map fun i => sign (x i)).prod := fun x => by
    rw [quadForm_eq_hollow G htr x]
    let f (p : Fin n × Fin n) : ℝ := A p.1 p.2 * (sign (x p.1) * sign (x p.2))
    change (∑ p : Fin n × Fin n, f p) ^ 4 = _
    calc (∑ p, f p) ^ 4
        = (∑ p1, f p1) * ((∑ p2, f p2) * ((∑ p3, f p3) * (∑ p4, f p4))) := by ring
      _ = ∑ p1, f p1 * ((∑ p2, f p2) * ((∑ p3, f p3) * (∑ p4, f p4))) := Finset.sum_mul _ _ _
      _ = ∑ p1, ∑ p2, f p1 * (f p2 * ((∑ p3, f p3) * (∑ p4, f p4))) :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ p1, ∑ p2, ∑ p3, f p1 * (f p2 * (f p3 * (∑ p4, f p4))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ p1, ∑ p2, ∑ p3, ∑ p4, f p1 * (f p2 * (f p3 * f p4)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              simp only [f, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  simp_rw [hq4, radExp_sum, radExp_mul_const]
  have hrad : ∀ p1 p2 p3 p4 : Fin n × Fin n,
      radExp (fun x => ([p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2].map fun i => sign (x i)).prod) =
      if even4 p1 p2 p3 p4 then (1 : ℝ) else 0 := fun p1 p2 p3 p4 => radExp_list _
  simp_rw [hrad]
  have hrew : (∑ p1 : Fin n × Fin n, ∑ p2 : Fin n × Fin n, ∑ p3 : Fin n × Fin n, ∑ p4 : Fin n × Fin n,
        A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 *
          (if even4 p1 p2 p3 p4 then (1 : ℝ) else 0)) =
      ∑ p1, ∑ p2, ∑ p3, ∑ p4,
        if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
        then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0 := by
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
      Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p4 _ => ?_
    by_cases h1 : p1.1 = p1.2
    · simp [A, hollow, h1]
    · by_cases h2 : p2.1 = p2.2
      · simp [A, hollow, h2]
      · by_cases h3 : p3.1 = p3.2
        · simp [A, hollow, h3]
        · by_cases h4 : p4.1 = p4.2
          · simp [A, hollow, h4]
          · by_cases he : even4 p1 p2 p3 p4 <;> simp [h1, h2, h3, h4, he]
  have hpair_sum := pair_diag_sum A (hollow_symm hs) (hollow_diag G)
  have hsplit : (∑ p1 : Fin n × Fin n, ∑ p2 : Fin n × Fin n, ∑ p3 : Fin n × Fin n, ∑ p4 : Fin n × Fin n,
        if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
        then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) ≤
      12 * S ^ 2 + 48 * (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
        then A a b * A b c * A c d * A d a else 0) := by
    let tp (q1 q2 q3 q4 : Fin n × Fin n) : ℝ :=
      if q1.1 ≠ q1.2 ∧ q2.1 ≠ q2.2 ∧ q3.1 ≠ q3.2 ∧ q4.1 ≠ q4.2 ∧ sameEdge q1 q2 ∧ sameEdge q3 q4
      then A q1.1 q1.2 * A q2.1 q2.2 * A q3.1 q3.2 * A q4.1 q4.2 else 0
    let tc (q1 q2 q3 q4 : Fin n × Fin n) : ℝ :=
      if q1.1 ≠ q1.2 ∧ q2.1 ≠ q2.2 ∧ q3.1 ≠ q3.2 ∧ q4.1 ≠ q4.2 ∧
         ¬ sameEdge q1 q2 ∧ ¬ sameEdge q1 q3 ∧ ¬ sameEdge q1 q4 ∧ even4 q1 q2 q3 q4 ∧
         hits q1.2 q2 ∧ ¬ hits q1.2 q3 ∧ ¬ hits q1.2 q4
      then A q1.1 q1.2 * A q2.1 q2.2 * A q3.1 q3.2 * A q4.1 q4.2 else 0
    have hsum_le : (∑ p1, ∑ p2, ∑ p3, ∑ p4,
        if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
        then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0) ≤
        ∑ p1, ∑ p2, ∑ p3, ∑ p4,
          (tp p1 p2 p3 p4 + tp p1 p3 p2 p4 + tp p1 p4 p3 p2 +
           tc p1 p2 p3 p4 + tc p1 p3 p2 p4 + tc p1 p4 p3 p2) :=
      Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ =>
      Finset.sum_le_sum fun p3 _ => Finset.sum_le_sum fun p4 _ =>
        even4_pointwise_le A (hollow_symm hs) p1 p2 p3 p4
    rw [sum4_add, sum4_add, sum4_add, sum4_add, sum4_add] at hsum_le
    rw [sum4_swap23 tp, sum4_perm24 tp, sum4_swap23 tc, sum4_perm24 tc] at hsum_le
    have hc1 : (∑ p1, ∑ p2, ∑ p3, ∑ p4, tc p1 p2 p3 p4) =
        16 * ∑ a, ∑ b, ∑ c, ∑ d, if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
          then A a b * A b c * A c d * A d a else 0 :=
      cycle_subcase_sum A (hollow_symm hs) (hollow_diag G)
    have hps : (∑ p1, ∑ p2, ∑ p3, ∑ p4, tp p1 p2 p3 p4) = 4 * S ^ 2 := hpair_sum
    linarith [hsum_le, hps, hc1]
  have htr4 := trace_A4_le_S2 A (hollow_symm hs) (hollow_diag G)
  rw [← hS_eq] at htr4
  calc ∑ p1, ∑ p2, ∑ p3, ∑ p4, A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 *
          (if even4 p1 p2 p3 p4 then (1 : ℝ) else 0)
      = ∑ p1, ∑ p2, ∑ p3, ∑ p4,
          if p1.1 ≠ p1.2 ∧ p2.1 ≠ p2.2 ∧ p3.1 ≠ p3.2 ∧ p4.1 ≠ p4.2 ∧ even4 p1 p2 p3 p4
          then A p1.1 p1.2 * A p2.1 p2.2 * A p3.1 p3.2 * A p4.1 p4.2 else 0 := hrew
    _ ≤ 12 * S ^ 2 + 48 * (∑ a, ∑ b, ∑ c, ∑ d,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
          then A a b * A b c * A c d * A d a else 0) := hsplit
    _ ≤ 12 * S ^ 2 + 48 * S ^ 2 := by linarith
    _ = 15 * (2 * S) ^ 2 := by ring

private lemma prob_pos_ge {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hmean : radExp f = 0)
    (hm2_pos : 0 < radExp (fun x => (f x) ^ 2))
    (h4 : radExp (fun x => (f x) ^ 4) ≤ 15 * (radExp (fun x => (f x) ^ 2)) ^ 2) :
    (1 : ℝ) / 60 ≤ radProb (fun x => 0 < f x) := by
  let m1 := radExp (fun x => |f x|)
  let m2 := radExp (fun x => (f x) ^ 2)
  let m3 := radExp (fun x => |f x| ^ 3)
  let m4 := radExp (fun x => (f x) ^ 4)
  have hcs1 : m2 ^ 2 ≤ m1 * m3 := by
    have h := radExp_cauchy_schwarz (fun x => Real.sqrt |f x|) (fun x => |f x| * Real.sqrt |f x|)
    have heq1 : (fun x => Real.sqrt |f x| * (|f x| * Real.sqrt |f x|)) = fun x => (f x) ^ 2 := by
      funext x; rw [show Real.sqrt |f x| * (|f x| * Real.sqrt |f x|) = |f x| * (Real.sqrt |f x| * Real.sqrt |f x|) by ring,
        Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have heq2 : (fun x => (Real.sqrt |f x|) ^ 2) = fun x => |f x| := by
      funext x; exact Real.sq_sqrt (abs_nonneg _)
    have heq3 : (fun x => (|f x| * Real.sqrt |f x|) ^ 2) = fun x => |f x| ^ 3 := by
      funext x; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rwa [heq1, heq2, heq3] at h
  have hcs2 : m3 ^ 2 ≤ m2 * m4 := by
    have h := radExp_cauchy_schwarz (fun x => |f x|) (fun x => (f x) ^ 2)
    have heq1 : (fun x => |f x| * (f x) ^ 2) = fun x => |f x| ^ 3 := by
      funext x; rw [← sq_abs (f x)]; ring
    have heq2 : (fun x => |f x| ^ 2) = fun x => (f x) ^ 2 := by funext x; exact sq_abs _
    have heq3 : (fun x => ((f x) ^ 2) ^ 2) = fun x => (f x) ^ 4 := by funext x; ring
    rwa [heq1, heq2, heq3] at h
  have hm1_nn : 0 ≤ m1 := radExp_nonneg fun x => abs_nonneg _
  have hm3_nn : 0 ≤ m3 := radExp_nonneg fun x => pow_nonneg (abs_nonneg _) 3
  have hm4_nn : 0 ≤ m4 := radExp_nonneg fun x => by positivity
  have hm2_cube : m2 ^ 3 ≤ m1 ^ 2 * m4 := by
    have hmul : m2 ^ 4 ≤ m1 ^ 2 * m2 * m4 := by
      calc m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
        _ ≤ (m1 * m3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = m1 ^ 2 * m3 ^ 2 := by ring
        _ ≤ m1 ^ 2 * (m2 * m4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = m1 ^ 2 * m2 * m4 := by ring
    nlinarith
  have hm2_le : m2 ≤ 15 * m1 ^ 2 := by
    have : m2 ^ 3 ≤ (15 * m1 ^ 2) * m2 ^ 2 := by linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg m1)]
    nlinarith [sq_pos_of_pos hm2_pos]
  have hpos_eq : radExp (fun x => max (f x) 0) = m1 / 2 := by
    have h1 : ∀ x, 2 * max (f x) 0 = |f x| + f x := fun x => by
      by_cases h : 0 ≤ f x
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · push Not at h; rw [max_eq_right h.le, abs_of_neg h]; ring
    have := congrArg radExp (funext h1)
    rw [radExp_mul_const, radExp_add, hmean, add_zero] at this
    linarith
  have hcs3 : (radExp (fun x => max (f x) 0)) ^ 2 ≤ radProb (fun x => 0 < f x) * m2 := by
    classical
    have h := radExp_cauchy_schwarz (fun x => if 0 < f x then (1 : ℝ) else 0) (fun x => max (f x) 0)
    have heq1 : (fun x => (if 0 < f x then (1 : ℝ) else 0) * max (f x) 0) = fun x => max (f x) 0 := by
      funext x; by_cases hx : 0 < f x
      · simp [hx]
      · push Not at hx; simp [not_lt.mpr hx, max_eq_right hx]
    have heq2 : radExp (fun x => (if 0 < f x then (1 : ℝ) else 0) ^ 2) = radProb (fun x => 0 < f x) := by
      unfold radExp radProb
      congr 1
      have : (∑ x : Fin n → Bool, (if 0 < f x then (1 : ℝ) else 0) ^ 2) =
          ∑ x : Fin n → Bool, (if 0 < f x then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x _ => by split_ifs <;> norm_num
      rw [this, Finset.sum_boole]
    have hle3 : radExp (fun x => (max (f x) 0) ^ 2) ≤ m2 :=
      radExp_mono fun x => by
        by_cases hx : 0 ≤ f x
        · rw [max_eq_left hx]
        · push Not at hx; rw [max_eq_right hx.le]; norm_num; exact sq_nonneg (f x)
    rw [heq1, heq2] at h
    exact h.trans (mul_le_mul_of_nonneg_left hle3 (div_nonneg (Nat.cast_nonneg _) (by positivity)))
  have hchain : m2 / 60 ≤ radProb (fun x => 0 < f x) * m2 := by
    have : (m1 / 2) ^ 2 = m1 ^ 2 / 4 := by ring
    rw [hpos_eq, this] at hcs3; linarith
  nlinarith

end MO224341C2

theorem OMA.solution : type_of% @OMA.S_mo_224341_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n G hs htr
    have hE2 := MO224341C2.radExp_sq G hs htr
    have h4 := MO224341C2.radExp_pow4_le G hs htr
    have hmean := MO224341C2.radExp_quadForm_eq_zero G htr
    have hge_case : (1 : ℝ) / 60 ≤ OMA.S_mo_224341_c2.radProb (fun x => 0 ≤ OMA.S_mo_224341_c2.quadForm G x) := by
      by_cases hnz : ∃ i j : Fin n, i ≠ j ∧ G i j ≠ 0
      · rcases hnz with ⟨i0, j0, hij, hne⟩
        have hSpos : 0 < ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0 := by
          have h1 : (G i0 j0) ^ 2 ≤ ∑ j : Fin n, if i0 ≠ j then (G i0 j) ^ 2 else 0 := by
            have := Finset.single_le_sum (f := fun j : Fin n => if i0 ≠ j then (G i0 j) ^ 2 else 0)
              (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j0)
            simpa [hij] using this
          have h2 : ∑ j : Fin n, (if i0 ≠ j then (G i0 j) ^ 2 else 0) ≤
              ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0 :=
            Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0)
              (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i0)
          linarith [sq_pos_of_ne_zero hne]
        have hm2_pos : 0 < OMA.S_mo_224341_c2.radExp (fun x => (OMA.S_mo_224341_c2.quadForm G x) ^ 2) := by
          linarith
        have hpos := MO224341C2.prob_pos_ge (OMA.S_mo_224341_c2.quadForm G) hmean hm2_pos h4
        refine hpos.trans ?_
        classical
        unfold OMA.S_mo_224341_c2.radProb
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hx).2⟩))
          (by positivity)
      · push Not at hnz
        have hz : ∀ x, OMA.S_mo_224341_c2.quadForm G x = 0 := fun x => by
          rw [MO224341C2.quadForm_eq_hollow G htr x]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h : p.1 = p.2
          · simp [MO224341C2.hollow, h]
          · simp [MO224341C2.hollow, h, hnz p.1 p.2 h]
        have hp1 : OMA.S_mo_224341_c2.radProb (fun x => 0 ≤ OMA.S_mo_224341_c2.quadForm G x) = 1 := by
          classical
          unfold OMA.S_mo_224341_c2.radProb
          have : (Finset.univ.filter fun x : Fin n → Bool => 0 ≤ OMA.S_mo_224341_c2.quadForm G x) = Finset.univ := by
            ext x; simp [hz x]
          rw [this, MO224341C2.card_rad]; push_cast; field_simp
        rw [hp1]; norm_num
    refine ⟨hE2, h4, hge_case, ?_, ?_⟩
    · rintro ⟨i0, j0, hij, hne⟩
      have hSpos : 0 < ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0 := by
        have h1 : (G i0 j0) ^ 2 ≤ ∑ j : Fin n, if i0 ≠ j then (G i0 j) ^ 2 else 0 := by
          have := Finset.single_le_sum (f := fun j : Fin n => if i0 ≠ j then (G i0 j) ^ 2 else 0)
            (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j0)
          simpa [hij] using this
        have h2 : ∑ j : Fin n, (if i0 ≠ j then (G i0 j) ^ 2 else 0) ≤
            ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0 :=
          Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0)
            (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i0)
        linarith [sq_pos_of_ne_zero hne]
      have hm2_pos : 0 < OMA.S_mo_224341_c2.radExp (fun x => (OMA.S_mo_224341_c2.quadForm G x) ^ 2) := by
        linarith
      have hp_pos := MO224341C2.prob_pos_ge (OMA.S_mo_224341_c2.quadForm G) hmean hm2_pos h4
      have hp_neg : (1 : ℝ) / 60 ≤ OMA.S_mo_224341_c2.radProb (fun x => OMA.S_mo_224341_c2.quadForm G x < 0) := by
        have hneg_mean : OMA.S_mo_224341_c2.radExp (fun x => -OMA.S_mo_224341_c2.quadForm G x) = 0 := by
          have := MO224341C2.radExp_mul_const (-1 : ℝ) (OMA.S_mo_224341_c2.quadForm G)
          rw [hmean, mul_zero] at this; simpa using this
        have hneg_sq : (fun x => (-OMA.S_mo_224341_c2.quadForm G x) ^ 2) =
            fun x => (OMA.S_mo_224341_c2.quadForm G x) ^ 2 := by funext x; ring
        have hneg_4 : (fun x => (-OMA.S_mo_224341_c2.quadForm G x) ^ 4) =
            fun x => (OMA.S_mo_224341_c2.quadForm G x) ^ 4 := by funext x; ring
        have hres := MO224341C2.prob_pos_ge (fun x => -OMA.S_mo_224341_c2.quadForm G x) hneg_mean
          (by rwa [hneg_sq]) (by rwa [hneg_sq, hneg_4])
        have heq_p : OMA.S_mo_224341_c2.radProb (fun x => 0 < -OMA.S_mo_224341_c2.quadForm G x) =
            OMA.S_mo_224341_c2.radProb (fun x => OMA.S_mo_224341_c2.quadForm G x < 0) := by
          classical
          unfold OMA.S_mo_224341_c2.radProb
          congr 1; congr 1
          exact congrArg Finset.card (Finset.filter_congr fun x _ => neg_pos)
        rwa [heq_p] at hres
      have hcomp : OMA.S_mo_224341_c2.radProb (fun x => 0 ≤ OMA.S_mo_224341_c2.quadForm G x) +
          OMA.S_mo_224341_c2.radProb (fun x => OMA.S_mo_224341_c2.quadForm G x < 0) = 1 := by
        classical
        unfold OMA.S_mo_224341_c2.radProb
        rw [← add_div]
        have hcard : (Finset.univ.filter fun x : Fin n → Bool => 0 ≤ OMA.S_mo_224341_c2.quadForm G x).card +
            (Finset.univ.filter fun x : Fin n → Bool => OMA.S_mo_224341_c2.quadForm G x < 0).card = 2 ^ n := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
            (p := fun x => 0 ≤ OMA.S_mo_224341_c2.quadForm G x)
          simp only [not_le, MO224341C2.card_rad] at this; exact this
        have hcR : ((Finset.univ.filter fun x : Fin n → Bool => 0 ≤ OMA.S_mo_224341_c2.quadForm G x).card : ℝ) +
            ((Finset.univ.filter fun x : Fin n → Bool => OMA.S_mo_224341_c2.quadForm G x < 0).card : ℝ) = (2 : ℝ) ^ n := by
          exact_mod_cast hcard
        rw [hcR, div_self (by positivity)]
      exact ⟨hp_pos, hp_neg, by linarith⟩
    · intro hzoff
      have hz : ∀ x, OMA.S_mo_224341_c2.quadForm G x = 0 := fun x => by
        rw [MO224341C2.quadForm_eq_hollow G htr x]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases h : p.1 = p.2
        · simp [MO224341C2.hollow, h]
        · simp [MO224341C2.hollow, h, hzoff p.1 p.2 h]
      classical
      unfold OMA.S_mo_224341_c2.radProb
      have : (Finset.univ.filter fun x : Fin n → Bool => 0 ≤ OMA.S_mo_224341_c2.quadForm G x) = Finset.univ := by
        ext x; simp [hz x]
      rw [this, MO224341C2.card_rad]; push_cast; field_simp
  · intro a b
    have hf : ∀ v : Bool × Bool, OMA.S_mo_224341_c2.form a b v = if v.1 = v.2 then 2 * b else -2 * b := by
      rintro ⟨v1, v2⟩; cases v1 <;> cases v2 <;> norm_num [OMA.S_mo_224341_c2.form, OMA.S_mo_224341_c2.sign] <;> ring
    have huniv : (Finset.univ : Finset (Bool × Bool)) = {(true, true), (false, false), (true, false), (false, true)} := by
      decide
    constructor
    · unfold OMA.S_mo_224341_c2.count
      by_cases hb : 0 ≤ b
      · have hsub : ({(true, true), (false, false)} : Finset (Bool × Bool)) ⊆
            Finset.univ.filter (fun v : Bool × Bool => 0 ≤ OMA.S_mo_224341_c2.form a b v) := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf]; dsimp; linarith⟩
        calc 2 = ({(true, true), (false, false)} : Finset (Bool × Bool)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
      · push Not at hb
        have hsub : ({(true, false), (false, true)} : Finset (Bool × Bool)) ⊆
            Finset.univ.filter (fun v : Bool × Bool => 0 ≤ OMA.S_mo_224341_c2.form a b v) := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf]; dsimp; linarith⟩
        calc 2 = ({(true, false), (false, true)} : Finset (Bool × Bool)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
    · intro hbnz
      unfold OMA.S_mo_224341_c2.count
      rcases lt_or_gt_of_ne hbnz with hneg | hpos
      · have heq : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ OMA.S_mo_224341_c2.form a b v) =
            {(true, false), (false, true)} := by
          ext ⟨v1, v2⟩; cases v1 <;> cases v2 <;> simp [hf] <;> linarith
        rw [heq]; decide
      · have heq : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ OMA.S_mo_224341_c2.form a b v) =
            {(true, true), (false, false)} := by
          ext ⟨v1, v2⟩; cases v1 <;> cases v2 <;> simp [hf] <;> linarith
        rw [heq]; decide
