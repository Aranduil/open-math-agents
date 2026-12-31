import OMAStatements.S_mo_320145_c2

open scoped BigOperators
open Polynomial

private theorem oma_upper (n : ℕ) :
    ∃ P : ℤ[X], P.natDegree = n ∧
      ∃ S : Finset ℤ, S.card = n + 1 ∧
        ∀ x ∈ S, 0 ≤ P.eval x ∧
          P.eval x ≤ ((Nat.factorial (n / 2) * Nat.factorial (n - n / 2) : ℕ) : ℤ) := by
  let k := n / 2
  let l := n - k
  have hk : k ≤ n := Nat.div_le_self ..
  have hkl : k + l = n := Nat.add_sub_of_le hk
  let A : ℤ[X] := ∏ i ∈ Finset.range k, (X - C ((k : ℤ) - 1 - i))
  let B : ℤ[X] := ∏ i ∈ Finset.range l, (C ((k : ℤ) + 1 + i) - X)
  have hdeg (m : ℕ) (f : ℕ → ℤ[X]) (hf : ∀ i, (f i).natDegree = 1) :
      (∏ i ∈ Finset.range m, f i).natDegree = m ∧ (∏ i ∈ Finset.range m, f i) ≠ 0 := by
    have hz : ∀ i, f i ≠ 0 := fun i h => by
      have hi := hf i
      rw [h, natDegree_zero] at hi
      omega
    constructor
    · rw [natDegree_prod (Finset.range m) f (fun i _ => hz i)]
      simp [hf]
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hz i)
  have ⟨hA, hA0⟩ := hdeg k (fun i => X - C ((k : ℤ) - 1 - i)) (fun _ => natDegree_X_sub_C _)
  have ⟨hB, hB0⟩ := hdeg l (fun i => C ((k : ℤ) + 1 + i) - X) (fun i => by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C])
  refine ⟨A * B, by rw [natDegree_mul hA0 hB0, hA, hB, hkl],
    Finset.Icc 0 (n : ℤ), by simp, ?_⟩
  intro x hx
  have ⟨hx0, hxn⟩ := Finset.mem_Icc.mp hx
  have hev (m : ℕ) : (∏ i ∈ Finset.range m, ((i : ℤ) + 1)) =
      (Nat.factorial m : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  have heval : (A * B).eval x = if x = (k : ℤ) then
      ((Nat.factorial k * Nat.factorial l : ℕ) : ℤ) else 0 := by
    simp only [A, B, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
    split_ifs with hxk
    · subst x
      rw [Nat.cast_mul, ← hev, ← hev]
      congr 1 <;> apply Finset.prod_congr rfl <;> intros <;> ring
    · rcases lt_or_gt_of_ne hxk with h | h
      · let i := ((k : ℤ) - 1 - x).toNat
        have hi : (i : ℤ) = (k : ℤ) - 1 - x := Int.toNat_of_nonneg (by omega)
        have hz : (∏ j ∈ Finset.range k, (x - ((k : ℤ) - 1 - j))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (show i < k by omega))
            (show x - ((k : ℤ) - 1 - i) = 0 by omega)
        rw [hz, zero_mul]
      · let i := (x - (k : ℤ) - 1).toNat
        have hi : (i : ℤ) = x - (k : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        have hz : (∏ j ∈ Finset.range l, ((k : ℤ) + 1 + j - x)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (show i < l by omega))
            (show (k : ℤ) + 1 + i - x = 0 by omega)
        rw [hz, mul_zero]
  rw [heval]
  split <;> constructor <;> first | apply le_rfl | positivity

private theorem oma_bound (n : ℕ) (D : ℚ) (x : Fin (n + 1) → ℤ)
    (hx : StrictMono x) (P : ℚ[X]) (hP : P.natDegree ≤ n)
    (hv : ∀ i, |P.eval (x i : ℚ)| ≤ D) :
    (n.factorial : ℚ) * |P.coeff n| ≤ 2 ^ n * D := by
  induction n generalizing P with
  | zero =>
    have h := hv 0
    conv at h => lhs; arg 1; rw [eq_C_of_natDegree_le_zero hP]
    simpa using h
  | succ n ih =>
    let a := P.coeff (n + 1)
    let M := Lagrange.nodal Finset.univ (fun i : Fin n => (x i.succ.castSucc : ℚ))
    let R (b : ℚ) := P - C a * (M * (X - C b))
    have hm : M.natDegree = n := by simp [M]
    have hc : M.coeff n = 1 := by
      rw [← hm]
      exact Lagrange.nodal_monic
    have hr (b : ℚ) : (R b).natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      by_cases h : j = n + 1
      · subst j
        have hz : M.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [R, coeff_mul_X_sub_C, hc, hz, a]
      · have hdeg : (C a * (M * (X - C b))).natDegree ≤ n + 1 := by
          calc
            _ ≤ (C a).natDegree + (M * (X - C b)).natDegree := natDegree_mul_le
            _ ≤ n + 1 := by
              rw [natDegree_C, zero_add]
              have ht := natDegree_mul_le (p := M) (q := X - C b)
              rwa [hm, natDegree_X_sub_C] at ht
        dsimp only [R]
        rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), sub_self]
    have he (b : ℚ) (i : Fin (n + 2))
        (hi : (x i : ℚ) = b ∨ ∃ j : Fin n, i = j.succ.castSucc) :
        (R b).eval (x i : ℚ) = P.eval (x i : ℚ) := by
      rcases hi with hi | ⟨j, rfl⟩
      · simp [R, hi]
      · have hz : M.eval (x j.succ.castSucc : ℚ) = 0 :=
          Lagrange.eval_nodal_at_node (v := fun i : Fin n => (x i.succ.castSucc : ℚ))
            (Finset.mem_univ j)
        simp only [R, eval_sub, eval_mul, hz, zero_mul, mul_zero, sub_zero]
    let u : ℚ := (x 0 : ℚ)
    let v : ℚ := (x (Fin.last (n + 1)) : ℚ)
    have hl := ih (fun i => x i.castSucc) (fun _ _ h => hx h) (R u) (hr u) (by
      intro i
      rw [he u i.castSucc]
      · exact hv _
      · refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i)
    have hh := ih (fun i => x i.succ) (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h)) (R v) (hr v) (by
      intro i
      rw [he v i.succ]
      · exact hv _
      · refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, ?_⟩) i
        exact Fin.castSucc_succ j)
    have hmono : Monotone (fun i : Fin (n + 2) => x i - (i.val : ℤ)) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hi := Fin.strictMono_iff_lt_succ.mp hx i
      change x i.castSucc - (i.val : ℤ) ≤ x i.succ - ((i.val + 1 : ℕ) : ℤ)
      omega
    have hgap : (n + 1 : ℚ) ≤ v - u := by
      have h := hmono (Fin.zero_le (Fin.last (n + 1)))
      change x 0 - 0 ≤ x (Fin.last (n + 1)) - ((n + 1 : ℕ) : ℤ) at h
      have hz : ((n + 1 : ℕ) : ℤ) ≤ x (Fin.last (n + 1)) - x 0 := by omega
      rw [← Nat.cast_succ]
      change ((n + 1 : ℕ) : ℚ) ≤ (x (Fin.last (n + 1)) : ℚ) - (x 0 : ℚ)
      exact_mod_cast hz
    have hp : R v - R u = C (a * (v - u)) * M := by
      simp only [R, map_mul, map_sub]
      ring
    have hs : (R v).coeff n - (R u).coeff n = a * (v - u) := by
      simpa only [coeff_sub, coeff_C_mul, hc, mul_one] using
        congrArg (fun F : ℚ[X] => F.coeff n) hp
    have hg : 0 ≤ v - u := le_trans (by positivity) hgap
    have ht : |a| * (n + 1 : ℚ) ≤ |(R v).coeff n| + |(R u).coeff n| := calc
      _ ≤ |a| * (v - u) := mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
      _ = |(R v).coeff n - (R u).coeff n| := by rw [hs, abs_mul, abs_of_nonneg hg]
      _ ≤ _ := abs_sub _ _
    have ht' := mul_le_mul_of_nonneg_left ht (show (0 : ℚ) ≤ n.factorial by positivity)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    change (n + 1) * (n.factorial : ℚ) * |a| ≤ 2 ^ n * 2 * D
    linarith only [ht', hl, hh]

theorem OMA.solution : type_of% @OMA.S_mo_320145_c2.main := by
  intro n hn
  refine ⟨?_, oma_upper n⟩
  intro d P hP ⟨S, hS, hval⟩
  classical
  let e : Fin (n + 1) ≃o S := S.orderIsoOfFin hS
  let x (i : Fin (n + 1)) : ℤ := (e i : ℤ)
  have hx : StrictMono x := fun i j hij => e.strictMono hij
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let Q := P.map f - C ((d : ℚ) / 2)
  have hmap : (P.map f).natDegree = n := by
    rw [natDegree_map_eq_of_injective (show Function.Injective f from Int.cast_injective), hP]
  have hQ : Q.natDegree ≤ n := by
    have hC : (C ((d : ℚ) / 2)).natDegree ≤ n := (natDegree_C _).le.trans (Nat.zero_le n)
    simpa only [max_self] using natDegree_sub_le_of_le hmap.le hC
  have hc : Q.coeff n = (P.coeff n : ℚ) := by
    simp [Q, f, coeff_C, show n ≠ 0 by omega]
  have hlead : (1 : ℚ) ≤ |Q.coeff n| := by
    have hnz : P.coeff n ≠ 0 := by
      rw [← hP, coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro h
      simp [h] at hP
      omega
    rw [hc]
    have hz : 0 < |P.coeff n| := abs_pos.mpr hnz
    exact_mod_cast (show (1 : ℤ) ≤ |P.coeff n| by omega)
  have hb := oma_bound n ((d : ℚ) / 2) x hx Q hQ (by
    intro i
    have hi := hval (x i) (e i).property
    have he : Q.eval (x i : ℚ) = ((P.eval (x i) : ℤ) : ℚ) - (d : ℚ) / 2 := by
      simp only [Q, eval_sub, eval_C]
      exact congrArg (fun y : ℚ => y - (d : ℚ) / 2) (eval_map_apply f (x i))
    rw [he, abs_le]
    have h0 : (0 : ℚ) ≤ ((P.eval (x i) : ℤ) : ℚ) := by exact_mod_cast hi.1
    have hd : ((P.eval (x i) : ℤ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hi.2
    constructor <;> linarith)
  have hd := (mul_le_mul_of_nonneg_left hlead (show (0 : ℚ) ≤ n.factorial by positivity)).trans hb
  rw [mul_one, show n = n - 1 + 1 by omega] at hd
  have hp : (2 : ℚ) ^ (n - 1 + 1) * ((d : ℚ) / 2) = 2 ^ (n - 1) * d := by
    rw [pow_succ]
    ring
  rw [hp, show n - 1 + 1 = n by omega] at hd
  exact_mod_cast hd
