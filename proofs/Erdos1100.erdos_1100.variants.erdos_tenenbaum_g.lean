import FormalConjectures.ErdosProblems.«1100»

section
open Finset Erdos1100 Real
open scoped ArithmeticFunction.omega

private def sp (P : Finset ℕ) := {T ∈ P.powerset | 3 * #T ≤ #P}

private lemma spb (P : Finset ℕ) : (#(sp P) : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ #P := by
  let D := (2 : ℝ) ^ ((2 : ℝ) / 3)
  have hD : 0 < D := rpow_pos_of_pos (by norm_num) _
  rw [div_pow, le_div_iff₀ (pow_pos hD _)]; change _ * D ^ #P ≤ _
  have ht (T : Finset ℕ) (hT : T ∈ sp P) : D ^ #P ≤ (2 : ℝ) ^ (#P - #T) := by
    obtain ⟨hsub, hsize⟩ := mem_filter.1 hT; have hle := card_le_card (mem_powerset.1 hsub)
    dsimp [D]; rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← rpow_natCast (2 : ℝ) (#P - #T)]
    apply rpow_le_rpow_of_exponent_le (by norm_num); rw [Nat.cast_sub hle]
    have : (3 : ℝ) * #T ≤ #P := by exact_mod_cast hsize
    linarith
  calc _ = ∑ _ ∈ sp P, D ^ #P := by simp
    _ ≤ ∑ T ∈ sp P, (2 : ℝ) ^ (#P - #T) := sum_le_sum ht
    _ ≤ ∑ T ∈ P.powerset, (2 : ℝ) ^ (#P - #T) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = 3 ^ #P := by simpa [show (1 : ℝ) + 2 = 3 by norm_num] using sum_pow_mul_eq_add_pow (1 : ℝ) 2 P

private lemma cp {n : ℕ} (hsq : Squarefree n) : tauPerp n ≤ 3 * #(sp n.primeFactors) := by
  classical
  have hn : n ≠ 0 := hsq.ne_zero
  have hf : (Set.ofPred (· ∣ n)).Finite := (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have hcard : #hf.toFinset = #n.divisors := by congr 1; ext; simp [hn]
  let d := Nat.nth (· ∣ n); let I := Fin (#n.divisors - 1); let a (i : I) := d i.1; let b (i : I) := d (i.1 + 1)
  have hidx (i : I) : i.1 + 1 < #hf.toFinset := by have := i.2; omega
  have haD (i : I) : a i ∣ n := Nat.nth_mem_of_lt_card hf (by have := hidx i; omega)
  have hbD (i : I) : b i ∣ n := Nat.nth_mem_of_lt_card hf (hidx i)
  have haM : StrictMono a := fun i j hij => Nat.nth_lt_nth_of_lt_card hf hij (by have := hidx j; omega)
  have hbM : StrictMono b := fun i j hij => Nat.nth_lt_nth_of_lt_card hf (Nat.add_lt_add_right hij 1) (hidx j)
  have habM : StrictMono fun i => a i * b i := fun _ _ hij => Nat.mul_lt_mul_of_lt_of_lt (haM hij) (hbM hij)
  let S := univ.filter fun i : I => (a i).Coprime (b i)
  let A (i : I) := (a i).primeFactors; let B (i : I) := (b i).primeFactors; let P := n.primeFactors; let C (i : I) := P \ (A i ∪ B i)
  have hA (i : I) : A i ⊆ P := Nat.primeFactors_mono (haD i) hn; have hB (i : I) : B i ⊆ P := Nat.primeFactors_mono (hbD i) hn
  have hU (i : I) : A i ∪ B i ⊆ P := union_subset (hA i) (hB i)
  have pA (i : I) : ∏ p ∈ A i, p = a i := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (haD i))
  have pB (i : I) : ∏ p ∈ B i, p = b i := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (hbD i))
  have hdis (i : I) (hi : i ∈ S) : Disjoint (A i) (B i) := (show (a i).Coprime (b i) from (mem_filter.1 hi).2).disjoint_primeFactors
  let pt (f : I → Finset ℕ) := {i ∈ S | f i ∈ sp P}
  have hbd (f : I → Finset ℕ) (hf : (S : Set I).InjOn f) : #(pt f) ≤ #(sp P) :=
    card_le_card_of_injOn f (fun _ hi => (mem_filter.1 hi).2) (hf.mono fun _ hi => (mem_filter.1 hi).1)
  have hsub : S ⊆ pt A ∪ pt B ∪ pt C := fun i hi => by
    have := card_union_of_disjoint (hdis i hi); have : #(C i) = #P - #(A i ∪ B i) := card_sdiff_of_subset (hU i)
    have := card_le_card (hU i)
    rcases (by omega : 3 * #(A i) ≤ #P ∨ 3 * #(B i) ≤ #P ∨ 3 * #(C i) ≤ #P) with h | h | h <;>
      simp [pt, sp, hi, hA i, hB i, show C i ⊆ P from sdiff_subset, h]
  have h1 := hbd A fun i _ j _ e => haM.injective (by rw [← pA i, ← pA j, e])
  have h2 := hbd B fun i _ j _ e => hbM.injective (by rw [← pB i, ← pB j, e])
  have h3 := hbd C fun i hi j hj e => habM.injective (by
    have eu : A i ∪ B i = A j ∪ B j := by simpa only [C, Finset.sdiff_sdiff_eq_self (hU i), Finset.sdiff_sdiff_eq_self (hU j)] using congrArg (P \ ·) e
    change a i * b i = a j * b j; rw [← pA i, ← pB i, ← pA j, ← pB j, ← prod_union (hdis i hi), ← prod_union (hdis j hj), eu])
  have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  change #S ≤ 3 * #(sp P); omega

theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.erdos_tenenbaum_g := fun k => by
  let bd := 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k
  have hpos : 0 ≤ bd := by dsimp [bd]; positivity
  refine (Nat.cast_le.2 (csSup_le' ?_ : g k ≤ ⌊bd⌋₊)).trans (Nat.floor_le hpos)
  rintro _ ⟨n, hsq, hk, rfl⟩; apply Nat.le_floor
  have hω : ω n = #n.primeFactors := by rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
  exact (show (tauPerp n : ℝ) ≤ 3 * #(sp n.primeFactors) by exact_mod_cast cp hsq).trans
    (by dsimp [bd]; rw [← hk, hω]; exact mul_le_mul_of_nonneg_left (spb _) (by norm_num))

end
