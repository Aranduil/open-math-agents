import OMAStatements.S_co_context_free_period_growth

-- Reduction co-context-free-period-growth.R1 of How large can finite orders get in a co-context-free group?
-- Credit: @thatoneguy006
-- Source: Bishop, Bodart, Issini and Perego, arXiv:2601.13058, §2 and Conjecture (a).
-- Thanks to @vmancier for the statement, @Harry-Jing for the cyclic cover idea
-- and @SirMacke for the shared doubling-chain obstruction to unrestricted pumping.

namespace OMA.R_co_context_free_period_growth_R1

open OMA.S_co_context_free_period_growth

/-- Conjectural compression for one fixed co-word language. On repetitions
of w, beyond a free threshold, cover the accepted exponents by linearly
many unary grammars with linearly many variables apiece. Each dependency
cycle must visit the initial variable. This is a stronger sufficient
condition than the required bound on the whole order. In particular it
also aims to control each prime power separately. The usual quadratic
intersection construction alone does not give this structure. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (gen : Fin k → G),
    Subgroup.closure (Set.range gen) = ⊤ →
    Language.IsContextFree ({w | eval gen w ≠ 1} : Language (Fin k ⊕ Fin k)) →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : List (Fin k ⊕ Fin k),
      ∃ (t T : ℕ) (F : Fin t → ContextFreeGrammar Unit),
        (t : ℝ) ≤ A * ((w.length : ℝ) + 1) ∧
        (∀ i, Finite (F i).NT ∧
          (Nat.card (F i).NT : ℝ) ≤ A * ((w.length : ℝ) + 1) ∧
          ∃ rank : (F i).NT → ℕ, ∀ r ∈ (F i).rules, r.output.length ≤ 2 ∧
            ∀ v : (F i).NT, Symbol.nonterminal v ∈ r.output →
              v = (F i).initial ∨ rank v < rank r.input) ∧
        ∀ j ≥ T, eval gen (List.replicate j w).flatten ≠ 1 ↔
          ∃ i, List.replicate j () ∈ (F i).language

/-- A unary grammar with a single distinguished variable meeting all
cycles has a small eventual forward shift. A candidate proof looks for
a shortest positive terminal context on a return to the initial variable.
In the absence of positive returns, the language should be finite. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ F : ContextFreeGrammar Unit, Finite F.NT →
    (∃ rank : F.NT → ℕ, ∀ r ∈ F.rules, r.output.length ≤ 2 ∧
      ∀ v : F.NT, Symbol.nonterminal v ∈ r.output →
        v = F.initial ∨ rank v < rank r.input) →
    ∃ p N : ℕ, 0 < p ∧ (p : ℝ) ≤ Real.exp (B * (Nat.card F.NT : ℝ)) ∧
      ∀ j ≥ N, List.replicate j () ∈ F.language →
        List.replicate (j + p) () ∈ F.language

lemma eval_repeats {G : Type} [Group G] {k : ℕ} (gen : Fin k → G)
    (w : List (Fin k ⊕ Fin k)) (j : ℕ) :
    eval gen (List.replicate j w).flatten = (eval gen w) ^ j := by
  induction j with
  | zero => simp [eval]
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, pow_succ']
    simp only [eval, List.map_append, List.prod_append] at ih ⊢
    rw [ih]

lemma shift_multiple {L : ℕ → Prop} {N p P j : ℕ}
    (hs : ∀ a ≥ N, L a → L (a + p)) (hd : p ∣ P)
    (hj : N ≤ j) (h : L j) : L (j + P) := by
  obtain ⟨q, rfl⟩ := hd
  induction q with
  | zero => simpa using h
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact hs _ (by omega) ih

-- Shift forward into a sufficiently late multiple of the order.
-- This only needs one implication in the eventual period property.
lemma order_dvd_shift {G : Type} [Group G] (x : G) (hx : orderOf x ≠ 0)
    (N p : ℕ) (hs : ∀ j ≥ N, x ^ j ≠ 1 → x ^ (j + p) ≠ 1) :
    orderOf x ∣ p := by
  let j := (N + p) * orderOf x - p
  have hle : N + p ≤ (N + p) * orderOf x :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx)
  have hj : j + p = (N + p) * orderOf x := by unfold j; omega
  have hlast : x ^ (j + p) = 1 := by
    rw [hj, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hfirst : x ^ j = 1 := by
    by_contra hne
    exact hs j (by unfold j; omega) hne hlast
  rw [pow_add, hfirst, one_mul] at hlast
  exact orderOf_dvd_iff_pow_eq_one.mpr hlast

theorem main : H1 → H2 → type_of% @OMA.S_co_context_free_period_growth.main := by
  intro extract pump G inst k gen hgen hcf
  obtain ⟨A, hA, cover⟩ := extract G k gen hgen hcf
  obtain ⟨B, hB, shift⟩ := pump
  refine ⟨2 * B * A ^ 2, ?_⟩
  intro n w hw hx
  obtain ⟨t, T, F, ht, hF, hcover⟩ := cover w
  simp_rw [eval_repeats] at hcover
  choose p N hp hb hs using fun i => shift (F i) (hF i).1 (hF i).2.2
  let P := ∏ i, p i
  have hP : 0 < P := Finset.prod_pos fun i _ => hp i
  have hd : orderOf (eval gen w) ∣ P := by
    apply order_dvd_shift _ hx (T + ∑ i, N i)
    intro j hj hjx
    obtain ⟨i, hi⟩ := (hcover j (by omega)).mp hjx
    have hiN : N i ≤ ∑ l, N l :=
      Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine (hcover (j + P) (by omega)).mpr ⟨i, ?_⟩
    exact shift_multiple (L := fun a => List.replicate a () ∈ (F i).language)
      (hs i) (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (by omega) hi
  have hlen : A * ((w.length : ℝ) + 1) ≤ A * ((n : ℝ) + 1) := by
    exact mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast hw) le_rfl) hA
  calc
    (orderOf (eval gen w) : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.le_of_dvd hP hd
    _ ≤ ∏ _i : Fin t, Real.exp (B * (A * ((n : ℝ) + 1))) := by
      simp only [P, Nat.cast_prod]
      apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      intro i _
      exact (hb i).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((hF i).2.1.trans hlen) hB))
    _ = Real.exp ((t : ℝ) * (B * (A * ((n : ℝ) + 1)))) := by
      rw [← Real.exp_sum]
      simp
    _ ≤ Real.exp (2 * B * A ^ 2 * (n : ℝ) ^ 2 + 2 * B * A ^ 2) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ A * ((n : ℝ) + 1) * (B * (A * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (ht.trans hlen) (by positivity)
        _ = B * A ^ 2 * ((n : ℝ) + 1) ^ 2 := by ring
        _ ≤ B * A ^ 2 * (2 * ((n : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((n : ℝ) - 1)]) (by positivity)
        _ = _ := by ring

end OMA.R_co_context_free_period_growth_R1
