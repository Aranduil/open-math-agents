import OMAStatements.S_mo_103196_c2
import Mathlib

-- Credit: @bigdegenenergy
open Polynomial Finset OMA.S_mo_103196_c2
open scoped BigOperators

namespace OMA.P_mo_103196_c2

private abbrev Binary := ZMod 2
private abbrev Poly := Binary[X]
private abbrev State (d : ℕ) := Fin d → Binary

private noncomputable def polyOf (n : ℕ) (a : ℕ → Binary) : Poly :=
  ∑ k ∈ range n, monomial k (a k)

private theorem coeff_polyOf (n : ℕ) (a : ℕ → Binary) (k : ℕ) :
    (polyOf n a).coeff k = if k < n then a k else 0 := by
  simp [polyOf, finsetSum_coeff, coeff_monomial, sum_ite_eq']

private theorem coeff_polyOf_of_tail (n : ℕ) (a : ℕ → Binary)
    (h : ∀ k, n ≤ k → a k = 0) (k : ℕ) :
    (polyOf n a).coeff k = a k := by
  rw [coeff_polyOf]
  split_ifs with hk
  · rfl
  · rw [h k (by omega)]

private theorem eq_polyOf (g : Poly) (d : ℕ) (hd : g.natDegree ≤ d) :
    g = polyOf (d + 1) g.coeff := by
  ext k
  exact (coeff_polyOf_of_tail (d + 1) g.coeff
    (fun k hk => coeff_eq_zero_of_natDegree_lt (p := g) (by omega)) k).symm

private theorem weight_le_of_embed {p q : Poly} (f : ℕ → ℕ) (hf : Function.Injective f)
    (hc : ∀ k, p.coeff k ≠ 0 → q.coeff (f k) ≠ 0) : weight p ≤ weight q := by
  exact card_le_card_of_injOn f (fun k hk => mem_support_iff.mpr (hc k (mem_support_iff.mp hk)))
    hf.injOn

private theorem weight_shift (p : Poly) (e : ℕ) : weight (X ^ e * p) = weight p := by
  apply le_antisymm
  · apply card_le_card_of_injOn (fun k => k - e)
    · intro k hk
      have h := mem_support_iff.mp hk
      rw [coeff_X_pow_mul'] at h
      split_ifs at h
      · exact mem_support_iff.mpr h
      · contradiction
    · intro a ha b hb hab
      have bound : ∀ k ∈ (X ^ e * p).support, e ≤ k := by
        intro k hk
        have h := mem_support_iff.mp hk
        by_contra hn
        exact h (by rw [coeff_X_pow_mul', if_neg hn])
      have ha' := bound a ha
      have hb' := bound b hb
      change a - e = b - e at hab
      omega
  · apply weight_le_of_embed (fun k => k + e) (by intro a b h; exact Nat.add_right_cancel h)
    intro k hk
    simpa only [coeff_X_pow_mul] using hk

private theorem normalize (p : Poly) (hp : p ≠ 0) :
    ∃ e : ℕ, ∃ q : Poly, p = X ^ e * q ∧ q.coeff 0 = 1 := by
  let e := p.natTrailingDegree
  let q := polyOf (p.natDegree + 1) (fun k => p.coeff (k + e))
  have hq (k : ℕ) : q.coeff k = p.coeff (k + e) :=
    coeff_polyOf_of_tail _ _ (fun k hk => coeff_eq_zero_of_natDegree_lt (by omega)) k
  refine ⟨e, q, ?_, ?_⟩
  · ext k
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [hq, Nat.sub_add_cancel h]
    · exact coeff_eq_zero_of_lt_natTrailingDegree (by exact Nat.lt_of_not_ge h)
  · rw [hq, zero_add]
    have hn : p.coeff e ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hp
    generalize p.coeff e = b at *
    fin_cases b
    · exact (hn rfl).elim
    · rfl

private def back (p : Poly) (n k : ℕ) : Binary :=
  if k ≤ n then p.coeff (n - k) else 0

private def state (d : ℕ) (p : Poly) (n : ℕ) : State d :=
  fun j => back p n (j.val + 1)

private def step {d : ℕ} (s : State d) (b : Binary) : State d :=
  fun j => if h : j.val = 0 then b else s ⟨j.val - 1, by omega⟩

private theorem state_succ (d : ℕ) (p : Poly) (n : ℕ) :
    state d p (n + 1) = step (state d p n) (p.coeff n) := by
  funext j
  by_cases h : j.val = 0
  · simp [state, step, back, h]
  · simp only [state, step, back, dif_neg h]
    split_ifs <;> first | rfl | omega | congr 1 <;> omega

private def output {d : ℕ} (g : ℕ → Binary) (s : State d) (b : Binary) : Binary :=
  g 0 * b + ∑ j : Fin d, g (j.val + 1) * s j

private theorem coeff_output {d : ℕ} (g p : Poly) (hd : g.natDegree ≤ d) (n : ℕ) :
    (g * p).coeff n = output g.coeff (state d p n) (p.coeff n) := by
  have term (k : ℕ) : (monomial k (g.coeff k) * p).coeff n = g.coeff k * back p n k := by
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rfl
  conv_lhs => rw [eq_polyOf g d hd]
  simp only [polyOf, sum_mul, finsetSum_coeff, term]
  rw [sum_range_succ', output]
  unfold state
  rw [Fin.sum_univ_eq_sum_range (fun k => g.coeff (k + 1) * back p n (k + 1))]
  simp [back, add_comm]

private def jump (i j k : ℕ) : ℕ :=
  if k < i then k else k + (j - i)

private theorem jump_injective (i j : ℕ) : Function.Injective (jump i j) := by
  intro a b h
  unfold jump at h
  split_ifs at h <;> omega

-- Equal histories let us delete the intervening inputs and keep all surviving outputs.
private theorem shorten {d : ℕ} (p : Poly) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) (hj : j ≤ p.natDegree + 1)
    (hs : state d p i = state d p j) :
    ∃ q : Poly, q.coeff 0 = p.coeff 0 ∧ q.natDegree < p.natDegree ∧
      ∀ g : Poly, g.natDegree ≤ d → weight (g * q) ≤ weight (g * p) := by
  let n := p.natDegree + 1 - (j - i)
  have hin : i ≤ n := by dsimp [n]; omega
  let q := polyOf n (fun k => p.coeff (jump i j k))
  have cq (k : ℕ) : q.coeff k = p.coeff (jump i j k) :=
    coeff_polyOf_of_tail _ _ (fun k hk => by
      apply coeff_eq_zero_of_natDegree_lt
      rw [jump, if_neg (by omega)]
      dsimp [n] at hk
      omega) k
  refine ⟨q, by rw [cq, jump, if_pos hi], ?_, ?_⟩
  · have hn : q.natDegree ≤ n - 1 := natDegree_le_iff_coeff_eq_zero.mpr (by
      intro k hk
      rw [coeff_polyOf, if_neg (by omega)])
    dsimp [n] at hn
    omega
  · have before (k : ℕ) (hk : k ≤ i) : state d q k = state d p k := by
      funext a
      simp only [state, back]
      split_ifs with h
      · rw [cq, jump, if_pos (by omega)]
      · rfl
    have after (k : ℕ) : state d q (i + k) = state d p (j + k) := by
      induction k with
      | zero => simpa only [add_zero, before i le_rfl] using hs
      | succ k ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc, state_succ, state_succ, ih, cq,
          jump, if_neg (by omega)]
        congr 2 <;> omega
    intro g hg
    apply weight_le_of_embed (jump i j) (jump_injective i j)
    intro k hk
    rw [coeff_output g q hg, coeff_output g p hg, cq] at *
    have hst : state d q k = state d p (jump i j k) := by
      by_cases h : k < i
      · rw [jump, if_pos h, before k h.le]
      · have he := after (k - i)
        rw [jump, if_neg h]
        convert he using 2 <;> omega
    simpa only [hst] using hk

private theorem good_iff_passes {m : ℕ} (f : Fin m → Poly) : good f ↔ passes f := by
  constructor
  · intro h p hp _
    exact h p (by intro hz; simp [hz] at hp)
  · intro h p hp
    obtain ⟨e, q, rfl, hq⟩ := normalize p hp
    have hweight (i : Fin m) : weight (f i * (X ^ e * q)) = weight (f i * q) := by
      rw [← mul_assoc, mul_comm (f i) (X ^ e), mul_assoc, weight_shift]
    simp_rw [hweight]
    let d := Finset.univ.sup (fun i => (f i).natDegree)
    have hd (i : Fin m) : (f i).natDegree ≤ d := Finset.le_sup (f := fun i => (f i).natDegree) (mem_univ i)
    suffices ∀ n : ℕ, ∀ u : Poly, u.natDegree = n → u.coeff 0 = 1 →
        (∑ i, weight (f i)) ≤ ∑ i, weight (f i * u) from this _ q rfl hq
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu hu0
      by_cases hb : n < 2 ^ d
      · exact h u hu0 (hu.symm ▸ hb)
      · have hc : Fintype.card (State d) < Fintype.card (Fin (n + 1)) := by
          rw [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin,
            Fintype.card_fin]
          omega
        obtain ⟨a, b, hab, he⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun a : Fin (n + 1) => state d u (a.val + 1)) hc
        have cut (a b : Fin (n + 1)) (hlt : a.val < b.val)
            (he : state d u (a.val + 1) = state d u (b.val + 1)) :
            (∑ i, weight (f i)) ≤ ∑ i, weight (f i * u) := by
          obtain ⟨v, hv0, hv, hvw⟩ := shorten u (by omega : 0 < a.val + 1)
            (by omega : a.val + 1 < b.val + 1) (by have := b.isLt; omega) he
          exact (ih _ (by omega) v rfl (hv0.trans hu0)).trans
            (sum_le_sum fun i _ => hvw (f i) (hd i))
        rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hlt
        · exact cut a b hlt he
        · exact cut b a hlt he.symm


private theorem val_bit (a : Binary) : a.val = if a ≠ 0 then 1 else 0 := by
  fin_cases a <;> decide

private theorem weight_sum_coeff (g : Poly) {n : ℕ} (h : g.natDegree < n) :
    weight g = ∑ k ∈ range n, (g.coeff k).val := by
  unfold weight
  have hsub : g.support ⊆ range n := by
    intro k hk
    exact mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hk)).trans_lt h)
  rw [card_eq_sum_ite hsub]
  simp only [mem_support_iff, val_bit]

private noncomputable def gsm : Fin 3 → Poly := ![G4, G7, G5]

private def mask : Fin 3 → ℕ := ![109, 79, 83]

private def tap (i : Fin 3) (k : ℕ) : Binary := ((mask i).testBit k).toNat

private theorem gsm_degree (i : Fin 3) : (gsm i).natDegree ≤ 6 := by
  fin_cases i <;> simp [gsm, G4, G7, G5] <;> compute_degree!

private theorem gsm_tap (i : Fin 3) (k : Fin 7) : (gsm i).coeff k = tap i k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [gsm, G4, G7, G5, coeff_add, coeff_X_pow, coeff_X, coeff_one] <;> decide

private def cost (s : State 6) (b : Binary) : ℕ :=
  ∑ i : Fin 3, (output (tap i) s b).val

private def potential (s : State 6) : ℕ :=
  let code := ∑ j : Fin 6, (s j).val * 2 ^ j.val
  ([0, 11, 9, 12, 7, 10, 10, 11, 5, 8, 8, 9, 10, 11, 9, 10,
     4, 11, 7, 12, 7, 8, 8, 11, 7, 10, 10, 9, 8, 9, 9, 10,
     3, 10, 8, 11, 6, 9, 11, 10, 6, 9, 7, 10, 7, 10, 10, 11,
     5, 8, 8, 11, 8, 9, 9, 10, 6, 9, 9, 10, 7, 10, 8, 9] : List ℕ)[code]?.getD 0

private theorem potential_step :
    ∀ (s : State 6) (b : Binary), potential s ≤ cost s b + potential (step s b) := by
  decide +kernel

private theorem potential_start :
    14 ≤ cost (fun _ => 0) 1 + potential (step (fun _ => 0) 1) := by
  decide +kernel

private theorem potential_zero : potential (fun _ => 0) = 0 := by
  decide +kernel

private theorem gsm_output (i : Fin 3) (p : Poly) (k : ℕ) :
    (gsm i * p).coeff k = output (tap i) (state 6 p k) (p.coeff k) := by
  rw [coeff_output (gsm i) p (gsm_degree i)]
  unfold output
  congr 1
  · have h : (gsm i).coeff 0 = tap i 0 := gsm_tap i 0
    rw [h]
  · apply sum_congr rfl
    intro j _
    have h : (gsm i).coeff (j.val + 1) = tap i (j.val + 1) :=
      gsm_tap i ⟨j.val + 1, by omega⟩
    rw [h]

private theorem gsm_weight : (∑ i : Fin 3, weight (gsm i)) = 14 := by
  have hw (i : Fin 3) : weight (gsm i) = ∑ k : Fin 7, (tap i k).val := by
    rw [weight_sum_coeff _ (Nat.lt_succ_of_le (gsm_degree i)),
      ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun k _ => congrArg ZMod.val (gsm_tap i k))
  simp_rw [hw]
  decide +kernel

private theorem gsm_good : good gsm := by
  intro p hp
  obtain ⟨e, q, rfl, hq⟩ := normalize p hp
  have hweight (i : Fin 3) : weight (gsm i * (X ^ e * q)) = weight (gsm i * q) := by
    rw [← mul_assoc, mul_comm (gsm i) (X ^ e), mul_assoc, weight_shift]
  simp_rw [hweight]
  rw [gsm_weight]
  let n := q.natDegree + 7
  have hw (i : Fin 3) : weight (gsm i * q) = ∑ k ∈ range n, ((gsm i * q).coeff k).val :=
    weight_sum_coeff _ (lt_of_le_of_lt natDegree_mul_le (by have := gsm_degree i; dsimp [n]; omega))
  simp_rw [hw, gsm_output]
  rw [sum_comm]
  change 14 ≤ ∑ k ∈ range n, cost (state 6 q k) (q.coeff k)
  have hstart : state 6 q 0 = (fun _ => 0) := by
    funext j
    simp [state, back]
  have hend : state 6 q n = (fun _ => 0) := by
    funext j
    have hj := j.isLt
    have hle : j.val + 1 ≤ n := by dsimp [n]; omega
    simp only [state, back, if_pos hle]
    apply coeff_eq_zero_of_natDegree_lt
    dsimp [n]
    omega
  have lower (k : ℕ) (hk : 1 ≤ k) :
      14 ≤ (∑ t ∈ range k, cost (state 6 q t) (q.coeff t)) + potential (state 6 q k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simpa [sum_range_one, state_succ, hstart, hq] using potential_start
      | succ k =>
        have hb := ih (by omega)
        have hs := potential_step (state 6 q (k + 1)) (q.coeff (k + 1))
        rw [sum_range_succ, state_succ 6 q (k + 1)]
        omega
  have hb := lower n (by dsimp [n]; omega)
  simpa only [hend, potential_zero, add_zero] using hb

end OMA.P_mo_103196_c2

theorem OMA.solution : type_of% @OMA.S_mo_103196_c2.main := by
  exact ⟨fun _ f => OMA.P_mo_103196_c2.good_iff_passes f, OMA.P_mo_103196_c2.gsm_good⟩
