import OMAStatements.S_mo_486510_c2
import Mathlib

namespace OMA.P_mo_486510_c2

open scoped BigOperators
open Finset

/-!
Proof idea:
1. Identify `eta n m s` with the number of multiplicity vectors `a : Fin (m + 1) → ℕ` such that
   `∑ i, a i = n` and `∑ i, i.1 * a i = s` (representing a partition with at most `n` parts in
   `{1, ..., m}`, padded with zeros to exactly `n` parts in `{0, ..., m}`).
2. Group pairs `(a, b)` contributing to `weightedSum s uc nL nR` by their combined multiplicity
   vector `c = a + b` (so `∑ c = nL + nR` and `∑ i * c i = s - uc`).
3. For a fixed `c`, swap the weight sum outside: each coordinate `i` contributes
   `i * ∑_{a ≤ c, ∑ a = nL} (2 * a i - c i)`.
4. Write `∑_{a ≤ c, ∑ a = nL} (2 * a i - c i) = ∑_{j=0}^{c i} (2j - c i) * ways (rest c i) (nL - j)`,
   where `ways cs t` is the number of tuples `0 ≤ x ≤ cs` summing to `t`.
5. Show by a 15-line induction that `ways cs` is symmetric and unimodal (`SymUni`) with support
   in `[0, cs.sum]`. Pairing `j` with `c i - j` shows every coordinate term is `≥ 0` whenever
   `nL > nR`.
6. Exhibit the explicit balanced vector `c₀` supported on `{q, q + 1}` (where `M = q * (nL + nR) + r`)
   and verify its contribution is strictly `> 0`.
7. Deduce `weightedSum > 0` for `nL > nR`, and conclude all three sign cases by antisymmetry.
-/

-- Step 1: Symmetric unimodal integer-indexed counts.

private def SymUni (f : ℤ → ℕ) (S : ℕ) : Prop :=
  (∀ t : ℤ, f t = f ((S : ℤ) - t)) ∧
  (∀ x y : ℤ, x ≤ y → 2 * y ≤ (S : ℤ) → f x ≤ f y) ∧
  (∀ t : ℤ, t < 0 ∨ (S : ℤ) < t → f t = 0)

private def ways : List ℕ → ℤ → ℕ
  | [], t => if t = 0 then 1 else 0
  | d :: cs, t => ∑ j ∈ range (d + 1), ways cs (t - (j : ℤ))

private lemma sum_shift_diff (f : ℤ → ℕ) (d : ℕ) (t : ℤ) :
    ((∑ j ∈ range (d + 1), f (t + 1 - (j : ℤ)) : ℕ) : ℤ) -
      ((∑ j ∈ range (d + 1), f (t - (j : ℤ)) : ℕ) : ℤ) =
    (f (t + 1) : ℤ) - (f (t - (d : ℤ)) : ℤ) := by
  have h1 : ∑ j ∈ range (d + 1), f (t + 1 - (j : ℤ)) =
      f (t + 1) + ∑ j ∈ range d, f (t - (j : ℤ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; push_cast; ring
  have h2 : ∑ j ∈ range (d + 1), f (t - (j : ℤ)) =
      (∑ j ∈ range d, f (t - (j : ℤ))) + f (t - (d : ℤ)) := by
    rw [Finset.sum_range_succ]
  rw [h1, h2]; push_cast; ring

private lemma ways_symUni (cs : List ℕ) : SymUni (ways cs) cs.sum := by
  induction cs with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro t; simp only [ways, List.sum_nil, Nat.cast_zero, zero_sub]
      by_cases h : t = 0 <;> simp [h]
    · intro x y hxy hy
      simp only [ways, List.sum_nil, Nat.cast_zero] at hy ⊢
      split_ifs with h1 h2 <;> omega
    · intro t ht; simp only [ways, List.sum_nil, Nat.cast_zero] at ht ⊢
      exact if_neg (by omega)
  | cons d cs ih =>
    rcases ih with ⟨hsym, huni, hsup⟩
    have hstep_sym : ∀ t : ℤ, ways (d :: cs) t = ways (d :: cs) (((d :: cs).sum : ℤ) - t) := by
      intro t
      simp only [ways, List.sum_cons, Nat.cast_add]
      refine Finset.sum_nbij' (fun j => d - j) (fun j => d - j) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range] at hj ⊢; omega
      · intro j hj; simp only [mem_range] at hj ⊢; omega
      · intro j hj; simp only [mem_range] at hj; omega
      · intro j hj; simp only [mem_range] at hj; omega
      · intro j hj; simp only [mem_range] at hj
        rw [hsym (t - (j : ℤ))]
        congr 1
        have : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := Nat.cast_sub (by omega)
        rw [this]; ring
    have hstep_sup : ∀ t : ℤ, t < 0 ∨ ((d :: cs).sum : ℤ) < t → ways (d :: cs) t = 0 := by
      intro t ht
      simp only [ways, List.sum_cons, Nat.cast_add] at ht ⊢
      refine Finset.sum_eq_zero fun j hj => hsup (t - (j : ℤ)) ?_
      simp only [mem_range] at hj
      omega
    have hinc : ∀ t : ℤ, 2 * (t + 1) ≤ ((d :: cs).sum : ℤ) → ways (d :: cs) t ≤ ways (d :: cs) (t + 1) := by
      intro t ht
      simp only [List.sum_cons, Nat.cast_add] at ht
      have hdiff : ((ways (d :: cs) (t + 1) : ℕ) : ℤ) - (ways (d :: cs) t : ℤ) =
          (ways cs (t + 1) : ℤ) - (ways cs (t - (d : ℤ)) : ℤ) := by
        simpa [ways] using sum_shift_diff (ways cs) d t
      suffices ways cs (t - (d : ℤ)) ≤ ways cs (t + 1) by omega
      by_cases hmid : 2 * (t + 1) ≤ (cs.sum : ℤ)
      · exact huni (t - (d : ℤ)) (t + 1) (by omega) hmid
      · rw [hsym (t + 1)]
        exact huni (t - (d : ℤ)) ((cs.sum : ℤ) - (t + 1)) (by omega) (by omega)
    have hstep_uni : ∀ x y : ℤ, x ≤ y → 2 * y ≤ ((d :: cs).sum : ℤ) → ways (d :: cs) x ≤ ways (d :: cs) y := by
      intro x y hxy hy
      obtain ⟨k, hk⟩ : ∃ k : ℕ, y = x + (k : ℤ) := ⟨(y - x).toNat, by omega⟩
      subst hk
      induction k with
      | zero => simp
      | succ k ihk =>
        calc ways (d :: cs) x
            ≤ ways (d :: cs) (x + (k : ℤ)) := ihk (by omega) (by omega)
          _ ≤ ways (d :: cs) (x + (k : ℤ) + 1) := hinc (x + (k : ℤ)) (by omega)
          _ = ways (d :: cs) (x + ((k + 1 : ℕ) : ℤ)) := by push_cast; ring_nf
    exact ⟨hstep_sym, hstep_uni, hstep_sup⟩

private def coeffSum (d : ℕ) (f : ℤ → ℕ) (nL : ℤ) : ℤ :=
  ∑ j ∈ range (d + 1), (2 * (j : ℤ) - (d : ℤ)) * (f (nL - (j : ℤ)) : ℤ)

private lemma two_mul_coeffSum (d : ℕ) (f : ℤ → ℕ) (nL : ℤ) :
    2 * coeffSum d f nL =
      ∑ j ∈ range (d + 1), (2 * (j : ℤ) - (d : ℤ)) *
        ((f (nL - (j : ℤ)) : ℤ) - (f (nL - (d : ℤ) + (j : ℤ)) : ℤ)) := by
  have hrev : coeffSum d f nL =
      ∑ j ∈ range (d + 1), ((d : ℤ) - 2 * (j : ℤ)) * (f (nL - (d : ℤ) + (j : ℤ)) : ℤ) := by
    unfold coeffSum
    refine Finset.sum_nbij' (fun j => d - j) (fun j => d - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j hj; simp only [mem_range] at hj; omega
    · intro j hj; simp only [mem_range] at hj; omega
    · intro j hj; simp only [mem_range] at hj
      have : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := Nat.cast_sub (by omega)
      rw [this]; congr 1
      · ring
      · congr 1; congr 1; ring
  have h2 : 2 * coeffSum d f nL =
      (∑ j ∈ range (d + 1), (2 * (j : ℤ) - (d : ℤ)) * (f (nL - (j : ℤ)) : ℤ)) +
      (∑ j ∈ range (d + 1), ((d : ℤ) - 2 * (j : ℤ)) * (f (nL - (d : ℤ) + (j : ℤ)) : ℤ)) := by
    rw [← hrev]; unfold coeffSum; ring
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma symUni_pair_nonneg {f : ℤ → ℕ} {S : ℕ} (hf : SymUni f S)
    {a b : ℤ} (hab : a ≤ b) (hsum : (S : ℤ) < a + b) :
    f b ≤ f a := by
  rcases hf with ⟨hsym, huni, _⟩
  rw [hsym b]
  by_cases ha : 2 * a ≤ (S : ℤ)
  · exact huni ((S : ℤ) - b) a (by omega) ha
  · rw [hsym a]
    exact huni ((S : ℤ) - b) ((S : ℤ) - a) (by omega) (by omega)

private lemma coeffSum_term_nonneg {f : ℤ → ℕ} {S : ℕ} (hf : SymUni f S)
    {d : ℕ} {nL : ℤ} (hgt : (d : ℤ) + (S : ℤ) < 2 * nL) (j : ℕ) (hj : j ≤ d) :
    0 ≤ (2 * (j : ℤ) - (d : ℤ)) *
      ((f (nL - (j : ℤ)) : ℤ) - (f (nL - (d : ℤ) + (j : ℤ)) : ℤ)) := by
  rcases le_or_gt (2 * (j : ℤ)) (d : ℤ) with hle | hlt
  · have hfb : f (nL - (j : ℤ)) ≤ f (nL - (d : ℤ) + (j : ℤ)) :=
      symUni_pair_nonneg hf (a := nL - (d : ℤ) + (j : ℤ)) (b := nL - (j : ℤ)) (by omega) (by omega)
    nlinarith [show 2 * (j : ℤ) - (d : ℤ) ≤ 0 by omega,
               show (f (nL - (j : ℤ)) : ℤ) ≤ (f (nL - (d : ℤ) + (j : ℤ)) : ℤ) by exact_mod_cast hfb]
  · have hfa : f (nL - (d : ℤ) + (j : ℤ)) ≤ f (nL - (j : ℤ)) :=
      symUni_pair_nonneg hf (a := nL - (j : ℤ)) (b := nL - (d : ℤ) + (j : ℤ)) (by omega) (by omega)
    nlinarith [show 0 < 2 * (j : ℤ) - (d : ℤ) by omega,
               show (f (nL - (d : ℤ) + (j : ℤ)) : ℤ) ≤ (f (nL - (j : ℤ)) : ℤ) by exact_mod_cast hfa]

private lemma coeffSum_nonneg {f : ℤ → ℕ} {S : ℕ} (hf : SymUni f S)
    {d : ℕ} {nL : ℤ} (hgt : (d : ℤ) + (S : ℤ) < 2 * nL) :
    0 ≤ coeffSum d f nL := by
  have h2 := two_mul_coeffSum d f nL
  have hnn : 0 ≤ ∑ j ∈ range (d + 1), (2 * (j : ℤ) - (d : ℤ)) *
      ((f (nL - (j : ℤ)) : ℤ) - (f (nL - (d : ℤ) + (j : ℤ)) : ℤ)) :=
    Finset.sum_nonneg fun j hj => coeffSum_term_nonneg hf hgt j (by simp only [mem_range] at hj; omega)
  linarith

-- Step 2: Connect `ways` to counting vectors `a ≤ c` with fixed sum.

private def vecBox {m : ℕ} (c : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i => range (c i + 1)

private lemma card_vecBox_eq_ways :
    ∀ (m : ℕ) (c : Fin m → ℕ) (t : ℤ),
      ((vecBox c).filter fun a => (∑ i : Fin m, (a i : ℤ)) = t).card =
        ways (List.ofFn c) t
  | 0, c, t => by
    simp only [List.ofFn_zero, ways, vecBox, Fin.sum_univ_zero]
    have huniq : (Fintype.piFinset fun i : Fin 0 => range (c i + 1)) = {Fin.elim0} := by
      ext f; simp only [Fintype.mem_piFinset, mem_singleton]
      constructor
      · intro _; ext i; exact i.elim0
      · intro _ i; exact i.elim0
    rw [huniq]
    by_cases h : t = 0
    · simp [h]
    · simp [h, Ne.symm h]
  | m + 1, c, t => by
    rw [List.ofFn_succ, ways]
    have hsplit : ((vecBox c).filter fun a => (∑ i : Fin (m + 1), (a i : ℤ)) = t).card =
        ∑ j ∈ range (c 0 + 1),
          ((vecBox c).filter fun a => a 0 = j ∧ (∑ i : Fin (m + 1), (a i : ℤ)) = t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a
        simp only [mem_filter, mem_biUnion, vecBox, Fintype.mem_piFinset, mem_range]
        constructor
        · rintro ⟨ha, ht⟩; exact ⟨a 0, ha 0, ha, rfl, ht⟩
        · rintro ⟨j, _, ha, _, ht⟩; exact ⟨ha, ht⟩
      · intro j1 _ j2 _ hne
        refine Finset.disjoint_left.mpr fun a h1 h2 => hne ?_
        simp only [mem_filter] at h1 h2; exact h1.2.1.symm.trans h2.2.1
    rw [hsplit]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    rw [← card_vecBox_eq_ways m (fun i => c i.succ) (t - (j : ℤ))]
    refine Finset.card_bij (fun a _ => fun i : Fin m => a i.succ) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, vecBox, Fintype.mem_piFinset, mem_range] at ha ⊢
      refine ⟨fun i => ha.1 i.succ, ?_⟩
      have hsum := ha.2.2
      rw [Fin.sum_univ_succ, ha.2.1] at hsum
      omega
    · intro a1 ha1 a2 ha2 h
      simp only [mem_filter] at ha1 ha2
      funext i
      refine Fin.cases ?_ ?_ i
      · exact ha1.2.1.trans ha2.2.1.symm
      · intro k; exact congrFun h k
    · intro b hb
      simp only [mem_filter, vecBox, Fintype.mem_piFinset, mem_range] at hb ⊢
      refine ⟨Fin.cons j b, ⟨?_, rfl, ?_⟩, ?_⟩
      · intro i; refine Fin.cases (by simpa using hj) (fun k => by simpa using hb.1 k) i
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
      · funext k; simp

private lemma coord_split_nonneg {m : ℕ} (c : Fin m → ℕ) (nL nR : ℕ)
    (hgt : nR < nL) (hsum : ∑ i, c i = nL + nR) (i₀ : Fin m) :
    0 ≤ ∑ a ∈ (vecBox c).filter (fun a => ∑ i, a i = nL), (2 * (a i₀ : ℤ) - (c i₀ : ℤ)) := by
  let eqv := Fintype.equivFinOfCardEq
    (show Fintype.card {i : Fin m // i ≠ i₀} = m - 1 by
      simp [Fintype.card_subtype_compl, Fintype.card_fin])
  let rest : Fin (m - 1) → ℕ := fun k => c (eqv.symm k).1
  let S : Finset (Fin m → ℕ) := (vecBox c).filter fun a => ∑ i, a i = nL
  have hpart : ∑ a ∈ S, (2 * (a i₀ : ℤ) - (c i₀ : ℤ)) =
      coeffSum (c i₀) (ways (List.ofFn rest)) (nL : ℤ) := by
    have hbu : S = (range (c i₀ + 1)).biUnion fun j => S.filter fun a => a i₀ = j := by
      ext a; simp only [mem_biUnion, mem_filter, mem_range, S, vecBox, Fintype.mem_piFinset]
      constructor
      · intro h; exact ⟨a i₀, h.1 i₀, h, rfl⟩
      · rintro ⟨j, _, h, _⟩; exact h
    conv_lhs => rw [hbu]
    rw [Finset.sum_biUnion]
    · rw [coeffSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mem_range] at hj
      have hc1 : ∑ a ∈ S.filter (fun a => a i₀ = j), (2 * (a i₀ : ℤ) - (c i₀ : ℤ)) =
          (2 * (j : ℤ) - (c i₀ : ℤ)) * ((S.filter fun a => a i₀ = j).card : ℤ) := by
        calc ∑ a ∈ S.filter (fun a => a i₀ = j), (2 * (a i₀ : ℤ) - (c i₀ : ℤ))
            = ∑ _a ∈ S.filter (fun a => a i₀ = j), (2 * (j : ℤ) - (c i₀ : ℤ)) :=
              Finset.sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
          _ = (2 * (j : ℤ) - (c i₀ : ℤ)) * ((S.filter fun a => a i₀ = j).card : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hc1]
      congr 1; congr 1
      rw [← card_vecBox_eq_ways (m - 1) rest ((nL : ℤ) - (j : ℤ))]
      refine Finset.card_bij (fun a _ k => a (eqv.symm k).1) ?_ ?_ ?_
      · intro a ha
        simp only [S, mem_filter, vecBox, Fintype.mem_piFinset, mem_range] at ha ⊢
        refine ⟨fun k => ha.1.1 (eqv.symm k).1, ?_⟩
        have hsum_split : (∑ i : Fin m, (a i : ℤ)) =
            (a i₀ : ℤ) + ∑ i : {i : Fin m // i ≠ i₀}, (a i.1 : ℤ) := by
          have := Finset.add_sum_erase Finset.univ (fun i : Fin m => (a i : ℤ)) (Finset.mem_univ i₀)
          rw [← this]; congr 1
          refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩) (fun _ _ => rfl)
        have hsum_eqv : (∑ k : Fin (m - 1), (a (eqv.symm k).1 : ℤ)) =
            ∑ i : {i : Fin m // i ≠ i₀}, (a i.1 : ℤ) :=
          Equiv.sum_comp eqv.symm (fun i : {i : Fin m // i ≠ i₀} => (a i.1 : ℤ))
        have hsum_nat : (∑ i : Fin m, (a i : ℤ)) = (nL : ℤ) := by exact_mod_cast ha.1.2
        rw [hsum_eqv]; linarith [hsum_split, hsum_nat, ha.2]
      · intro a1 ha1 a2 ha2 h
        simp only [mem_filter] at ha1 ha2
        funext i
        by_cases hi : i = i₀
        · rw [hi, ha1.2, ha2.2]
        · simpa using congrFun h (eqv ⟨i, hi⟩)
      · intro b hb
        simp only [S, mem_filter, vecBox, Fintype.mem_piFinset, mem_range] at hb ⊢
        let a : Fin m → ℕ := fun i => if h : i = i₀ then j else b (eqv ⟨i, h⟩)
        refine ⟨a, ⟨⟨?_, ?_⟩, by simp [a]⟩, ?_⟩
        · intro i; by_cases h : i = i₀
          · simp [a, h, hj]
          · have hb_i := hb.1 (eqv ⟨i, h⟩)
            simp only [rest, Equiv.symm_apply_apply] at hb_i
            simp [a, h]; omega
        · have hsum_split : (∑ i : Fin m, (a i : ℤ)) =
              (a i₀ : ℤ) + ∑ i : {i : Fin m // i ≠ i₀}, (a i.1 : ℤ) := by
            have := Finset.add_sum_erase Finset.univ (fun i : Fin m => (a i : ℤ)) (Finset.mem_univ i₀)
            rw [← this]; congr 1
            refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩) (fun _ _ => rfl)
          have hsum_eqv : (∑ i : {i : Fin m // i ≠ i₀}, (a i.1 : ℤ)) =
              ∑ k : Fin (m - 1), (b k : ℤ) := by
            calc ∑ i : {i : Fin m // i ≠ i₀}, (a i.1 : ℤ)
                = ∑ i : {i : Fin m // i ≠ i₀}, (b (eqv i) : ℤ) :=
                  Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [a, hi]
              _ = ∑ k : Fin (m - 1), (b k : ℤ) := Equiv.sum_comp eqv (fun k => (b k : ℤ))
          have hsum_z : (∑ i : Fin m, (a i : ℤ)) = (nL : ℤ) := by
            rw [hsum_split, hsum_eqv, show a i₀ = j by simp [a]]; omega
          exact_mod_cast hsum_z
        · funext k; simp [a, (eqv.symm k).2]
    · intro j1 _ j2 _ hne
      refine Finset.disjoint_left.mpr fun a h1 h2 => hne ?_
      simp only [mem_filter] at h1 h2; exact h1.2.symm.trans h2.2
  rw [hpart]
  have hrest_sum : (List.ofFn rest).sum = nL + nR - c i₀ := by
    rw [List.sum_ofFn]
    have hsplit : ∑ i : Fin m, c i = c i₀ + ∑ i : {i : Fin m // i ≠ i₀}, c i.1 := by
      have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)
      rw [← this]; congr 1
      refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩) (fun _ _ => rfl)
    have hcomp : ∑ k : Fin (m - 1), rest k = ∑ i : {i : Fin m // i ≠ i₀}, c i.1 :=
      Equiv.sum_comp eqv.symm (fun i : {i : Fin m // i ≠ i₀} => c i.1)
    omega
  have hci_le : c i₀ ≤ nL + nR := by
    have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  exact coeffSum_nonneg (ways_symUni (List.ofFn rest)) (by omega)

-- Step 3: Identify `eta n m s` with counting multiplicity vectors `a : Fin (m + 1) → ℕ`.

private def partSet (m n : ℕ) (s : ℤ) : Finset (Fin (m + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (m + 1) => range (n + 1)).filter
    fun a => (∑ i : Fin (m + 1), a i) = n ∧ (∑ i : Fin (m + 1), (i.1 : ℤ) * (a i : ℤ)) = s

private lemma eta_eq_card_partSet (n m : ℕ) (s : ℤ) :
    OMA.S_mo_486510_c2.eta n m s = (partSet m n s).card := by
  suffices h : ∀ k n m (s : ℤ), n + m = k →
      OMA.S_mo_486510_c2.eta n m s = (partSet m n s).card from h (n + m) n m s rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n m s hk
    cases n with
    | zero =>
      simp only [OMA.S_mo_486510_c2.eta, partSet]
      by_cases hs : s = 0
      · rw [if_pos hs, hs]
        have hcard : ((Fintype.piFinset fun _ : Fin (m + 1) => range 1).filter
            fun a => (∑ i, a i) = 0 ∧ (∑ i, (i.1 : ℤ) * (a i : ℤ)) = 0) = {fun _ => 0} := by
          ext a; simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
          constructor
          · intro h; funext i; have := h.1 i; omega
          · intro h; subst h; simp
        rw [hcard, card_singleton]
      · rw [if_neg hs]
        symm; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha => ?_)
        simp only [Fintype.mem_piFinset, mem_range] at ha
        rintro ⟨_, hwt⟩
        have h0 : ∀ i, a i = 0 := fun i => by have := ha i; omega
        simp [h0] at hwt; exact hs hwt.symm
    | succ n =>
      cases m with
      | zero =>
        simp only [OMA.S_mo_486510_c2.eta, partSet]
        by_cases hs : s = 0
        · rw [if_pos hs, hs]
          have hcard : ((Fintype.piFinset fun _ : Fin 1 => range (n + 2)).filter
              fun a => (∑ i, a i) = n + 1 ∧ (∑ i, (i.1 : ℤ) * (a i : ℤ)) = 0) = {fun _ => n + 1} := by
            ext a; simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton, Fin.sum_univ_one]
            constructor
            · intro h; funext i; rw [Fin.eq_zero i]; exact h.2.1
            · intro h; subst h; simp
          rw [hcard, card_singleton]
        · rw [if_neg hs]
          symm; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ => ?_)
          rintro ⟨_, hwt⟩; simp [Fin.sum_univ_one] at hwt; exact hs hwt.symm
      | succ m =>
        rw [OMA.S_mo_486510_c2.eta]
        have hcap : ∀ a ∈ partSet (m + 1) (n + 1) s, 0 ≤ s ∧ s ≤ (((n + 1) * (m + 1) : ℕ) : ℤ) := by
          intro a ha
          simp only [partSet, mem_filter] at ha
          constructor
          · rw [← ha.2.2]; exact Finset.sum_nonneg fun i _ => by positivity
          · rw [← ha.2.2]
            calc ∑ i : Fin (m + 2), (i.1 : ℤ) * (a i : ℤ)
                ≤ ∑ i : Fin (m + 2), ((m + 1 : ℕ) : ℤ) * (a i : ℤ) :=
                  Finset.sum_le_sum fun i _ => by nlinarith [show (i.1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by omega]
              _ = ((m + 1 : ℕ) : ℤ) * ∑ i : Fin (m + 2), (a i : ℤ) := by rw [← Finset.mul_sum]
              _ = (((n + 1) * (m + 1) : ℕ) : ℤ) := by
                  have hsz : (∑ i : Fin (m + 2), (a i : ℤ)) = ((n + 1 : ℕ) : ℤ) := by exact_mod_cast ha.2.1
                  rw [hsz]; push_cast; ring
        by_cases hbad : s < 0 ∨ (((n + 1) * (m + 1) : ℕ) : ℤ) < s
        · rw [if_pos hbad]
          symm; refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_)
          have hc := hcap a ha; omega
        · rw [if_neg hbad]
          by_cases heq : s = (((n + 1) * (m + 1) : ℕ) : ℤ)
          · rw [if_pos heq, heq]
            let top : Fin (m + 2) → ℕ := fun i => if i = Fin.last (m + 1) then n + 1 else 0
            have huniq : partSet (m + 1) (n + 1) (((n + 1) * (m + 1) : ℕ) : ℤ) = {top} := by
              ext a; simp only [partSet, mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
              constructor
              · rintro ⟨_, hsum, hwt⟩
                have hdiff : ∑ i : Fin (m + 2), (((m + 1 : ℕ) : ℤ) - (i.1 : ℤ)) * (a i : ℤ) = 0 := by
                  have h1 : ∑ i : Fin (m + 2), (((m + 1 : ℕ) : ℤ) - (i.1 : ℤ)) * (a i : ℤ) =
                      ((m + 1 : ℕ) : ℤ) * (∑ i : Fin (m + 2), (a i : ℤ)) -
                        ∑ i : Fin (m + 2), (i.1 : ℤ) * (a i : ℤ) := by
                    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
                  have hsz : (∑ i : Fin (m + 2), (a i : ℤ)) = ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hsum
                  rw [h1, hsz, hwt]; push_cast; ring
                have hzero : ∀ i : Fin (m + 2), (((m + 1 : ℕ) : ℤ) - (i.1 : ℤ)) * (a i : ℤ) = 0 := by
                  intro i
                  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
                    nlinarith [show (j.1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by omega]).mp hdiff i (Finset.mem_univ i)
                have hother : ∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → a i = 0 := fun i hi => by
                  have hlt : i.1 < m + 1 := by
                    have := i.isLt
                    have : i.1 ≠ m + 1 := fun h => hi (Fin.ext h)
                    omega
                  have hne : ((m + 1 : ℕ) : ℤ) - (i.1 : ℤ) ≠ 0 := by omega
                  have h0 := (mul_eq_zero.mp (hzero i)).resolve_left hne
                  exact_mod_cast h0
                funext i
                by_cases hi : i = Fin.last (m + 1)
                · simp only [top, hi, ↓reduceIte]
                  have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ (Fin.last (m + 1)))
                  have hrest : ∑ j ∈ Finset.univ.erase (Fin.last (m + 1)), a j = 0 :=
                    Finset.sum_eq_zero fun j hj => hother j (Finset.mem_erase.mp hj).1
                  omega
                · simp only [top, hi, ↓reduceIte]; exact hother i hi
              · intro h; subst h
                refine ⟨fun i => by by_cases hi : i = Fin.last (m + 1) <;> simp [top, hi], ?_, ?_⟩
                · simp [top]
                · simp [top]; ring
            rw [huniq, card_singleton]
          · rw [if_neg heq, ih (n + 1 + m) (by omega) (n + 1) m s rfl,
                ih (n + (m + 1)) (by omega) n (m + 1) (s - ((m + 1 : ℕ) : ℤ)) rfl]
            let S0 := (partSet (m + 1) (n + 1) s).filter fun a => a (Fin.last (m + 1)) = 0
            let S1 := (partSet (m + 1) (n + 1) s).filter fun a => a (Fin.last (m + 1)) ≠ 0
            have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun a h1 h2 =>
              (mem_filter.mp h2).2 (mem_filter.mp h1).2
            have hunion : partSet (m + 1) (n + 1) s = S0 ∪ S1 := by
              ext a; simp only [mem_union, S0, S1, mem_filter]
              by_cases h : a (Fin.last (m + 1)) = 0 <;> simp [h]
            symm
            rw [hunion, Finset.card_union_of_disjoint hdisj]
            congr 1
            · refine Finset.card_bij (fun a _ i => a i.castSucc) ?_ ?_ ?_
              · intro a ha
                simp only [S0, partSet, mem_filter, Fintype.mem_piFinset, mem_range] at ha ⊢
                refine ⟨fun i => ha.1.1 i.castSucc, ?_, ?_⟩
                · have := ha.1.2.1; rw [Fin.sum_univ_castSucc, ha.2, add_zero] at this; exact this
                · have := ha.1.2.2; rw [Fin.sum_univ_castSucc, ha.2] at this; simpa using this
              · intro a1 ha1 a2 ha2 h
                simp only [S0, mem_filter] at ha1 ha2
                funext i; refine Fin.lastCases (ha1.2.trans ha2.2.symm) (fun k => congrFun h k) i
              · intro b hb
                simp only [S0, partSet, mem_filter, Fintype.mem_piFinset, mem_range] at hb ⊢
                refine ⟨Fin.snoc b 0, ⟨⟨?_, ?_, ?_⟩, by simp⟩, by funext k; simp⟩
                · intro i; refine Fin.lastCases (by simp) (fun k => by simpa using hb.1 k) i
                · rw [Fin.sum_univ_castSucc]; simpa using hb.2.1
                · rw [Fin.sum_univ_castSucc]; simpa using hb.2.2
            · let dec : (Fin (m + 2) → ℕ) → (Fin (m + 2) → ℕ) :=
                fun a i => if i = Fin.last (m + 1) then a i - 1 else a i
              refine Finset.card_bij (fun a _ => dec a) ?_ ?_ ?_
              · intro a ha
                simp only [S1, partSet, mem_filter, Fintype.mem_piFinset, mem_range] at ha ⊢
                have hpos : 1 ≤ a (Fin.last (m + 1)) := by omega
                have hsum_dec : ∑ k : Fin (m + 1 + 1), dec a k = n := by
                  have hsum := ha.1.2.1
                  rw [Fin.sum_univ_castSucc] at hsum ⊢
                  have hcast : ∑ k : Fin (m + 1), dec a k.castSucc = ∑ k : Fin (m + 1), a k.castSucc :=
                    Finset.sum_congr rfl fun k _ => by simp [dec, Fin.castSucc_ne_last]
                  rw [hcast, show dec a (Fin.last (m + 1)) = a (Fin.last (m + 1)) - 1 by simp [dec]]; omega
                refine ⟨fun i => Nat.lt_succ_of_le (hsum_dec ▸ Finset.single_le_sum (f := dec a)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), hsum_dec, ?_⟩
                · have hwt := ha.1.2.2
                  rw [Fin.sum_univ_castSucc] at hwt ⊢
                  have hcast : ∑ k : Fin (m + 1), (k.castSucc.1 : ℤ) * (dec a k.castSucc : ℤ) =
                      ∑ k : Fin (m + 1), (k.castSucc.1 : ℤ) * (a k.castSucc : ℤ) :=
                    Finset.sum_congr rfl fun k _ => by simp [dec, Fin.castSucc_ne_last]
                  rw [hcast, show dec a (Fin.last (m + 1)) = a (Fin.last (m + 1)) - 1 by simp [dec],
                    show ((a (Fin.last (m + 1)) - 1 : ℕ) : ℤ) = (a (Fin.last (m + 1)) : ℤ) - 1 from Nat.cast_sub hpos]
                  simp only [Fin.val_last] at hwt ⊢; linarith
              · intro a1 ha1 a2 ha2 h
                simp only [S1, mem_filter] at ha1 ha2
                funext i
                have hi := congrFun h i
                by_cases hlast : i = Fin.last (m + 1)
                · subst hlast; simp only [dec, ↓reduceIte] at hi; omega
                · simpa [dec, hlast] using hi
              · intro b hb
                simp only [S1, partSet, mem_filter, Fintype.mem_piFinset, mem_range] at hb ⊢
                let a : Fin (m + 2) → ℕ := fun i => if i = Fin.last (m + 1) then b i + 1 else b i
                have hb_last_le : b (Fin.last (m + 1)) ≤ n := by
                  have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (m + 1)))
                  omega
                refine ⟨a, ⟨⟨?_, ?_, ?_⟩, by simp [a]⟩, ?_⟩
                · intro i; by_cases hi : i = Fin.last (m + 1)
                  · simp [a, hi]; omega
                  · have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    simp [a, hi]; omega
                · rw [Fin.sum_univ_castSucc]
                  have hcast : ∑ k : Fin (m + 1), a k.castSucc = ∑ k : Fin (m + 1), b k.castSucc :=
                    Finset.sum_congr rfl fun k _ => by simp [a, Fin.castSucc_ne_last]
                  have := hb.2.1; rw [Fin.sum_univ_castSucc] at this
                  rw [hcast, show a (Fin.last (m + 1)) = b (Fin.last (m + 1)) + 1 by simp [a]]; omega
                · rw [Fin.sum_univ_castSucc]
                  have hcast : ∑ k : Fin (m + 1), (k.castSucc.1 : ℤ) * (a k.castSucc : ℤ) =
                      ∑ k : Fin (m + 1), (k.castSucc.1 : ℤ) * (b k.castSucc : ℤ) :=
                    Finset.sum_congr rfl fun k _ => by simp [a, Fin.castSucc_ne_last]
                  have := hb.2.2; rw [Fin.sum_univ_castSucc] at this
                  rw [hcast, show a (Fin.last (m + 1)) = b (Fin.last (m + 1)) + 1 by simp [a]]
                  simp only [Fin.val_last] at this ⊢; push_cast at this ⊢; linarith
                · funext i; by_cases hi : i = Fin.last (m + 1) <;> simp [dec, a, hi]

-- Step 4: Group `weightedSum` by `c = a + b` and prove positivity for `nL > nR`.

private lemma weightedSum_eq_grouped (s uc nL nR : ℕ) (huc : uc < s) :
    OMA.S_mo_486510_c2.weightedSum s uc nL nR =
      ∑ c ∈ partSet uc (nL + nR) ((s - uc : ℕ) : ℤ),
        ∑ i : Fin (uc + 1), (i.1 : ℤ) *
          ∑ a ∈ (vecBox c).filter (fun a => ∑ k, a k = nL), (2 * (a i : ℤ) - (c i : ℤ)) := by
  set M := s - uc
  let P : Finset ((Fin (uc + 1) → ℕ) × (Fin (uc + 1) → ℕ)) :=
    ((Fintype.piFinset fun _ : Fin (uc + 1) => range (nL + 1)) ×ˢ
     (Fintype.piFinset fun _ : Fin (uc + 1) => range (nR + 1))).filter
      fun ab => (∑ k, ab.1 k) = nL ∧ (∑ k, ab.2 k) = nR ∧
        (∑ k, (k.1 : ℤ) * (ab.1 k : ℤ)) + (∑ k, (k.1 : ℤ) * (ab.2 k : ℤ)) = (M : ℤ)
  have hLHS : OMA.S_mo_486510_c2.weightedSum s uc nL nR =
      ∑ ab ∈ P, ((∑ k : Fin (uc + 1), (k.1 : ℤ) * (ab.1 k : ℤ)) -
                 (∑ k : Fin (uc + 1), (k.1 : ℤ) * (ab.2 k : ℤ))) := by
    unfold OMA.S_mo_486510_c2.weightedSum
    have hbu : P = (range (M + 1)).biUnion fun i => partSet uc nL (i : ℤ) ×ˢ partSet uc nR ((M - i : ℕ) : ℤ) := by
      ext ⟨a, b⟩
      simp only [P, partSet, mem_filter, mem_biUnion, mem_product, Fintype.mem_piFinset, mem_range]
      constructor
      · rintro ⟨⟨ha, hb⟩, hsa, hsb, hwt⟩
        have hwa : 0 ≤ ∑ k : Fin (uc + 1), (k.1 : ℤ) * (a k : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
        have hwb : 0 ≤ ∑ k : Fin (uc + 1), (k.1 : ℤ) * (b k : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
        have hnat : ((∑ k : Fin (uc + 1), k.1 * a k : ℕ) : ℤ) = ∑ k : Fin (uc + 1), (k.1 : ℤ) * (a k : ℤ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun _ _ => by push_cast; rfl
        refine ⟨(∑ k : Fin (uc + 1), k.1 * a k), ?_, ⟨ha, hsa, hnat.symm⟩, ⟨hb, hsb, ?_⟩⟩
        · omega
        · have hsub : ((M - ∑ k : Fin (uc + 1), k.1 * a k : ℕ) : ℤ) =
              (M : ℤ) - ((∑ k : Fin (uc + 1), k.1 * a k : ℕ) : ℤ) := Nat.cast_sub (by omega)
          omega
      · rintro ⟨i, hi, ⟨ha, hsa, hwa⟩, ⟨hb, hsb, hwb⟩⟩
        have hsub : ((M - i : ℕ) : ℤ) = (M : ℤ) - (i : ℤ) := Nat.cast_sub (by omega)
        exact ⟨⟨ha, hb⟩, hsa, hsb, by linarith⟩
    rw [hbu, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      dsimp only
      rw [show s - uc = M from rfl, eta_eq_card_partSet nL uc (i : ℤ), eta_eq_card_partSet nR uc ((M - i : ℕ) : ℤ)]
      have hterm : ∑ ab ∈ partSet uc nL (i : ℤ) ×ˢ partSet uc nR ((M - i : ℕ) : ℤ),
          ((∑ k : Fin (uc + 1), (k.1 : ℤ) * (ab.1 k : ℤ)) -
           (∑ k : Fin (uc + 1), (k.1 : ℤ) * (ab.2 k : ℤ))) =
          ∑ _ab ∈ partSet uc nL (i : ℤ) ×ˢ partSet uc nR ((M - i : ℕ) : ℤ),
            ((i : ℤ) - ((M - i : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun ⟨a, b⟩ hab => by
          simp only [mem_product, partSet, mem_filter] at hab
          rw [hab.1.2.2, hab.2.2.2]
      rw [hterm, Finset.sum_const, Finset.card_product]
      push_cast; ring
    · intro i1 _ i2 _ hne
      refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => hne ?_
      simp only [mem_product, partSet, mem_filter] at h1 h2
      have : (i1 : ℤ) = (i2 : ℤ) := h1.1.2.2.symm.trans h2.1.2.2
      exact_mod_cast this
  rw [hLHS]
  let Q : Finset ((Fin (uc + 1) → ℕ) × (Fin (uc + 1) → ℕ)) :=
    (partSet uc (nL + nR) (M : ℤ)).biUnion fun c =>
      ((vecBox c).filter fun a => ∑ k, a k = nL).image fun a => (c, a)
  have hbij : ∑ ab ∈ P, ((∑ k : Fin (uc + 1), (k.1 : ℤ) * (ab.1 k : ℤ)) -
                          (∑ k : Fin (uc + 1), (k.1 : ℤ) * (ab.2 k : ℤ))) =
      ∑ ca ∈ Q, ∑ i : Fin (uc + 1), (i.1 : ℤ) * (2 * (ca.2 i : ℤ) - (ca.1 i : ℤ)) := by
    refine Finset.sum_nbij' (fun ab => (fun k => ab.1 k + ab.2 k, ab.1))
      (fun ca => (ca.2, fun k => ca.1 k - ca.2 k)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [P, Q, partSet, vecBox, mem_filter, mem_biUnion, mem_image, mem_product,
        Fintype.mem_piFinset, mem_range] at hab ⊢
      refine ⟨fun k => a k + b k, ⟨?_, ?_, ?_⟩, a, ⟨?_, hab.2.1⟩, rfl⟩
      · intro k; have h1 := hab.1.1 k; have h2 := hab.1.2 k; dsimp only; omega
      · rw [Finset.sum_add_distrib, hab.2.1, hab.2.2.1]
      · have hwt : ∑ k : Fin (uc + 1), (k.1 : ℤ) * ((a k + b k : ℕ) : ℤ) =
            (∑ k, (k.1 : ℤ) * (a k : ℤ)) + ∑ k, (k.1 : ℤ) * (b k : ℤ) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hwt, hab.2.2.2]
      · intro k; exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    · rintro ⟨c, a⟩ hca
      simp only [P, Q, partSet, vecBox, mem_filter, mem_biUnion, mem_image, mem_product,
        Fintype.mem_piFinset, mem_range] at hca ⊢
      rcases hca with ⟨c', ⟨hc', hsc, hwtc⟩, a', ⟨ha', hsa⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hsum_sub : ∑ j, (c' j - a' j) = nR := by
        have hadd : (∑ j, a' j) + ∑ j, (c' j - a' j) = ∑ j, c' j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by have := ha' j; omega
        omega
      refine ⟨⟨fun k => Nat.lt_succ_of_le (hsa ▸ Finset.single_le_sum (f := a') (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)),
               fun k => Nat.lt_succ_of_le (hsum_sub ▸ Finset.single_le_sum (f := fun j => c' j - a' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))⟩,
              hsa, hsum_sub, ?_⟩
      rw [← Finset.sum_add_distrib]
      calc ∑ k : Fin (uc + 1), ((k.1 : ℤ) * (a' k : ℤ) + (k.1 : ℤ) * ((c' k - a' k : ℕ) : ℤ))
          = ∑ k : Fin (uc + 1), (k.1 : ℤ) * (c' k : ℤ) :=
            Finset.sum_congr rfl fun k _ => by
              have := ha' k
              rw [show ((c' k - a' k : ℕ) : ℤ) = (c' k : ℤ) - (a' k : ℤ) from Nat.cast_sub (by omega)]
              ring
        _ = (M : ℤ) := hwtc
    · rintro ⟨a, b⟩ _; exact Prod.ext rfl (funext fun k => Nat.add_sub_cancel_left (a k) (b k))
    · rintro ⟨c, a⟩ hca
      simp only [Q, vecBox, mem_biUnion, mem_image, mem_filter, Fintype.mem_piFinset, mem_range] at hca
      rcases hca with ⟨_, _, _, ⟨ha, _⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact Prod.ext (funext fun k => Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (ha k))) rfl
    · rintro ⟨a, b⟩ _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [hbij]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
  · intro c1 _ c2 _ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
    simp only [mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
    exact (congrArg Prod.fst heq).symm

private lemma witness_pos (uc nL nR M : ℕ) (huc : 0 < uc) (hnR : 0 < nR) (hgt : nR < nL)
    (hlo : nL ≤ M) (hhi : M ≤ uc * (nL + nR)) :
    ∃ c₀ ∈ partSet uc (nL + nR) (M : ℤ),
      0 < ∑ i : Fin (uc + 1), (i.1 : ℤ) *
        ∑ a ∈ (vecBox c₀).filter (fun a => ∑ k, a k = nL), (2 * (a i : ℤ) - (c₀ i : ℤ)) := by
  set N := nL + nR
  set q := M / N
  set r := M % N
  have hM : M = N * q + r := (Nat.div_add_mod M N).symm
  have hr_lt : r < N := Nat.mod_lt M (by omega)
  by_cases hr0 : r = 0
  · have hq_ge : 1 ≤ q := by
      by_contra h; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h
      have hM0 : M = 0 := by rw [hM, hq0, hr0]; simp
      omega
    have hq_le : q ≤ uc := by
      by_contra h; push Not at h
      have h1 : uc * N < q * N := Nat.mul_lt_mul_of_pos_right h (by omega)
      have h2 : q * N = N * q := mul_comm q N
      omega
    let jq : Fin (uc + 1) := ⟨q, by omega⟩
    let c₀ : Fin (uc + 1) → ℕ := fun i => if i = jq then N else 0
    refine ⟨c₀, ?_, ?_⟩
    · simp only [partSet, mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun i => by by_cases hi : i = jq <;> simp [c₀, hi], ?_, ?_⟩
      · simp [c₀]
      · simp [c₀, jq]; exact_mod_cast (show q * N = M by rw [hM, hr0]; ring)
    · have hinner : ∀ i : Fin (uc + 1), i ≠ jq →
          ∑ a ∈ (vecBox c₀).filter (fun a => ∑ k, a k = nL), (2 * (a i : ℤ) - (c₀ i : ℤ)) = 0 := by
        intro i hi
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [mem_filter, vecBox, Fintype.mem_piFinset, mem_range] at ha
        have hci : c₀ i = 0 := by simp [c₀, hi]
        have hai : a i = 0 := by have := ha.1 i; omega
        simp [hci, hai]
      rw [Finset.sum_eq_single jq (fun i _ hi => by rw [hinner i hi, mul_zero])
            (fun h => absurd (Finset.mem_univ jq) h)]
      let a₀ : Fin (uc + 1) → ℕ := fun i => if i = jq then nL else 0
      have huniq : (vecBox c₀).filter (fun a => ∑ k, a k = nL) = {a₀} := by
        ext a; simp only [mem_filter, vecBox, Fintype.mem_piFinset, mem_range, mem_singleton]
        constructor
        · rintro ⟨ha, hsum⟩
          have hzero : ∀ i, i ≠ jq → a i = 0 := fun i hi => by
            have := ha i; simp [c₀, hi] at this; omega
          funext i
          by_cases hi : i = jq
          · simp only [a₀, hi, ↓reduceIte]
            have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ jq)
            have hrest : ∑ k ∈ Finset.univ.erase jq, a k = 0 :=
              Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_erase.mp hk).1
            omega
          · simp [a₀, hi, hzero i hi]
        · intro h; subst h
          exact ⟨fun i => by by_cases hi : i = jq <;> simp [a₀, c₀, hi] <;> omega, by simp [a₀]⟩
      rw [huniq, Finset.sum_singleton]
      simp only [a₀, c₀, jq, ↓reduceIte]
      have hq_pos_z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_ge
      have hdiff_z : (0 : ℤ) < (nL : ℤ) - (nR : ℤ) := by omega
      have : (2 * (nL : ℤ) - (N : ℤ)) = (nL : ℤ) - (nR : ℤ) := by dsimp only [N]; push_cast; ring
      rw [this]; nlinarith only [hq_pos_z, hdiff_z]
  · have hq_lt : q < uc := by
      by_contra h; push Not at h
      have h1 : uc * N ≤ q * N := Nat.mul_le_mul_right N h
      have h2 : q * N = N * q := mul_comm q N
      omega
    let jq : Fin (uc + 1) := ⟨q, by omega⟩
    let jq1 : Fin (uc + 1) := ⟨q + 1, by omega⟩
    have hjne : jq ≠ jq1 := fun h => by
      have := congrArg Fin.val h; dsimp only [jq, jq1] at this; omega
    let c₀ : Fin (uc + 1) → ℕ := fun i => if i = jq then N - r else if i = jq1 then r else 0
    have hc_sum : ∑ i : Fin (uc + 1), c₀ i = N := by
      have h1 := Finset.add_sum_erase Finset.univ c₀ (Finset.mem_univ jq)
      have h2 := Finset.add_sum_erase (Finset.univ.erase jq) c₀ (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
      have hrest : ∑ i ∈ (Finset.univ.erase jq).erase jq1, c₀ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne1 : i ≠ jq1 := (Finset.mem_erase.mp hi).1
          have hne0 : i ≠ jq := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [c₀, hne0, hne1]
      rw [← h1, ← h2, hrest, show c₀ jq = N - r by simp [c₀],
        show c₀ jq1 = r by simp [c₀, hjne.symm]]; omega
    have hc_wt : ∑ i : Fin (uc + 1), (i.1 : ℤ) * (c₀ i : ℤ) = (M : ℤ) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin (uc + 1) => (i.1 : ℤ) * (c₀ i : ℤ)) (Finset.mem_univ jq)
      have h2 := Finset.add_sum_erase (Finset.univ.erase jq) (fun i : Fin (uc + 1) => (i.1 : ℤ) * (c₀ i : ℤ))
        (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
      have hrest : ∑ i ∈ (Finset.univ.erase jq).erase jq1, (i.1 : ℤ) * (c₀ i : ℤ) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne1 : i ≠ jq1 := (Finset.mem_erase.mp hi).1
          have hne0 : i ≠ jq := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [c₀, hne0, hne1]
      rw [← h1, ← h2, hrest, show c₀ jq = N - r by simp [c₀],
        show c₀ jq1 = r by simp [c₀, hjne.symm]]
      dsimp only [jq, jq1]
      have hsub : ((N - r : ℕ) : ℤ) = (N : ℤ) - (r : ℤ) := Nat.cast_sub (by omega)
      rw [hsub]; push_cast
      have hMz : (M : ℤ) = (N : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hM
      linarith only [hMz]
    refine ⟨c₀, ?_, ?_⟩
    · simp only [partSet, mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun i => by
        dsimp only [c₀]
        split_ifs <;> omega, hc_sum, hc_wt⟩
    · let S := (vecBox c₀).filter fun a => ∑ k, a k = nL
      have hswap : ∑ i : Fin (uc + 1), (i.1 : ℤ) * ∑ a ∈ S, (2 * (a i : ℤ) - (c₀ i : ℤ)) =
          (q : ℤ) * ((nL : ℤ) - (nR : ℤ)) * (S.card : ℤ) +
            ∑ a ∈ S, (2 * (a jq1 : ℤ) - (r : ℤ)) := by
        calc ∑ i : Fin (uc + 1), (i.1 : ℤ) * ∑ a ∈ S, (2 * (a i : ℤ) - (c₀ i : ℤ))
            = ∑ a ∈ S, ∑ i : Fin (uc + 1), (i.1 : ℤ) * (2 * (a i : ℤ) - (c₀ i : ℤ)) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          _ = ∑ a ∈ S, ((q : ℤ) * ((nL : ℤ) - (nR : ℤ)) + (2 * (a jq1 : ℤ) - (r : ℤ))) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              simp only [S, mem_filter, vecBox, Fintype.mem_piFinset, mem_range] at ha
              have hzero : ∀ i, i ≠ jq → i ≠ jq1 → a i = 0 := fun i h0 h1 => by
                have := ha.1 i; simp [c₀, h0, h1] at this; omega
              have h1 := Finset.add_sum_erase Finset.univ
                (fun i : Fin (uc + 1) => (i.1 : ℤ) * (2 * (a i : ℤ) - (c₀ i : ℤ))) (Finset.mem_univ jq)
              have h2 := Finset.add_sum_erase (Finset.univ.erase jq)
                (fun i : Fin (uc + 1) => (i.1 : ℤ) * (2 * (a i : ℤ) - (c₀ i : ℤ)))
                (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
              have hrest : ∑ i ∈ (Finset.univ.erase jq).erase jq1,
                  (i.1 : ℤ) * (2 * (a i : ℤ) - (c₀ i : ℤ)) = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hne1 : i ≠ jq1 := (Finset.mem_erase.mp hi).1
                  have hne0 : i ≠ jq := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  simp [c₀, hne0, hne1, hzero i hne0 hne1]
              have hs1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ jq)
              have hs2 := Finset.add_sum_erase (Finset.univ.erase jq) a
                (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
              have hsr : ∑ i ∈ (Finset.univ.erase jq).erase jq1, a i = 0 :=
                Finset.sum_eq_zero fun i hi =>
                  hzero i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
              have hsum_ab : a jq + a jq1 = nL := by
                have := ha.2; rw [← hs1, ← hs2, hsr, add_zero] at this; exact this
              rw [← h1, ← h2, hrest, show c₀ jq = N - r by simp [c₀],
                show c₀ jq1 = r by simp [c₀, hjne.symm]]
              dsimp only [jq, jq1]
              have hsub : ((N - r : ℕ) : ℤ) = (N : ℤ) - (r : ℤ) := Nat.cast_sub (by omega)
              have hN : (N : ℤ) = (nL : ℤ) + (nR : ℤ) := by dsimp only [N]; push_cast; rfl
              have habz : (a jq : ℤ) + (a jq1 : ℤ) = (nL : ℤ) := by exact_mod_cast hsum_ab
              rw [hsub, hN]; push_cast; nlinarith only [habz]
          _ = (q : ℤ) * ((nL : ℤ) - (nR : ℤ)) * (S.card : ℤ) +
                ∑ a ∈ S, (2 * (a jq1 : ℤ) - (r : ℤ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const]; push_cast; ring
      rw [hswap]
      have hterm2_nn : 0 ≤ ∑ a ∈ S, (2 * (a jq1 : ℤ) - (r : ℤ)) := by
        simpa [c₀, hjne.symm] using coord_split_nonneg c₀ nL nR hgt hc_sum jq1
      by_cases hq0 : q = 0
      · -- Subcase `q = 0`: `r = M`, `nL ≤ r < N`, show `∑_{a ∈ S} (2 * a jq1 - r) > 0`!
        rw [hq0]; simp only [Nat.cast_zero, zero_mul, zero_add]
        have hr_eq : r = M := by rw [hq0] at hM; omega
        let f : ℤ → ℕ := fun t => if 0 ≤ t ∧ t ≤ ((N - r : ℕ) : ℤ) then 1 else 0
        have hf_sym : SymUni f (N - r) := by
          refine ⟨fun t => by dsimp only [f]; split_ifs <;> omega,
                  fun x y hxy hy => by dsimp only [f]; split_ifs <;> omega,
                  fun t ht => by dsimp only [f]; exact if_neg (by omega)⟩
        have hsum_eq_coeff : ∑ a ∈ S, (2 * (a jq1 : ℤ) - (r : ℤ)) = coeffSum r f (nL : ℤ) := by
          have hbu : S = (range (r + 1)).biUnion fun j => S.filter fun a => a jq1 = j := by
            ext a; simp only [mem_biUnion, mem_filter, mem_range, S, vecBox, Fintype.mem_piFinset]
            constructor
            · intro h; refine ⟨a jq1, by have := h.1 jq1; simp [c₀, hjne.symm] at this; omega, h, rfl⟩
            · rintro ⟨j, _, h, _⟩; exact h
          conv_lhs => rw [hbu]
          rw [Finset.sum_biUnion]
          · rw [coeffSum]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [mem_range] at hj
            have hc1 : ∑ a ∈ S.filter (fun a => a jq1 = j), (2 * (a jq1 : ℤ) - (r : ℤ)) =
                (2 * (j : ℤ) - (r : ℤ)) * ((S.filter fun a => a jq1 = j).card : ℤ) := by
              calc ∑ a ∈ S.filter (fun a => a jq1 = j), (2 * (a jq1 : ℤ) - (r : ℤ))
                  = ∑ _a ∈ S.filter (fun a => a jq1 = j), (2 * (j : ℤ) - (r : ℤ)) :=
                    Finset.sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
                _ = (2 * (j : ℤ) - (r : ℤ)) * ((S.filter fun a => a jq1 = j).card : ℤ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hc1]; congr 1
            by_cases hok : j ≤ nL ∧ nL - j ≤ N - r
            · have hf1 : f ((nL : ℤ) - (j : ℤ)) = 1 := if_pos (by omega)
              let aw : Fin (uc + 1) → ℕ := fun i => if i = jq then nL - j else if i = jq1 then j else 0
              have huniq : S.filter (fun a => a jq1 = j) = {aw} := by
                ext a; simp only [S, mem_filter, vecBox, Fintype.mem_piFinset, mem_range, mem_singleton]
                constructor
                · rintro ⟨⟨ha, hsum⟩, haj⟩
                  have hz : ∀ i, i ≠ jq → i ≠ jq1 → a i = 0 := fun i h0 h1 => by
                    have := ha i; simp [c₀, h0, h1] at this; omega
                  have hs1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ jq)
                  have hs2 := Finset.add_sum_erase (Finset.univ.erase jq) a
                    (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
                  have hsr : ∑ i ∈ (Finset.univ.erase jq).erase jq1, a i = 0 :=
                    Finset.sum_eq_zero fun i hi =>
                      hz i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
                  funext i
                  by_cases h0 : i = jq
                  · simp [aw, h0]; omega
                  · by_cases h1 : i = jq1
                    · simp [aw, h1, hjne.symm, haj]
                    · simp [aw, h0, h1, hz i h0 h1]
                · intro h; subst h
                  refine ⟨⟨fun i => by dsimp only [aw, c₀]; split_ifs <;> omega,
                    ?_⟩, by simp [aw, hjne.symm]⟩
                  have hs1 := Finset.add_sum_erase Finset.univ aw (Finset.mem_univ jq)
                  have hs2 := Finset.add_sum_erase (Finset.univ.erase jq) aw
                    (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
                  have hsr : ∑ i ∈ (Finset.univ.erase jq).erase jq1, aw i = 0 :=
                    Finset.sum_eq_zero fun i hi => by
                      simp [aw, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
                  rw [← hs1, ← hs2, hsr, show aw jq = nL - j by simp [aw],
                    show aw jq1 = j by simp [aw, hjne.symm]]; omega
              rw [huniq, card_singleton, hf1]
            · have hf0 : f ((nL : ℤ) - (j : ℤ)) = 0 := if_neg (by omega)
              have hemp : S.filter (fun a => a jq1 = j) = ∅ := by
                refine Finset.filter_eq_empty_iff.mpr fun a ha haj => hok ?_
                simp only [S, mem_filter, vecBox, Fintype.mem_piFinset, mem_range] at ha
                have hz : ∀ i, i ≠ jq → i ≠ jq1 → a i = 0 := fun i h0 h1 => by
                  have := ha.1 i; simp [c₀, h0, h1] at this; omega
                have hs1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ jq)
                have hs2 := Finset.add_sum_erase (Finset.univ.erase jq) a
                  (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
                have hsr : ∑ i ∈ (Finset.univ.erase jq).erase jq1, a i = 0 :=
                  Finset.sum_eq_zero fun i hi =>
                    hz i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
                have hb0 := ha.1 jq; simp [c₀] at hb0
                omega
              rw [hemp, card_empty, hf0]
          · intro j1 _ j2 _ hne
            refine Finset.disjoint_left.mpr fun a h1 h2 => hne ?_
            simp only [mem_filter] at h1 h2; exact h1.2.symm.trans h2.2
        rw [hsum_eq_coeff]
        have h2 := two_mul_coeffSum r f (nL : ℤ)
        have hgt_r : (r : ℤ) + ((N - r : ℕ) : ℤ) < 2 * (nL : ℤ) := by omega
        have hmem_nL : nL ∈ range (r + 1) := mem_range.mpr (by omega)
        have hterm_pos : 0 < (2 * (nL : ℤ) - (r : ℤ)) *
            ((f ((nL : ℤ) - (nL : ℤ)) : ℤ) - (f ((nL : ℤ) - (r : ℤ) + (nL : ℤ)) : ℤ)) := by
          have hf1 : f ((nL : ℤ) - (nL : ℤ)) = 1 := if_pos (by omega)
          have hf2 : f ((nL : ℤ) - (r : ℤ) + (nL : ℤ)) = 0 := if_neg (by omega)
          rw [hf1, hf2]; norm_num; omega
        have hle_sum : (2 * (nL : ℤ) - (r : ℤ)) *
            ((f ((nL : ℤ) - (nL : ℤ)) : ℤ) - (f ((nL : ℤ) - (r : ℤ) + (nL : ℤ)) : ℤ)) ≤
            ∑ j ∈ range (r + 1), (2 * (j : ℤ) - (r : ℤ)) *
              ((f ((nL : ℤ) - (j : ℤ)) : ℤ) - (f ((nL : ℤ) - (r : ℤ) + (j : ℤ)) : ℤ)) :=
          Finset.single_le_sum (fun j hj => coeffSum_term_nonneg hf_sym hgt_r j
            (by simp only [mem_range] at hj; omega)) hmem_nL
        linarith
      · -- Subcase `q ≥ 1`: `S` is nonempty, so `q * (nL - nR) * S.card > 0`!
        have hne_S : S.Nonempty := by
          let j := min r nL
          let aw : Fin (uc + 1) → ℕ := fun i => if i = jq then nL - j else if i = jq1 then j else 0
          refine ⟨aw, ?_⟩
          simp only [S, mem_filter, vecBox, Fintype.mem_piFinset, mem_range]
          refine ⟨fun i => by dsimp only [aw, c₀]; split_ifs <;> omega, ?_⟩
          have hs1 := Finset.add_sum_erase Finset.univ aw (Finset.mem_univ jq)
          have hs2 := Finset.add_sum_erase (Finset.univ.erase jq) aw
            (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jq1⟩)
          have hsr : ∑ i ∈ (Finset.univ.erase jq).erase jq1, aw i = 0 :=
            Finset.sum_eq_zero fun i hi => by
              simp [aw, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
          rw [← hs1, ← hs2, hsr, show aw jq = nL - j by simp [aw],
            show aw jq1 = j by simp [aw, hjne.symm]]; omega
        have hcard_pos : 0 < S.card := Finset.card_pos.mpr hne_S
        have hpos1 : 0 < (q : ℤ) * ((nL : ℤ) - (nR : ℤ)) * (S.card : ℤ) :=
          mul_pos (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hq0) (by omega)) (by exact_mod_cast hcard_pos)
        linarith

private lemma weightedSum_pos (s uc nL nR : ℕ) (huc : 0 < uc) (hlts : uc < s)
    (hnR : 0 < nR) (hgt : nR < nL) (hnL_le : nL ≤ s - uc) (hhi : s - uc ≤ uc * (nL + nR)) :
    0 < OMA.S_mo_486510_c2.weightedSum s uc nL nR := by
  rw [weightedSum_eq_grouped s uc nL nR hlts]
  obtain ⟨c₀, hc₀_mem, hc₀_pos⟩ := witness_pos uc nL nR (s - uc) huc hnR hgt hnL_le hhi
  have hle := Finset.single_le_sum
    (f := fun c => ∑ i : Fin (uc + 1), (i.1 : ℤ) *
      ∑ a ∈ (vecBox c).filter (fun a => ∑ k, a k = nL), (2 * (a i : ℤ) - (c i : ℤ)))
    (fun c hc => Finset.sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _)
        (coord_split_nonneg c nL nR hgt (mem_filter.mp hc).2.1 i))
    hc₀_mem
  linarith

private lemma weightedSum_antisymm (s uc nL nR : ℕ) :
    OMA.S_mo_486510_c2.weightedSum s uc nL nR = - OMA.S_mo_486510_c2.weightedSum s uc nR nL := by
  unfold OMA.S_mo_486510_c2.weightedSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun i => s - uc - i) (fun i => s - uc - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_range] at hi; omega
  · intro i hi; simp only [mem_range] at hi; omega
  · intro i hi; simp only [mem_range] at hi
    rw [show s - uc - (s - uc - i) = i by omega]
    ring

end OMA.P_mo_486510_c2

theorem OMA.solution : type_of% @OMA.S_mo_486510_c2.main := by
  intro s uc nL nR huc hlts _hnL hnL_le hnR _hnR_le hhi
  rcases lt_trichotomy nL nR with hlt | heq | hgt
  · have hpos : 0 < OMA.S_mo_486510_c2.weightedSum s uc nR nL :=
      OMA.P_mo_486510_c2.weightedSum_pos s uc nR nL huc hlts _hnL hlt _hnR_le (by rw [add_comm]; exact hhi)
    have hneg : OMA.S_mo_486510_c2.weightedSum s uc nL nR < 0 := by
      rw [OMA.P_mo_486510_c2.weightedSum_antisymm]; omega
    rw [Int.sign_eq_neg_one_of_neg hneg, Int.sign_eq_neg_one_of_neg (by omega)]
  · subst heq
    have h0 : OMA.S_mo_486510_c2.weightedSum s uc nL nL = 0 := by
      have := OMA.P_mo_486510_c2.weightedSum_antisymm s uc nL nL; omega
    simp [h0]
  · have hpos : 0 < OMA.S_mo_486510_c2.weightedSum s uc nL nR :=
      OMA.P_mo_486510_c2.weightedSum_pos s uc nL nR huc hlts hnR hgt hnL_le hhi
    rw [Int.sign_eq_one_of_pos hpos, Int.sign_eq_one_of_pos (by omega)]
