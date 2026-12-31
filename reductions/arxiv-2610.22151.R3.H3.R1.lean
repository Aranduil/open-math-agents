import OMAReductions.R_arxiv_2610_22151_R3

-- Credit: formalizes Cesi (2010) weighted octopus inequality, Caputo-Liggett-Richthammer (2010) Aldous spectral gap proof, and Alon (arXiv:2610.22151) K_4-peeling reduction.

/-!
Reduction of `OMA.R_arxiv_2610_22151_R3.H3` (Alon, arXiv:2610.22151, Conjecture 1.5
for shapes `τ` with `τ_1 ≥ 3`).

Proved unconditionally here:
1. Aldous' spectral gap conjecture (`σ = (n-1, 1)`), with the stronger constant `1`,
   via Cesi's weighted octopus inequality (`M_3^2 = 12 M_3`, `M_4^2 = 24 M_4`) and
   Caputo-Liggett-Richthammer induction on `ℝ[S_n]` using explicit 1-card marginal
   projections (zero branching rule, zero spectral theorem).
2. All diagonal and small-`n` cases (`σ = τ`, `n ≤ 4`, `τ_1 ≥ n - 1`).
3. `K_4`-peeling (`Lemma 3.3`): whenever `σ` has at most 2 rows and `τ_1 = 3`,
   `K_4` is a `(2/3)`-reducing graph (`L_{K_4} ≤ 6` on 2-row tabloids via an explicit
   sum-of-squares identity, and `L_{K_4} ≥ 4` on `specht τ` via pigeonhole and the
   exact `S_4` orthogonal decomposition `24 (2 - C_4) + 4 = 4 P_{22} + 6 P_{211} + 8 SGN`).
4. Passage to integer weights (preserving `K_4`-free support when `τ_1 = 3`, and
   strictly positive integer weights in the remaining cases).

Remaining hypotheses:
- `H1`: 2-row `σ`, `τ_1 = 3`, `5 ≤ n`, `σ_1 ≤ n - 2`, `σ ≠ τ`, `K_4`-free `ℕ` weights
- `H2`: 2-row `σ`, `4 ≤ τ_1 ≤ n - 2`, `6 ≤ n`, `σ_1 ≤ n - 2`, `σ ≠ τ`, positive `ℕ` weights
- `H3`: `≥ 3`-row `σ`, `3 ≤ τ_1 ≤ n - 2`, `6 ≤ n`, `σ_1 ≤ n - 2`, `σ ≠ τ`, positive `ℕ` weights
-/

namespace OMA.R_arxiv_2610_22151_R3_H3_R1

open OMA.S_arxiv_2610_22151 Finset
open private Rows Boxes Tabloid isPartition dominates polytabloid specht energy minEigenvalue
  from OMAStatements.S_arxiv_2610_22151
open scoped BigOperators Classical

/-! Section 1: Basic energy lemmas and integer-rate reduction -/

private lemma tab_swap_energy_eq {n : ℕ} (x : Tabloid n → ℝ) (i j : Fin n) :
    (∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j))) =
    (1 / 2 : ℝ) * ∑ tab : Tabloid n, (x tab - x (tab ∘ Equiv.swap i j)) ^ 2 := by
  have hswap : (∑ tab : Tabloid n, x (tab ∘ Equiv.swap i j) *
      (x (tab ∘ Equiv.swap i j) - x tab)) =
      ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j)) := by
    let e : Tabloid n ≃ Tabloid n := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _)
    refine (sum_congr rfl fun tab _ => ?_).trans
      (Equiv.sum_comp e (fun tab => x tab * (x tab - x (tab ∘ Equiv.swap i j))))
    have h1 : e tab = tab ∘ Equiv.swap i j := rfl
    have h2 : e tab ∘ Equiv.swap i j = tab := by funext k; simp [e]
    rw [h2, h1]
  have hsum : (∑ tab : Tabloid n, (x tab - x (tab ∘ Equiv.swap i j)) ^ 2) =
      (∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j))) +
      (∑ tab : Tabloid n, x (tab ∘ Equiv.swap i j) * (x (tab ∘ Equiv.swap i j) - x tab)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith

private lemma tab_swap_energy_bounds {n : ℕ} (x : Tabloid n → ℝ) (i j : Fin n) :
    0 ≤ (∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j))) ∧
    (∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j))) ≤
      2 * ∑ tab : Tabloid n, (x tab) ^ 2 := by
  have heq := tab_swap_energy_eq x i j
  constructor
  · rw [heq]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  · have hinv : (∑ tab : Tabloid n, (x (tab ∘ Equiv.swap i j)) ^ 2) =
        ∑ tab : Tabloid n, (x tab) ^ 2 := by
      let e : Tabloid n ≃ Tabloid n := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _)
      refine (Equiv.sum_comp e (fun tab => (x tab) ^ 2)).symm.trans
        (sum_congr rfl fun tab _ => ?_) |>.symm
      have : e tab = tab ∘ Equiv.swap i j := by funext k; simp [e]
      rw [this]
    have hle : (∑ tab : Tabloid n, (x tab - x (tab ∘ Equiv.swap i j)) ^ 2) ≤
        2 * ((∑ tab : Tabloid n, (x tab) ^ 2) +
             (∑ tab : Tabloid n, (x (tab ∘ Equiv.swap i j)) ^ 2)) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun tab _ => by nlinarith [sq_nonneg (x tab + x (tab ∘ Equiv.swap i j))]
    linarith

private lemma energy_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) (x : Tabloid n → ℝ) :
    0 ≤ energy w x := by
  unfold energy
  refine sum_nonneg fun i _ => sum_nonneg fun j hj => ?_
  exact mul_nonneg (hw i j (mem_filter.mp hj).2) (tab_swap_energy_bounds x i j).1

private lemma norm_sq_pos_of_ne_zero {n : ℕ} {x : Tabloid n → ℝ} (hx : x ≠ 0) :
    0 < ∑ tab : Tabloid n, (x tab) ^ 2 := by
  have ⟨tab, htab⟩ : ∃ tab : Tabloid n, x tab ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero htab)
    (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ tab))

private lemma has_trial {n : ℕ} {s : Rows n} (hs : isPartition s) :
    ∃ x ∈ specht s, x ≠ 0 := by
  have bound (i : Fin n) : s i ≤ n := hs.2 ▸ single_le_sum (f := s)
    (fun k _ => Nat.zero_le _) (mem_univ i)
  let b : Boxes s ≃ (Σ i : Fin n, Fin (s i)) :=
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2.val, z.property⟩⟩
      invFun := fun z => ⟨(z.1, ⟨z.2.val, lt_of_lt_of_le z.2.isLt (bound _)⟩), z.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let T : Boxes s ≃ Fin n := b.trans (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hs.2))
  let row := fun i : Fin n => (T.symm i).val.1
  let col := fun i : Fin n => (T.symm i).val.2
  refine ⟨polytabloid T, Submodule.subset_span ⟨T, rfl⟩, ?_⟩
  have one : polytabloid T row = 1 := by
    change (∑ g ∈ univ.filter (fun g : Equiv.Perm (Fin n) => ∀ k, col (g k) = col k),
      if row = (fun k => row (g.symm k)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0) = 1
    rw [sum_eq_single (1 : Equiv.Perm (Fin n))]
    · rw [if_pos (by funext k; rfl)]; simp
    · intro g hg hne
      have hcol : ∀ k, col (g k) = col k := (mem_filter.mp hg).2
      rw [if_neg]
      intro hrow
      apply hne
      ext k
      have h1 : (T.symm (g.symm k)).val = (T.symm k).val := by
        apply Prod.ext
        · exact (congrFun hrow k).symm
        · have hc := hcol (g.symm k)
          simpa [col] using hc.symm
      have h2 : g.symm k = k := T.symm.injective (Subtype.ext h1)
      have h3 : k = g k := by simpa using congrArg g h2
      exact congrArg Fin.val h3.symm
    · intro hnot
      have h1mem : (1 : Equiv.Perm (Fin n)) ∈
          univ.filter (fun g : Equiv.Perm (Fin n) => ∀ k, col (g k) = col k) :=
        mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩
      exact (hnot h1mem).elim
  intro hz
  have h0 : polytabloid T row = 0 := congrFun hz row
  linarith

private lemma rayleigh_set_nonempty {n : ℕ} {s : Rows n} (hs : isPartition s)
    (w : Fin n → Fin n → ℝ) :
    {r | ∃ x ∈ specht s, x ≠ 0 ∧ r = energy w x / (∑ tab : Tabloid n, (x tab) ^ 2)}.Nonempty := by
  obtain ⟨x, hx, hne⟩ := has_trial hs
  exact ⟨_, x, hx, hne, rfl⟩

private lemma rayleigh_set_bddBelow {n : ℕ} (s : Rows n) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) :
    BddBelow {r | ∃ x ∈ specht s, x ≠ 0 ∧ r = energy w x / (∑ tab : Tabloid n, (x tab) ^ 2)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, hne, rfl⟩
  exact div_nonneg (energy_nonneg w hw x) (norm_sq_pos_of_ne_zero hne).le

private lemma le_minEigenvalue_of_forall {n : ℕ} {s : Rows n} (hs : isPartition s)
    (w : Fin n → Fin n → ℝ) (c : ℝ)
    (h : ∀ x ∈ specht s, c * (∑ tab : Tabloid n, (x tab) ^ 2) ≤ energy w x) :
    c ≤ minEigenvalue s w := by
  unfold minEigenvalue
  refine le_csInf (rayleigh_set_nonempty hs w) ?_
  rintro _ ⟨x, hx, hne, rfl⟩
  exact (le_div_iff₀ (norm_sq_pos_of_ne_zero hne)).mpr (h x hx)

private lemma minEigenvalue_le_of_mem {n : ℕ} {s : Rows n}
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {x : Tabloid n → ℝ} (hx : x ∈ specht s) (hne : x ≠ 0) :
    minEigenvalue s w ≤ energy w x / (∑ tab : Tabloid n, (x tab) ^ 2) :=
  csInf_le (rayleigh_set_bddBelow s w hw) ⟨x, hx, hne, rfl⟩

private lemma minEigenvalue_mul_norm_le {n : ℕ} {s : Rows n}
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {x : Tabloid n → ℝ} (hx : x ∈ specht s) :
    minEigenvalue s w * (∑ tab : Tabloid n, (x tab) ^ 2) ≤ energy w x := by
  by_cases hne : x = 0
  · subst hne; simp [energy]
  · exact (le_div_iff₀ (norm_sq_pos_of_ne_zero hne)).mp (minEigenvalue_le_of_mem w hw hx hne)

private lemma integer_rates_gen {n : ℕ} {σ τ : Rows n}
    (hσ : isPartition σ) (hτ : isPartition τ)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (keepZero : Bool)
    (test : ∀ a : Fin n → Fin n → ℕ,
      (if keepZero then ∀ i j, i < j → (0 < a i j ↔ 0 < w i j)
       else ∀ i j, i < j → 0 < a i j) →
      (2 / 3 : ℝ) * minEigenvalue σ (fun i j => (a i j : ℝ)) ≤
        minEigenvalue τ (fun i j => (a i j : ℝ))) :
    (2 / 3 : ℝ) * minEigenvalue σ w ≤ minEigenvalue τ w := by
  let L := minEigenvalue σ w
  unfold minEigenvalue
  refine le_csInf (rayleigh_set_nonempty hτ w) ?_
  rintro _ ⟨t, ht, htn, rfl⟩
  change (2 / 3 : ℝ) * L ≤ energy w t / (∑ tab : Tabloid n, (t tab) ^ 2)
  by_contra! hgap
  set δ := (2 / 3 : ℝ) * L - energy w t / (∑ tab : Tabloid n, (t tab) ^ 2)
  have hδ : 0 < δ := sub_pos.mpr hgap
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * ((n * n : ℕ) : ℝ) / δ)
  let a (i j : Fin n) : ℕ :=
    if keepZero ∧ w i j = 0 then 0 else ⌈(m : ℝ) * w i j⌉₊ + 1
  have hcond : if keepZero then ∀ i j, i < j → (0 < a i j ↔ 0 < w i j)
      else ∀ i j, i < j → 0 < a i j := by
    cases keepZero
    · simp [a]
    · simp only [↓reduceIte, a, true_and]
      intro i j hij
      by_cases hz : w i j = 0
      · simp [hz]
      · have hp : 0 < w i j := lt_of_le_of_ne (hw i j hij) (Ne.symm hz)
        simp [hz, hp]
  have hlow : ∀ i j, i < j → (m : ℝ) * w i j ≤ (a i j : ℝ) := by
    intro i j hij
    dsimp [a]
    split_ifs with h
    · simp [h.2]
    · push_cast; linarith [Nat.le_ceil ((m : ℝ) * w i j)]
  have hhigh : ∀ i j, i < j → (a i j : ℝ) ≤ (m : ℝ) * w i j + 2 := by
    intro i j hij
    dsimp [a]
    split_ifs with h
    · simp [h.2]
    · push_cast
      linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg m) (hw i j hij))]
  have ha_nn : ∀ i j, i < j → (0 : ℝ) ≤ (a i j : ℝ) := fun _ _ _ => Nat.cast_nonneg _
  have hll : (m : ℝ) * L ≤ minEigenvalue σ (fun i j => (a i j : ℝ)) := by
    refine le_minEigenvalue_of_forall hσ _ _ fun x hx => ?_
    have h1 := mul_le_mul_of_nonneg_left (minEigenvalue_mul_norm_le w hw hx) (Nat.cast_nonneg m)
    have h2 : (m : ℝ) * L * (∑ tab : Tabloid n, (x tab) ^ 2) ≤ (m : ℝ) * energy w x := by
      linarith
    refine h2.trans ?_
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlow i j (mem_filter.mp hj).2)
      (tab_swap_energy_bounds x i j).1
  have hpt := norm_sq_pos_of_ne_zero htn
  have htt := minEigenvalue_le_of_mem (fun i j => (a i j : ℝ)) ha_nn ht htn
  have hru : energy (fun i j => (a i j : ℝ)) t / (∑ tab : Tabloid n, (t tab) ^ 2) ≤
      (m : ℝ) * (energy w t / (∑ tab : Tabloid n, (t tab) ^ 2)) + 4 * ((n * n : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpt]
    have hsum : energy (fun i j => (a i j : ℝ)) t ≤
        (m : ℝ) * energy w t + 4 * ((n * n : ℕ) : ℝ) * (∑ tab : Tabloid n, (t tab) ^ 2) := by
      have hterm : energy (fun i j => (a i j : ℝ)) t ≤
          ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
            ((m : ℝ) * w i j * (∑ tab : Tabloid n, t tab * (t tab - t (tab ∘ Equiv.swap i j))) +
              4 * (∑ tab : Tabloid n, (t tab) ^ 2)) := by
        unfold energy
        refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
        have ⟨h0, h2⟩ := tab_swap_energy_bounds t i j
        have hh := mul_le_mul_of_nonneg_right (hhigh i j (mem_filter.mp hj).2) h0
        linarith
      have hcard : (∑ i : Fin n, ∑ _j ∈ univ.filter (fun j : Fin n => i < j),
          (4 * ∑ tab : Tabloid n, (t tab) ^ 2)) ≤
          4 * ((n * n : ℕ) : ℝ) * (∑ tab : Tabloid n, (t tab) ^ 2) := by
        calc
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4 * ∑ tab : Tabloid n, (t tab) ^ 2) :=
            sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => mul_nonneg (by norm_num) hpt.le)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hsplit : (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
            ((m : ℝ) * w i j * (∑ tab : Tabloid n, t tab * (t tab - t (tab ∘ Equiv.swap i j))) +
              4 * (∑ tab : Tabloid n, (t tab) ^ 2))) =
          (m : ℝ) * energy w t +
          ∑ i : Fin n, ∑ _j ∈ univ.filter (fun j : Fin n => i < j),
            (4 * ∑ tab : Tabloid n, (t tab) ^ 2) := by
        unfold energy
        simp_rw [sum_add_distrib, mul_sum, mul_assoc]
      linarith
    have hsimp : ((m : ℝ) * (energy w t / (∑ tab : Tabloid n, (t tab) ^ 2)) +
        4 * ((n * n : ℕ) : ℝ)) * (∑ tab : Tabloid n, (t tab) ^ 2) =
        (m : ℝ) * energy w t + 4 * ((n * n : ℕ) : ℝ) * (∑ tab : Tabloid n, (t tab) ^ 2) := by
      field_simp [hpt.ne']
    linarith
  have htest := test a hcond
  have hcontra := (div_lt_iff₀ hδ).mp hm
  dsimp only [δ] at hcontra
  nlinarith only [hcontra, hru, htt, htest, hll]

/-! Section 2: Cesi's weighted octopus inequality on `Equiv.Perm (Fin n) → ℝ` -/

private abbrev PVec (n : ℕ) := Equiv.Perm (Fin n) → ℝ

private def pLinAct {n : ℕ} (g : Equiv.Perm (Fin n)) : PVec n →ₗ[ℝ] PVec n where
  toFun F π := F (g⁻¹ * π)
  map_add' F G := by funext π; simp
  map_smul' c F := by funext π; simp

private lemma pLinAct_one {n : ℕ} : pLinAct (1 : Equiv.Perm (Fin n)) = LinearMap.id := by
  apply LinearMap.ext; intro F; funext π; simp [pLinAct]

private lemma pLinAct_mul {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    pLinAct (g * h) = (pLinAct g).comp (pLinAct h) := by
  apply LinearMap.ext; intro F; funext π; simp [pLinAct, mul_inv_rev, mul_assoc]

private lemma pLinAct_swap_sq {n : ℕ} (i j : Fin n) :
    (pLinAct (Equiv.swap i j)).comp (pLinAct (Equiv.swap i j)) = LinearMap.id := by
  rw [← pLinAct_mul, Equiv.swap_mul_self, pLinAct_one]

private def pIP {n : ℕ} (F G : PVec n) : ℝ := ∑ π : Equiv.Perm (Fin n), F π * G π

private lemma pIP_comm {n : ℕ} (F G : PVec n) : pIP F G = pIP G F :=
  sum_congr rfl fun _ _ => mul_comm _ _

private lemma pIP_self_nonneg {n : ℕ} (F : PVec n) : 0 ≤ pIP F F :=
  sum_nonneg fun _ _ => mul_self_nonneg _

private lemma pIP_add_left {n : ℕ} (F G H : PVec n) : pIP (F + G) H = pIP F H + pIP G H := by
  unfold pIP; rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [add_mul]

private lemma pIP_add_right {n : ℕ} (F G H : PVec n) : pIP F (G + H) = pIP F G + pIP F H := by
  rw [pIP_comm, pIP_add_left, pIP_comm G, pIP_comm H]

private lemma pIP_sub_left {n : ℕ} (F G H : PVec n) : pIP (F - G) H = pIP F H - pIP G H := by
  unfold pIP; rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp [sub_mul]

private lemma pIP_sub_right {n : ℕ} (F G H : PVec n) : pIP F (G - H) = pIP F G - pIP F H := by
  rw [pIP_comm, pIP_sub_left, pIP_comm G, pIP_comm H]

private lemma pIP_smul_left {n : ℕ} (c : ℝ) (F G : PVec n) : pIP (c • F) G = c * pIP F G := by
  unfold pIP; rw [mul_sum]
  exact sum_congr rfl fun _ _ => by simp [mul_assoc]

private lemma pIP_smul_right {n : ℕ} (c : ℝ) (F G : PVec n) : pIP F (c • G) = c * pIP F G := by
  rw [pIP_comm, pIP_smul_left, pIP_comm]

private lemma pIP_sum_left {n : ℕ} {α : Type*} (s : Finset α) (f : α → PVec n) (G : PVec n) :
    pIP (∑ a ∈ s, f a) G = ∑ a ∈ s, pIP (f a) G := by
  unfold pIP; simp_rw [Finset.sum_apply, Finset.sum_mul]; exact sum_comm

private lemma pIP_sum_right {n : ℕ} {α : Type*} (s : Finset α) (F : PVec n) (g : α → PVec n) :
    pIP F (∑ a ∈ s, g a) = ∑ a ∈ s, pIP F (g a) := by
  rw [pIP_comm, pIP_sum_left]; exact sum_congr rfl fun _ _ => pIP_comm _ _

private lemma pIP_pLinAct_adj {n : ℕ} (g : Equiv.Perm (Fin n)) (F G : PVec n) :
    pIP (pLinAct g F) G = pIP F (pLinAct g⁻¹ G) := by
  unfold pIP pLinAct
  change ∑ π, F (g⁻¹ * π) * G π = ∑ π, F π * G (g * π)
  refine (Equiv.sum_comp (Equiv.mulLeft g) (fun π => F (g⁻¹ * π) * G π)).symm.trans ?_
  refine sum_congr rfl fun π _ => ?_
  simp

private def pAdj {n : ℕ} (T : PVec n →ₗ[ℝ] PVec n) : Prop :=
  ∀ F G : PVec n, pIP (T F) G = pIP F (T G)

private lemma pAdj_id {n : ℕ} : pAdj (LinearMap.id : PVec n →ₗ[ℝ] PVec n) := fun _ _ => rfl

private lemma pAdj_swap {n : ℕ} (i j : Fin n) : pAdj (pLinAct (Equiv.swap i j)) := by
  intro F G
  have hinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
  rw [pIP_pLinAct_adj, hinv]

private lemma pAdj_add {n : ℕ} {S T : PVec n →ₗ[ℝ] PVec n} (hS : pAdj S) (hT : pAdj T) :
    pAdj (S + T) := fun F G => by
  simp only [LinearMap.add_apply, pIP_add_left, pIP_add_right, hS F G, hT F G]

private lemma pAdj_sub {n : ℕ} {S T : PVec n →ₗ[ℝ] PVec n} (hS : pAdj S) (hT : pAdj T) :
    pAdj (S - T) := fun F G => by
  simp only [LinearMap.sub_apply, pIP_sub_left, pIP_sub_right, hS F G, hT F G]

private lemma pAdj_smul {n : ℕ} (c : ℝ) {T : PVec n →ₗ[ℝ] PVec n} (hT : pAdj T) :
    pAdj (c • T) := fun F G => by
  simp only [LinearMap.smul_apply, pIP_smul_left, pIP_smul_right, hT F G]

private lemma pAdj_sum {n : ℕ} {α : Type*} (s : Finset α) (f : α → PVec n →ₗ[ℝ] PVec n)
    (hf : ∀ a ∈ s, pAdj (f a)) : pAdj (∑ a ∈ s, f a) := by
  intro F G
  rw [LinearMap.sum_apply, LinearMap.sum_apply, pIP_sum_left, pIP_sum_right]
  exact sum_congr rfl fun a ha => hf a ha F G

private lemma pIP_nonneg_of_sq {n : ℕ} {T : PVec n →ₗ[ℝ] PVec n} {c : ℝ} (hc : 0 < c)
    (hself : pAdj T) (hsq : T.comp T = c • T) (F : PVec n) :
    0 ≤ pIP F (T F) := by
  have h : c * pIP F (T F) = pIP (T F) (T F) := by
    rw [hself F (T F)]
    have := congrArg (fun S : PVec n →ₗ[ℝ] PVec n => pIP F (S F)) hsq
    simpa [LinearMap.comp_apply, LinearMap.smul_apply, pIP_smul_right] using this.symm
  nlinarith [pIP_self_nonneg (T F)]

private def cesiA {n : ℕ} (v i j : Fin n) : PVec n →ₗ[ℝ] PVec n :=
  pLinAct (Equiv.swap v i) + pLinAct (Equiv.swap v j) - pLinAct (Equiv.swap i j)

private lemma cesiA_adj {n : ℕ} (v i j : Fin n) : pAdj (cesiA v i j) :=
  pAdj_sub (pAdj_add (pAdj_swap v i) (pAdj_swap v j)) (pAdj_swap i j)

private lemma cesiA_symm {n : ℕ} (v i j : Fin n) : cesiA v i j = cesiA v j i := by
  simp only [cesiA, Equiv.swap_comm i j, add_comm]

-- Clean self-contained permutation embedding `Fin k ↪ Fin n`
private noncomputable def embPerm {k n : ℕ} (f : Fin k ↪ Fin n) (g : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin n) where
  toFun x := if h : ∃ y, f y = x then f (g h.choose) else x
  invFun x := if h : ∃ y, f y = x then f (g⁻¹ h.choose) else x
  left_inv x := by
    by_cases hx : ∃ y, f y = x
    · obtain ⟨y, rfl⟩ := hx
      have hc1 : (⟨y, rfl⟩ : ∃ z, f z = f y).choose = y :=
        f.injective (Exists.choose_spec (p := fun z => f z = f y) ⟨y, rfl⟩)
      have hc2 : (⟨g y, rfl⟩ : ∃ z, f z = f (g y)).choose = g y :=
        f.injective (Exists.choose_spec (p := fun z => f z = f (g y)) ⟨g y, rfl⟩)
      simp only [dif_pos (⟨y, rfl⟩ : ∃ z, f z = f y), hc1,
        dif_pos (⟨g y, rfl⟩ : ∃ z, f z = f (g y)), hc2]
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · simp [hx]
  right_inv x := by
    by_cases hx : ∃ y, f y = x
    · obtain ⟨y, rfl⟩ := hx
      have hc1 : (⟨y, rfl⟩ : ∃ z, f z = f y).choose = y :=
        f.injective (Exists.choose_spec (p := fun z => f z = f y) ⟨y, rfl⟩)
      have hc2 : (⟨g⁻¹ y, rfl⟩ : ∃ z, f z = f (g⁻¹ y)).choose = g⁻¹ y :=
        f.injective (Exists.choose_spec (p := fun z => f z = f (g⁻¹ y)) ⟨g⁻¹ y, rfl⟩)
      simp only [dif_pos (⟨y, rfl⟩ : ∃ z, f z = f y), hc1,
        dif_pos (⟨g⁻¹ y, rfl⟩ : ∃ z, f z = f (g⁻¹ y)), hc2]
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    · simp [hx]

private lemma embPerm_apply_image {k n : ℕ} (f : Fin k ↪ Fin n) (g : Equiv.Perm (Fin k)) (y : Fin k) :
    embPerm f g (f y) = f (g y) := by
  dsimp [embPerm]
  have hc : (⟨y, rfl⟩ : ∃ z, f z = f y).choose = y :=
    f.injective (Exists.choose_spec (p := fun z => f z = f y) ⟨y, rfl⟩)
  simp only [dif_pos (⟨y, rfl⟩ : ∃ z, f z = f y), hc]

private lemma embPerm_apply_not_mem {k n : ℕ} (f : Fin k ↪ Fin n) (g : Equiv.Perm (Fin k))
    {x : Fin n} (hx : ¬ ∃ y, f y = x) : embPerm f g x = x := by
  simp [embPerm, hx]

private lemma embPerm_one {k n : ℕ} (f : Fin k ↪ Fin n) : embPerm f 1 = 1 := by
  ext x; by_cases hx : ∃ y, f y = x
  · obtain ⟨y, rfl⟩ := hx; simp [embPerm_apply_image]
  · simp [embPerm_apply_not_mem f 1 hx]

private lemma embPerm_mul {k n : ℕ} (f : Fin k ↪ Fin n) (g h : Equiv.Perm (Fin k)) :
    embPerm f (g * h) = embPerm f g * embPerm f h := by
  ext x; by_cases hx : ∃ y, f y = x
  · obtain ⟨y, rfl⟩ := hx; simp [embPerm_apply_image]
  · simp [embPerm_apply_not_mem f _ hx]

private lemma embPerm_inv {k n : ℕ} (f : Fin k ↪ Fin n) (g : Equiv.Perm (Fin k)) :
    embPerm f g⁻¹ = (embPerm f g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← embPerm_mul, inv_mul_cancel, embPerm_one]

private lemma embPerm_swap {k n : ℕ} (f : Fin k ↪ Fin n) (i j : Fin k) :
    embPerm f (Equiv.swap i j) = Equiv.swap (f i) (f j) := by
  ext x; by_cases hx : ∃ y, f y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [embPerm_apply_image]
    by_cases hyi : y = i
    · subst hyi; simp
    · by_cases hyj : y = j
      · subst hyj; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj,
            Equiv.swap_apply_of_ne_of_ne (f.injective.ne hyi) (f.injective.ne hyj)]
  · rw [embPerm_apply_not_mem f _ hx,
        Equiv.swap_apply_of_ne_of_ne (fun h => hx ⟨i, h.symm⟩) (fun h => hx ⟨j, h.symm⟩)]

private noncomputable def liftOp {k n : ℕ} (f : Fin k ↪ Fin n)
    (a : Equiv.Perm (Fin k) → ℝ) : PVec n →ₗ[ℝ] PVec n :=
  ∑ g : Equiv.Perm (Fin k), a g • pLinAct (embPerm f g)

private lemma liftOp_comp {k n : ℕ} (f : Fin k ↪ Fin n)
    (a b : Equiv.Perm (Fin k) → ℝ) :
    (liftOp f a).comp (liftOp f b) =
      liftOp f (fun r => ∑ g : Equiv.Perm (Fin k), a g * b (g⁻¹ * r)) := by
  unfold liftOp
  apply LinearMap.ext; intro F; funext π
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext g; arg 2; ext h
    rw [show (pLinAct (embPerm f g)) ((pLinAct (embPerm f h)) F) π =
          (pLinAct (embPerm f (g * h))) F π by
        rw [embPerm_mul, pLinAct_mul, LinearMap.comp_apply]]
  calc
    (∑ g, ∑ h, b h * (a g * (pLinAct (embPerm f (g * h))) F π))
        = ∑ g, ∑ h, a g * (b h * (pLinAct (embPerm f (g * h))) F π) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ g, ∑ r, a g * (b (g⁻¹ * r) * (pLinAct (embPerm f r)) F π) := by
          refine sum_congr rfl fun g _ => ?_
          refine (sum_congr rfl fun h _ => ?_).trans
            (Equiv.sum_comp (Equiv.mulLeft g) (fun r => a g * (b (g⁻¹ * r) *
              (pLinAct (embPerm f r)) F π)))
          simp
    _ = ∑ r, (∑ g, a g * b (g⁻¹ * r)) * (pLinAct (embPerm f r)) F π := by
          rw [sum_comm]
          exact sum_congr rfl fun r _ => by rw [sum_mul]; exact sum_congr rfl fun g _ => by ring

private lemma liftOp_adj {k n : ℕ} (f : Fin k ↪ Fin n)
    (a : Equiv.Perm (Fin k) → ℝ) (hsym : ∀ g, a g⁻¹ = a g) :
    pAdj (liftOp f a) := by
  intro F G
  unfold liftOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, pIP_sum_left, pIP_sum_right,
    pIP_smul_left, pIP_smul_right]
  refine (sum_congr rfl fun g _ => ?_).trans
    (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
      (fun g => a g * pIP F (pLinAct (embPerm f g) G)))
  simp only [Equiv.inv_apply, hsym g]
  rw [pIP_pLinAct_adj, embPerm_inv]

private lemma liftOp_swap {k n : ℕ} (f : Fin k ↪ Fin n) (i j : Fin k) :
    liftOp f (fun g => if g = Equiv.swap i j then 1 else 0) =
      pLinAct (Equiv.swap (f i) (f j)) := by
  unfold liftOp
  simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte, embPerm_swap]

private lemma liftOp_one {k n : ℕ} (f : Fin k ↪ Fin n) :
    liftOp f (fun g => if g = 1 then 1 else 0) = LinearMap.id := by
  unfold liftOp
  simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte, embPerm_one,
    pLinAct_one]

private lemma liftOp_add {k n : ℕ} (f : Fin k ↪ Fin n) (a b : Equiv.Perm (Fin k) → ℝ) :
    liftOp f a + liftOp f b = liftOp f (fun g => a g + b g) := by
  unfold liftOp; rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (add_smul _ _ _).symm

private lemma liftOp_sub {k n : ℕ} (f : Fin k ↪ Fin n) (a b : Equiv.Perm (Fin k) → ℝ) :
    liftOp f a - liftOp f b = liftOp f (fun g => a g - b g) := by
  unfold liftOp; rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (sub_smul _ _ _).symm

private lemma liftOp_smul {k n : ℕ} (f : Fin k ↪ Fin n) (c : ℝ) (a : Equiv.Perm (Fin k) → ℝ) :
    c • liftOp f a = liftOp f (fun g => c * a g) := by
  unfold liftOp; rw [smul_sum]
  exact sum_congr rfl fun _ _ => smul_smul _ _ _

private lemma liftOp_nonneg_of_int_sq {k n : ℕ} (f : Fin k ↪ Fin n)
    (a : Equiv.Perm (Fin k) → ℤ) {c : ℤ} (hc : 0 < c)
    (hsym : ∀ g, a g⁻¹ = a g)
    (hsq : ∀ r, (∑ g : Equiv.Perm (Fin k), a g * a (g⁻¹ * r)) = c * a r)
    (F : PVec n) :
    0 ≤ pIP F (liftOp f (fun g => (a g : ℝ)) F) := by
  have hcp : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  refine pIP_nonneg_of_sq hcp (liftOp_adj f _ fun g => by simp [hsym g]) ?_ F
  rw [liftOp_comp, liftOp_smul]
  congr 1; funext r
  simpa using congrArg (fun z : ℤ => (z : ℝ)) (hsq r)

private def gSw {k : ℕ} (i j : Fin k) (g : Equiv.Perm (Fin k)) : ℤ :=
  if g = Equiv.swap i j then 1 else 0

private def gOne {k : ℕ} (g : Equiv.Perm (Fin k)) : ℤ :=
  if g = 1 then 1 else 0

private def gA {k : ℕ} (v i j : Fin k) (g : Equiv.Perm (Fin k)) : ℤ :=
  gSw v i g + gSw v j g - gSw i j g

private def gMul {k : ℕ} (a b : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) : ℤ :=
  ∑ g : Equiv.Perm (Fin k), a g * b (g⁻¹ * r)

private def gAnti {k : ℕ} (a b : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) : ℤ :=
  gMul a b r + gMul b a r

private lemma liftOp_int_sw {k n : ℕ} (f : Fin k ↪ Fin n) (i j : Fin k) :
    liftOp f (fun g => (gSw i j g : ℝ)) = pLinAct (Equiv.swap (f i) (f j)) := by
  convert liftOp_swap f i j using 2; funext g; simp [gSw]

private lemma liftOp_int_one {k n : ℕ} (f : Fin k ↪ Fin n) :
    liftOp f (fun g => (gOne g : ℝ)) = LinearMap.id := by
  convert liftOp_one f using 2; funext g; simp [gOne]

private lemma liftOp_int_cesiA {k n : ℕ} (f : Fin k ↪ Fin n) (v i j : Fin k) :
    liftOp f (fun g => (gA v i j g : ℝ)) = cesiA (f v) (f i) (f j) := by
  unfold cesiA
  rw [← liftOp_int_sw f v i, ← liftOp_int_sw f v j, ← liftOp_int_sw f i j, liftOp_add, liftOp_sub]
  congr 1; funext g; simp [gA]

private lemma liftOp_int_mul {k n : ℕ} (f : Fin k ↪ Fin n)
    (a b : Equiv.Perm (Fin k) → ℤ) :
    (liftOp f (fun g => (a g : ℝ))).comp (liftOp f (fun g => (b g : ℝ))) =
    liftOp f (fun g => (gMul a b g : ℝ)) := by
  rw [liftOp_comp]; congr 1; funext r; simp [gMul]

private lemma liftOp_int_anti {k n : ℕ} (f : Fin k ↪ Fin n)
    (a b : Equiv.Perm (Fin k) → ℤ) :
    (liftOp f (fun g => (a g : ℝ))).comp (liftOp f (fun g => (b g : ℝ))) +
    (liftOp f (fun g => (b g : ℝ))).comp (liftOp f (fun g => (a g : ℝ))) =
    liftOp f (fun g => (gAnti a b g : ℝ)) := by
  rw [liftOp_int_mul, liftOp_int_mul, liftOp_add]
  congr 1; funext r; simp [gAnti]

-- Fast `Fin 5 → Fin 5` O(1) evaluator for Cesi's `M4` (28 nonzero entries in `S_5`)
private def gP5 (p r : Equiv.Perm (Fin 5)) : ℤ := if r = p then 1 else 0

private lemma gMul_gP5_left (p : Equiv.Perm (Fin 5)) (b : Equiv.Perm (Fin 5) → ℤ)
    (r : Equiv.Perm (Fin 5)) : gMul (gP5 p) b r = b (p⁻¹ * r) := by
  unfold gMul gP5
  rw [sum_eq_single p]
  · simp
  · intro g _ hne; simp [hne]
  · intro h; exact (h (mem_univ _)).elim

private lemma gMul_add_left {k : ℕ} (a₁ a₂ b : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul (fun g => a₁ g + a₂ g) b r = gMul a₁ b r + gMul a₂ b r := by
  unfold gMul; simp_rw [add_mul, sum_add_distrib]

private lemma gMul_sub_left {k : ℕ} (a₁ a₂ b : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul (fun g => a₁ g - a₂ g) b r = gMul a₁ b r - gMul a₂ b r := by
  unfold gMul; simp_rw [sub_mul, sum_sub_distrib]

private lemma gMul_add_right {k : ℕ} (a b₁ b₂ : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul a (fun g => b₁ g + b₂ g) r = gMul a b₁ r + gMul a b₂ r := by
  unfold gMul; simp_rw [mul_add, sum_add_distrib]

private lemma gMul_sub_right {k : ℕ} (a b₁ b₂ : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul a (fun g => b₁ g - b₂ g) r = gMul a b₁ r - gMul a b₂ r := by
  unfold gMul; simp_rw [mul_sub, sum_sub_distrib]

private lemma gMul_const_left {k : ℕ} (c : ℤ) (a b : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul (fun g => c * a g) b r = c * gMul a b r := by
  unfold gMul; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

private lemma gMul_const_right {k : ℕ} (c : ℤ) (a b : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul a (fun g => c * b g) r = c * gMul a b r := by
  unfold gMul; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

private lemma gMul_gOne_left {k : ℕ} (b : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul gOne b r = b r := by
  unfold gMul gOne
  rw [sum_eq_single 1]
  · simp
  · intro g _ hne; simp [hne]
  · intro h; exact (h (mem_univ _)).elim

private lemma gMul_gOne_right {k : ℕ} (a : Equiv.Perm (Fin k) → ℤ) (r : Equiv.Perm (Fin k)) :
    gMul a gOne r = a r := by
  unfold gMul gOne
  rw [sum_eq_single r]
  · simp
  · intro g _ hne
    have : g⁻¹ * r ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
    simp [this]
  · intro h; exact (h (mem_univ _)).elim

private lemma gMul_gP5_gP5 (p q r : Equiv.Perm (Fin 5)) :
    gMul (gP5 p) (gP5 q) r = gP5 (p * q) r := by
  rw [gMul_gP5_left]; unfold gP5
  by_cases h : p⁻¹ * r = q
  · rw [if_pos h, if_pos (by rw [← h, mul_inv_cancel_left])]
  · rw [if_neg h, if_neg (by intro he; exact h (by rw [he, inv_mul_cancel_left]))]

private lemma gMul_sym_flip {k : ℕ} {a b : Equiv.Perm (Fin k) → ℤ}
    (ha : ∀ g, a g⁻¹ = a g) (hb : ∀ g, b g⁻¹ = b g) (r : Equiv.Perm (Fin k)) :
    gMul b a r = gMul a b r⁻¹ := by
  unfold gMul
  refine (Equiv.sum_comp (Equiv.mulLeft r) (fun g => b g * a (g⁻¹ * r))).symm.trans ?_
  refine sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [← hb (r * k), mul_inv_rev, ha k, mul_comm]

private lemma gP5_inv (p r : Equiv.Perm (Fin 5)) : gP5 p r⁻¹ = gP5 p⁻¹ r := by
  unfold gP5
  by_cases h : r⁻¹ = p
  · rw [if_pos h, if_pos (by rw [← h, inv_inv])]
  · rw [if_neg h, if_neg (by intro he; exact h (by rw [he, inv_inv]))]

private lemma gMul_conj_inv {k : ℕ} {a b : Equiv.Perm (Fin k) → ℤ}
    (s : Equiv.Perm (Fin k))
    (ha : ∀ r, a (s * r * s⁻¹) = a r) (hb : ∀ r, b (s * r * s⁻¹) = b r)
    (r : Equiv.Perm (Fin k)) :
    gMul a b (s * r * s⁻¹) = gMul a b r := by
  unfold gMul
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
    ⟨fun g => s * g * s⁻¹, fun g => s⁻¹ * g * s,
     fun g => by group, fun g => by group⟩
  refine (Equiv.sum_comp e (fun g => a g * b (g⁻¹ * (s * r * s⁻¹)))).symm.trans ?_
  refine sum_congr rfl fun g _ => ?_
  dsimp [e]
  rw [ha g, show (s * g * s⁻¹)⁻¹ * (s * r * s⁻¹) = s * (g⁻¹ * r) * s⁻¹ by group, hb]

private def gM4 (r : Equiv.Perm (Fin 5)) : ℤ :=
  6 * gOne r - gAnti (gA 0 1 2) (gA 0 3 4) r -
  gAnti (gA 0 1 3) (gA 0 2 4) r - gAnti (gA 0 1 4) (gA 0 2 3) r

private def sw5 (a b x : Fin 5) : Fin 5 :=
  if x == a then b else if x == b then a else x

private lemma sw5_eq (a b x : Fin 5) : sw5 a b x = Equiv.swap a b x := by
  unfold sw5
  by_cases ha : x = a
  · subst ha; simp
  · by_cases hb : x = b
    · subst hb; simp [ha]
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

private def isD0b (p : Fin 5 → Fin 5) : Bool :=
  p 0 == 0 && p 1 != 1 && p (p 1) == 1 && p 2 != 2 && p (p 2) == 2 &&
  p 3 != 3 && p (p 3) == 3 && p 4 != 4 && p (p 4) == 4

private def isDm0b (p : Fin 5 → Fin 5) : Bool :=
  let fix14 := (if p 1 == 1 then 1 else 0) + (if p 2 == 2 then 1 else 0) +
               (if p 3 == 3 then 1 else 0) + (if p 4 == 4 then 1 else 0)
  p 0 != 0 && p (p 0) == 0 && fix14 == 1 &&
  p (p 1) == 1 && p (p 2) == 2 && p (p 3) == 3 && p (p 4) == 4

private def isT0b (p : Fin 5 → Fin 5) : Bool :=
  let fix14 := (if p 1 == 1 then 1 else 0) + (if p 2 == 2 then 1 else 0) +
               (if p 3 == 3 then 1 else 0) + (if p 4 == 4 then 1 else 0)
  p 0 != 0 && p (p 0) != 0 && p (p (p 0)) == 0 && fix14 == 2

private def gD0 (r : Equiv.Perm (Fin 5)) : ℤ := if isD0b r then 1 else 0
private def gY (r : Equiv.Perm (Fin 5)) : ℤ := if isDm0b r then 1 else if isT0b r then -1 else 0

private def evalOne5 (p : Fin 5 → Fin 5) : ℤ :=
  if p 0 == 0 && p 1 == 1 && p 2 == 2 && p 3 == 3 && p 4 == 4 then 1 else 0
private def evalD05 (p : Fin 5 → Fin 5) : ℤ := if isD0b p then 1 else 0
private def evalY5 (p : Fin 5 → Fin 5) : ℤ := if isDm0b p then 1 else if isT0b p then -1 else 0

private def fn5OfPair (e : (Fin 5 × Fin 5) × (Fin 5 × Fin 5)) (x : Fin 5) : Fin 5 :=
  sw5 e.1.1 e.1.2 (sw5 e.2.1 e.2.2 x)

private def eq5 (p q : Fin 5 → Fin 5) : Bool :=
  p 0 == q 0 && p 1 == q 1 && p 2 == q 2 && p 3 == q 3 && p 4 == q 4

private lemma eq5_iff (p q : Fin 5 → Fin 5) : eq5 p q = true ↔ p = q := by
  unfold eq5; simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩; funext x; fin_cases x <;> assumption
  · rintro rfl; exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private lemma perm5_eq_fn (p q : Equiv.Perm (Fin 5)) :
    (p = q) ↔ eq5 p q = true := by
  rw [eq5_iff]
  exact ⟨fun h => h ▸ rfl, fun h => by ext x; exact congrArg Fin.val (congrFun h x)⟩

private def yPairs : List (((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) × ℤ) :=
  [(((0, 1), (2, 3)), 1), (((0, 1), (2, 4)), 1), (((0, 1), (3, 4)), 1),
   (((0, 2), (1, 3)), 1), (((0, 2), (1, 4)), 1), (((0, 2), (3, 4)), 1),
   (((0, 3), (1, 2)), 1), (((0, 3), (1, 4)), 1), (((0, 3), (2, 4)), 1),
   (((0, 4), (1, 2)), 1), (((0, 4), (1, 3)), 1), (((0, 4), (2, 3)), 1),
   (((0, 1), (0, 2)), -1), (((0, 2), (0, 1)), -1),
   (((0, 1), (0, 3)), -1), (((0, 3), (0, 1)), -1),
   (((0, 1), (0, 4)), -1), (((0, 4), (0, 1)), -1),
   (((0, 2), (0, 3)), -1), (((0, 3), (0, 2)), -1),
   (((0, 2), (0, 4)), -1), (((0, 4), (0, 2)), -1),
   (((0, 3), (0, 4)), -1), (((0, 4), (0, 3)), -1)]

private lemma fix14_eq_sum (p : Fin 5 → Fin 5) :
    (if p 1 = 1 then (1 : ℕ) else 0) + (if p 2 = 2 then 1 else 0) +
    (if p 3 = 3 then 1 else 0) + (if p 4 = 4 then 1 else 0) =
    ∑ i ∈ (univ.erase (0 : Fin 5)), if p i = i then 1 else 0 := by
  have : (univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  rw [this, sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))), sum_singleton]
  ring

private lemma sum_s4_four {a b c d : Fin 5}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : Fin 5 → ℕ) :
    ∑ i ∈ (univ.erase (0 : Fin 5)), f i = f a + f b + f c + f d := by
  have hsub : ({a, b, c, d} : Finset (Fin 5)) = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp [hbc, hbd]),
          card_insert_of_notMem (by simp [hcd]), card_singleton]
      decide
  rw [← hsub, sum_insert (by simp [hab, hac, had]),
      sum_insert (by simp [hbc, hbd]), sum_insert (by simp [hcd]), sum_singleton]
  ring

private lemma gD0_eq_sum (r : Equiv.Perm (Fin 5)) :
    gD0 r = gP5 (Equiv.swap 1 2 * Equiv.swap 3 4) r +
            gP5 (Equiv.swap 1 3 * Equiv.swap 2 4) r +
            gP5 (Equiv.swap 1 4 * Equiv.swap 2 3) r := by
  have h1 : isD0b r = true ↔ r = Equiv.swap 1 2 * Equiv.swap 3 4 ∨
      r = Equiv.swap 1 3 * Equiv.swap 2 4 ∨ r = Equiv.swap 1 4 * Equiv.swap 2 3 := by
    constructor
    · intro h
      simp only [isD0b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1n⟩, h1i⟩, h2n⟩, h2i⟩, h3n⟩, h3i⟩, h4n⟩, h4i⟩ := h
      have hn0 : ∀ i : Fin 5, i ≠ 0 → r i ≠ 0 := fun i hi he => hi (r.injective (he.trans h0.symm))
      have hr1 : r 1 = 2 ∨ r 1 = 3 ∨ r 1 = 4 := by
        have hv := (r 1).isLt
        have : (r 1).val ≠ 0 := fun he => hn0 1 (by decide) (Fin.ext he)
        have : (r 1).val ≠ 1 := fun he => h1n (Fin.ext he)
        by_cases c2 : (r 1).val = 2
        · exact Or.inl (Fin.ext c2)
        · by_cases c3 : (r 1).val = 3
          · exact Or.inr (Or.inl (Fin.ext c3))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
      rcases hr1 with h1e | h1e | h1e
      · left; have h2e : r 2 = 1 := by rwa [h1e] at h1i
        have h3e : r 3 = 4 := by
          have hv := (r 3).isLt
          have : (r 3).val ≠ 0 := fun he => hn0 3 (by decide) (Fin.ext he)
          have : (r 3).val ≠ 1 := fun he => (by decide : (3 : Fin 5) ≠ 2) (r.injective ((Fin.ext he).trans h2e.symm))
          have : (r 3).val ≠ 2 := fun he => (by decide : (3 : Fin 5) ≠ 1) (r.injective ((Fin.ext he).trans h1e.symm))
          have : (r 3).val ≠ 3 := fun he => h3n (Fin.ext he)
          exact Fin.ext (by omega)
        have h4e : r 4 = 3 := by rwa [h3e] at h3i
        exact Equiv.ext fun x => by fin_cases x <;> simp [h0, h1e, h2e, h3e, h4e] <;> decide
      · right; left; have h3e : r 3 = 1 := by rwa [h1e] at h1i
        have h2e : r 2 = 4 := by
          have hv := (r 2).isLt
          have : (r 2).val ≠ 0 := fun he => hn0 2 (by decide) (Fin.ext he)
          have : (r 2).val ≠ 1 := fun he => (by decide : (2 : Fin 5) ≠ 3) (r.injective ((Fin.ext he).trans h3e.symm))
          have : (r 2).val ≠ 3 := fun he => (by decide : (2 : Fin 5) ≠ 1) (r.injective ((Fin.ext he).trans h1e.symm))
          have : (r 2).val ≠ 2 := fun he => h2n (Fin.ext he)
          exact Fin.ext (by omega)
        have h4e : r 4 = 2 := by rwa [h2e] at h2i
        exact Equiv.ext fun x => by fin_cases x <;> simp [h0, h1e, h2e, h3e, h4e] <;> decide
      · right; right; have h4e : r 4 = 1 := by rwa [h1e] at h1i
        have h2e : r 2 = 3 := by
          have hv := (r 2).isLt
          have : (r 2).val ≠ 0 := fun he => hn0 2 (by decide) (Fin.ext he)
          have : (r 2).val ≠ 1 := fun he => (by decide : (2 : Fin 5) ≠ 4) (r.injective ((Fin.ext he).trans h4e.symm))
          have : (r 2).val ≠ 4 := fun he => (by decide : (2 : Fin 5) ≠ 1) (r.injective ((Fin.ext he).trans h1e.symm))
          have : (r 2).val ≠ 2 := fun he => h2n (Fin.ext he)
          exact Fin.ext (by omega)
        have h3e : r 3 = 2 := by rwa [h2e] at h2i
        exact Equiv.ext fun x => by fin_cases x <;> simp [h0, h1e, h2e, h3e, h4e] <;> decide
    · rintro (rfl | rfl | rfl) <;> decide
  have hd : ∀ (p : Equiv.Perm (Fin 5)),
      (p = Equiv.swap 1 2 * Equiv.swap 3 4 →
        p ≠ Equiv.swap 1 3 * Equiv.swap 2 4 ∧ p ≠ Equiv.swap 1 4 * Equiv.swap 2 3) := by
    rintro _ rfl; constructor <;> intro h <;>
      exact absurd (congrArg (fun q : Equiv.Perm (Fin 5) => q 1) h) (by decide)
  have h23 : Equiv.swap (1 : Fin 5) 3 * Equiv.swap 2 4 ≠ Equiv.swap 1 4 * Equiv.swap 2 3 :=
    fun h => absurd (congrArg (fun q : Equiv.Perm (Fin 5) => q 1) h) (by decide)
  unfold gD0 gP5
  by_cases c1 : r = Equiv.swap 1 2 * Equiv.swap 3 4
  · rw [if_pos (h1.mpr (Or.inl c1)), if_pos c1, if_neg (c1 ▸ (hd _ c1).1), if_neg (c1 ▸ (hd _ c1).2)]; ring
  · by_cases c2 : r = Equiv.swap 1 3 * Equiv.swap 2 4
    · rw [if_pos (h1.mpr (Or.inr (Or.inl c2))), if_neg c1, if_pos c2, if_neg (c2 ▸ h23)]; ring
    · by_cases c3 : r = Equiv.swap 1 4 * Equiv.swap 2 3
      · rw [if_pos (h1.mpr (Or.inr (Or.inr c3))), if_neg c1, if_neg c2, if_pos c3]; ring
      · rw [if_neg (fun h => by rcases h1.mp h with he | he | he; exact c1 he; exact c2 he; exact c3 he),
            if_neg c1, if_neg c2, if_neg c3]; ring

private lemma yPairs_mem_check :
    (yPairs.all fun e =>
      if e.2 == 1 then isDm0b (fn5OfPair e.1) && !isT0b (fn5OfPair e.1)
      else !isDm0b (fn5OfPair e.1) && isT0b (fn5OfPair e.1)) = true := by
  decide +kernel

private lemma yPairs_nodup :
    (yPairs.map fun e => fn5OfPair e.1).Nodup := by
  have : ((yPairs.map fun e => fn5OfPair e.1).Pairwise fun a b => !eq5 a b = true) := by decide +kernel
  exact this.imp fun {a b} h he => by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h ((eq5_iff a b).mpr he)

private lemma yPairs_eval_eq (e : ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) × ℤ) (he : e ∈ yPairs) :
    let p := Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2
    gY p = e.2 ∧
    (yPairs.map fun e' =>
      if p = Equiv.swap e'.1.1.1 e'.1.1.2 * Equiv.swap e'.1.2.1 e'.1.2.2 then e'.2 else 0).sum = e.2 := by
  intro p
  have hfn : (p : Fin 5 → Fin 5) = fn5OfPair e.1 := by
    funext x; simp [p, fn5OfPair, sw5_eq]
  have hchk := List.all_eq_true.mp yPairs_mem_check e he
  have hval : gY p = e.2 := by
    unfold gY; rw [hfn]
    have hcoeff : e.2 = 1 ∨ e.2 = -1 := by
      simp only [yPairs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hcoeff with h1 | h1
    · rw [h1] at hchk ⊢; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      simp [hchk.1]
    · rw [h1] at hchk ⊢
      simp only [show (-1 == (1 : ℤ)) = false by decide, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, Bool.not_eq_true'] at hchk
      simp [hchk.1, hchk.2]
  have hsum : (yPairs.map fun e' =>
      if p = Equiv.swap e'.1.1.1 e'.1.1.2 * Equiv.swap e'.1.2.1 e'.1.2.2 then e'.2 else 0).sum = e.2 := by
    have haux : ∀ (l : List (((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) × ℤ)),
        e ∈ l → (l.map fun e' => fn5OfPair e'.1).Nodup →
        e.2 = (l.map fun e' => if eq5 (fn5OfPair e.1) (fn5OfPair e'.1) then e'.2 else 0).sum := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a as ih =>
        intro hm hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rw [List.mem_cons] at hm
        rcases hm with rfl | hmem
        · rw [if_pos ((eq5_iff _ _).mpr rfl)]
          have h0 : ∀ m : List (((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) × ℤ),
              (∀ e' ∈ m, fn5OfPair e.1 ≠ fn5OfPair e'.1) →
              (m.map fun e' => if eq5 (fn5OfPair e.1) (fn5OfPair e'.1) then e'.2 else 0).sum = 0 := by
            intro m; induction m with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro hm; simp only [List.map_cons, List.sum_cons]
              rw [if_neg (by intro h; exact hm x (by simp) ((eq5_iff _ _).mp h)), zero_add,
                  ihx (fun y hy => hm y (by simp [hy]))]
          rw [h0 as fun e' he' hEq => hnd.1 (hEq ▸ List.mem_map_of_mem he'), add_zero]
        · have hne : ¬ eq5 (fn5OfPair e.1) (fn5OfPair a.1) = true := fun h =>
            hnd.1 ((eq5_iff _ _).mp h ▸ List.mem_map_of_mem hmem)
          rw [if_neg hne, zero_add, ih hmem hnd.2]
    have hmap : (yPairs.map fun e' =>
        if p = Equiv.swap e'.1.1.1 e'.1.1.2 * Equiv.swap e'.1.2.1 e'.1.2.2 then e'.2 else 0) =
        (yPairs.map fun e' => if eq5 (fn5OfPair e.1) (fn5OfPair e'.1) then e'.2 else 0) :=
      List.map_congr_left fun e' _ => by
        have hcond : (p = Equiv.swap e'.1.1.1 e'.1.1.2 * Equiv.swap e'.1.2.1 e'.1.2.2) ↔
            eq5 (fn5OfPair e.1) (fn5OfPair e'.1) = true := by
          rw [perm5_eq_fn, hfn]
          have : (⇑(Equiv.swap e'.1.1.1 e'.1.1.2 * Equiv.swap e'.1.2.1 e'.1.2.2) : Fin 5 → Fin 5) =
              fn5OfPair e'.1 := by funext x; simp [fn5OfPair, sw5_eq]
          rw [this]
        by_cases h : eq5 (fn5OfPair e.1) (fn5OfPair e'.1) = true
        · rw [if_pos (hcond.mpr h), if_pos h]
        · rw [if_neg (mt hcond.mp h), if_neg h]
    rw [hmap, ← haux yPairs he yPairs_nodup]
  exact ⟨hval, hsum⟩

private lemma gY_eq_sum (r : Equiv.Perm (Fin 5)) :
    gY r = (yPairs.map fun e =>
      if r = Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2 then e.2 else 0).sum := by
  let S4 : Finset (Fin 5) := univ.erase 0
  have hmem_pair_dm : ∀ (a b c : Fin 5), a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a ≠ b → a ≠ c → b ≠ c →
      ∃ e ∈ yPairs, Equiv.swap 0 a * Equiv.swap b c =
        Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2 := by
    intro a b c ha0 hb0 hc0 hab hac hbc
    have hsw : Equiv.swap b c = Equiv.swap c b := Equiv.swap_comm b c
    have hord : ∃ b' c' : Fin 5, b' < c' ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ a ≠ b' ∧ a ≠ c' ∧
        Equiv.swap b c = Equiv.swap b' c' := by
      rcases lt_or_gt_of_ne hbc with h | h
      · exact ⟨b, c, h, hb0, hc0, hab, hac, rfl⟩
      · exact ⟨c, b, h, hc0, hb0, hac, hab, hsw⟩
    obtain ⟨b', c', hlt, hb'0, hc'0, hab', hac', heq⟩ := hord
    rw [heq]
    refine ⟨(((0, a), (b', c')), 1), ?_, rfl⟩
    have : ∀ (x y z : Fin 5), x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y < z →
        (((0, x), (y, z)), (1 : ℤ)) ∈ yPairs := by decide
    exact this a b' c' ha0 hb'0 hc'0 hab' hac' hlt
  have hmem_pair_t : ∀ (a b : Fin 5), a ≠ 0 → b ≠ 0 → a ≠ b →
      ∃ e ∈ yPairs, Equiv.swap 0 a * Equiv.swap 0 b =
        Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2 := by
    intro a b ha0 hb0 hab
    refine ⟨(((0, a), (0, b)), -1), ?_, rfl⟩
    have : ∀ (x y : Fin 5), x ≠ 0 → y ≠ 0 → x ≠ y →
        (((0, x), (0, y)), (-1 : ℤ)) ∈ yPairs := by decide
    exact this a b ha0 hb0 hab
  by_cases h : ∃ e ∈ yPairs, r = Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2
  · obtain ⟨e, he, rfl⟩ := h
    obtain ⟨h1, h2⟩ := yPairs_eval_eq e he
    rw [h2, h1]
  · push Not at h
    have hndm : isDm0b r = false := by
      by_contra hdm; simp only [Bool.not_eq_false] at hdm
      simp only [isDm0b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hdm
      obtain ⟨⟨⟨⟨⟨⟨h0n, h0i⟩, hfix⟩, h1i⟩, h2i⟩, h3i⟩, h4i⟩ := hdm
      rw [fix14_eq_sum] at hfix
      have hri : ∀ x : Fin 5, r (r x) = x := fun x => by fin_cases x <;> assumption
      let a := r 0
      have ha0 : a ≠ 0 := h0n
      have ha : a ∈ S4 := mem_erase.mpr ⟨ha0, mem_univ _⟩
      have hrem3 : (S4.erase a).card = 3 := by rw [card_erase_of_mem ha]; decide
      obtain ⟨x, y, z, hxy, hxz, hyz, hset3⟩ := Finset.card_eq_three.mp hrem3
      have hmem3 : ∀ u, u ∈ ({x, y, z} : Finset (Fin 5)) → u ≠ 0 ∧ u ≠ a := fun u hu => by
        rw [← hset3] at hu; exact ⟨(mem_erase.mp (mem_erase.mp hu).2).1, (mem_erase.mp hu).1⟩
      obtain ⟨hx0, hxa⟩ := hmem3 x (by simp)
      obtain ⟨hy0, hya⟩ := hmem3 y (by simp)
      obtain ⟨hz0, hza⟩ := hmem3 z (by simp)
      have hsum3 : (if r x = x then 1 else 0) + (if r y = y then 1 else 0) +
          (if r z = z then 1 else 0) = 1 := by
        rw [sum_s4_four ha0 hx0 hy0 hz0 hxa.symm hya.symm hza.symm hxy hxz hyz] at hfix
        have hna : r a ≠ a := fun he => ha0 (he.symm.trans h0i)
        simp only [if_neg hna, zero_add] at hfix; exact hfix
      have hmaps : ∀ u ∈ ({x, y, z} : Finset (Fin 5)), r u ∈ ({x, y, z} : Finset (Fin 5)) := by
        intro u hu; rw [← hset3]
        obtain ⟨hu0, hua⟩ := hmem3 u hu
        exact mem_erase.mpr ⟨fun he => hu0 (r.injective he),
          mem_erase.mpr ⟨fun he => hua (r.injective (he.trans h0i.symm)), mem_univ _⟩⟩
      have hcase : (r x = x ∧ r y = z ∧ r z = y) ∨ (r y = y ∧ r x = z ∧ r z = x) ∨
          (r z = z ∧ r x = y ∧ r y = x) := by
        by_cases hrx : r x = x
        · have hry : r y ≠ y := by by_cases c : r y = y <;> by_cases c' : r z = z <;> simp [hrx, c, c'] at hsum3 ⊢
          have hrz : r z ≠ z := by by_cases c' : r z = z <;> simp [hrx, hry, c'] at hsum3 ⊢
          have hyz' : r y = z := by
            have hm := hmaps y (by simp); simp only [mem_insert, mem_singleton] at hm
            rcases hm with h' | h' | h'
            · exact (hxy (r.injective (hrx.trans h'.symm))).elim
            · exact (hry h').elim
            · exact h'
          exact Or.inl ⟨hrx, hyz', by rw [← hyz', hri]⟩
        · have hryz : r y = y ∨ r z = z := by
            by_contra hc; push Not at hc; simp [hrx, hc.1, hc.2] at hsum3
          rcases hryz with hry | hrz
          · have hxz' : r x = z := by
              have hm := hmaps x (by simp); simp only [mem_insert, mem_singleton] at hm
              rcases hm with h' | h' | h'
              · exact (hrx h').elim
              · exact (hxy (r.injective (h'.trans hry.symm))).elim
              · exact h'
            exact Or.inr (Or.inl ⟨hry, hxz', by rw [← hxz', hri]⟩)
          · have hxy' : r x = y := by
              have hm := hmaps x (by simp); simp only [mem_insert, mem_singleton] at hm
              rcases hm with h' | h' | h'
              · exact (hrx h').elim
              · exact h'
              · exact (hxz (r.injective (h'.trans hrz.symm))).elim
            exact Or.inr (Or.inr ⟨hrz, hxy', by rw [← hxy', hri]⟩)
      have mk_eq : ∀ (b c d : Fin 5), b ≠ 0 → c ≠ 0 → d ≠ 0 →
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          r b = c → r c = b → r d = d → r = Equiv.swap 0 a * Equiv.swap b c := by
        intro b c d hb0 hc0 hd0 hab hac had hbc hbd hcd rbc rcb rdd
        ext u
        by_cases u0 : u = 0
        · subst u0; simp [a, Equiv.swap_apply_of_ne_of_ne hb0.symm hc0.symm]
        · by_cases ua : u = a
          · subst ua; simp [a, h0i, Equiv.swap_apply_of_ne_of_ne hab hac]
          · by_cases ub : u = b
            · subst ub; simp [rbc, Equiv.swap_apply_of_ne_of_ne hc0 hac.symm]
            · by_cases uc : u = c
              · subst uc; simp [rcb, Equiv.swap_apply_of_ne_of_ne hb0 hab.symm]
              · have ud : u = d := by
                  have hsub : ({a, b, c, d} : Finset (Fin 5)) = S4 := by
                    apply eq_of_subset_of_card_le
                    · intro v hv; simp only [mem_insert, mem_singleton] at hv
                      refine mem_erase.mpr ⟨?_, mem_univ _⟩
                      rcases hv with rfl | rfl | rfl | rfl <;> assumption
                    · rw [card_insert_of_notMem (by simp [hab, hac, had]),
                          card_insert_of_notMem (by simp [hbc, hbd]),
                          card_insert_of_notMem (by simp [hcd]), card_singleton]; decide
                  have : u ∈ ({a, b, c, d} : Finset (Fin 5)) := hsub.symm ▸ mem_erase.mpr ⟨u0, mem_univ _⟩
                  simp only [mem_insert, mem_singleton] at this; tauto
                subst ud; simp [rdd, Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm,
                  Equiv.swap_apply_of_ne_of_ne hd0 had.symm]
      rcases hcase with ⟨rx, ry, rz⟩ | ⟨ry, rx, rz⟩ | ⟨rz, rx, ry⟩
      · obtain ⟨e, he, heq⟩ := hmem_pair_dm a y z ha0 hy0 hz0 hya.symm hza.symm hyz
        exact h e he ((mk_eq y z x hy0 hz0 hx0 hya.symm hza.symm hxa.symm hyz hxy.symm hxz.symm ry rz rx).trans heq)
      · obtain ⟨e, he, heq⟩ := hmem_pair_dm a x z ha0 hx0 hz0 hxa.symm hza.symm hxz
        exact h e he ((mk_eq x z y hx0 hz0 hy0 hxa.symm hza.symm hya.symm hxz hxy hyz.symm rx rz ry).trans heq)
      · obtain ⟨e, he, heq⟩ := hmem_pair_dm a x y ha0 hx0 hy0 hxa.symm hya.symm hxy
        exact h e he ((mk_eq x y z hx0 hy0 hz0 hxa.symm hya.symm hza.symm hxy hxz hyz rx ry rz).trans heq)
    have hnt0 : isT0b r = false := by
      by_contra ht; simp only [Bool.not_eq_false] at ht
      simp only [isT0b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht
      obtain ⟨⟨⟨h0n, h00n⟩, h3i⟩, hfix⟩ := ht
      rw [fix14_eq_sum] at hfix
      let b := r 0
      let a := r b
      have hb0 : b ≠ 0 := h0n
      have ha0 : a ≠ 0 := h00n
      have hab : a ≠ b := fun he => ha0 (by
        have h1 : r a = r b := congrArg r he
        have h2 : r a = 0 := h3i
        exact h1.symm.trans h2)
      have hb : b ∈ S4 := mem_erase.mpr ⟨hb0, mem_univ _⟩
      have ha : a ∈ S4.erase b := mem_erase.mpr ⟨hab, mem_erase.mpr ⟨ha0, mem_univ _⟩⟩
      have hcard2 : ((S4.erase b).erase a).card = 2 := by
        rw [card_erase_of_mem ha, card_erase_of_mem hb]; decide
      obtain ⟨c, d, hcd, hpair⟩ := Finset.card_eq_two.mp hcard2
      have hmem2 : ∀ u, u ∈ ({c, d} : Finset (Fin 5)) → u ≠ 0 ∧ u ≠ a ∧ u ≠ b := fun u hu => by
        rw [← hpair] at hu
        exact ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp hu).2).2).1,
          (mem_erase.mp hu).1, (mem_erase.mp (mem_erase.mp hu).2).1⟩
      obtain ⟨hc0, hca, hcb⟩ := hmem2 c (by simp)
      obtain ⟨hd0, hda, hdb⟩ := hmem2 d (by simp)
      have hna : r a ≠ a := fun he => ha0 (he.symm.trans h3i)
      have hnb : r b ≠ b := hab
      have hsum2 : (if r c = c then 1 else 0) + (if r d = d then 1 else 0) = 2 := by
        rw [sum_s4_four ha0 hb0 hc0 hd0 hab hca.symm hda.symm hcb.symm hdb.symm hcd] at hfix
        simp only [if_neg hna, if_neg hnb, zero_add] at hfix; exact hfix
      have hrc : r c = c := by by_cases u : r c = c <;> by_cases v : r d = d <;> simp [u, v] at hsum2 ⊢
      have hrd : r d = d := by by_cases v : r d = d <;> simp [hrc, v] at hsum2 ⊢
      have hreq : r = Equiv.swap 0 a * Equiv.swap 0 b := by
        ext u
        by_cases u0 : u = 0
        · subst u0; simp [b, Equiv.swap_apply_of_ne_of_ne hb0 hab.symm]
        · by_cases ub : u = b
          · subst ub; simp [a]
          · by_cases ua : u = a
            · subst ua; simp [a, b, h3i, Equiv.swap_apply_of_ne_of_ne ha0 hab]
            · have hm : u ∈ ({c, d} : Finset (Fin 5)) :=
                hpair.symm ▸ mem_erase.mpr ⟨ua, mem_erase.mpr ⟨ub, mem_erase.mpr ⟨u0, mem_univ _⟩⟩⟩
              simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · simp [hrc, Equiv.swap_apply_of_ne_of_ne hc0 hcb, Equiv.swap_apply_of_ne_of_ne hc0 hca]
              · simp [hrd, Equiv.swap_apply_of_ne_of_ne hd0 hdb, Equiv.swap_apply_of_ne_of_ne hd0 hda]
      obtain ⟨e, he, heq⟩ := hmem_pair_t a b ha0 hb0 hab
      exact h e he (hreq.trans heq)
    unfold gY; rw [hndm, hnt0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hz : ∀ l : List (((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) × ℤ),
        (∀ e ∈ l, r ≠ Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2) →
        (l.map fun e => if r = Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2
          then e.2 else 0).sum = 0 := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons e es ih =>
        intro hl; simp only [List.map_cons, List.sum_cons]
        rw [if_neg (hl e (by simp)), zero_add, ih (fun e' he' => hl e' (by simp [he']))]
    exact (hz yPairs h).symm

private lemma gMul_gA_disj (a b c d : Fin 5) (r : Equiv.Perm (Fin 5)) :
    gAnti (gA 0 a b) (gA 0 c d) r =
      gP5 (Equiv.swap a b * Equiv.swap c d) r + gP5 (Equiv.swap c d * Equiv.swap a b) r -
      (gP5 (Equiv.swap 0 a * Equiv.swap c d) r + gP5 (Equiv.swap c d * Equiv.swap 0 a) r +
       gP5 (Equiv.swap 0 b * Equiv.swap c d) r + gP5 (Equiv.swap c d * Equiv.swap 0 b) r +
       gP5 (Equiv.swap 0 c * Equiv.swap a b) r + gP5 (Equiv.swap a b * Equiv.swap 0 c) r +
       gP5 (Equiv.swap 0 d * Equiv.swap a b) r + gP5 (Equiv.swap a b * Equiv.swap 0 d) r) +
      (gP5 (Equiv.swap 0 a * Equiv.swap 0 c) r + gP5 (Equiv.swap 0 c * Equiv.swap 0 a) r +
       gP5 (Equiv.swap 0 a * Equiv.swap 0 d) r + gP5 (Equiv.swap 0 d * Equiv.swap 0 a) r +
       gP5 (Equiv.swap 0 b * Equiv.swap 0 c) r + gP5 (Equiv.swap 0 c * Equiv.swap 0 b) r +
       gP5 (Equiv.swap 0 b * Equiv.swap 0 d) r + gP5 (Equiv.swap 0 d * Equiv.swap 0 b) r) := by
  have hg : ∀ u v : Fin 5, gSw u v = gP5 (Equiv.swap u v) := fun _ _ => rfl
  unfold gAnti gA
  simp only [hg, gMul_add_left, gMul_sub_left, gMul_add_right, gMul_sub_right, gMul_gP5_gP5]
  ring

private lemma sw_comm5 {a b c d : Fin 5} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x
  by_cases xa : x = a
  · subst xa; simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · by_cases xb : x = b
    · subst xb; simp [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_of_ne_of_ne hac had]
    · by_cases xc : x = c
      · subst xc; simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      · by_cases xd : x = d
        · subst xd; simp [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne xa xb, Equiv.swap_apply_of_ne_of_ne xc xd]

private lemma gM4_eq_core (r : Equiv.Perm (Fin 5)) :
    gM4 r = 6 * gOne r - 2 * gD0 r + 2 * gY r := by
  unfold gM4
  rw [gMul_gA_disj 1 2 3 4 r, gMul_gA_disj 1 3 2 4 r, gMul_gA_disj 1 4 2 3 r,
      gD0_eq_sum r, gY_eq_sum r]
  simp only [yPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sw_comm5 (a := 3) (b := 4) (c := 1) (d := 2) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 2) (b := 4) (c := 1) (d := 3) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 2) (b := 3) (c := 1) (d := 4) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 3) (b := 4) (c := 0) (d := 1) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 3) (b := 4) (c := 0) (d := 2) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 1) (b := 2) (c := 0) (d := 3) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 1) (b := 2) (c := 0) (d := 4) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 2) (b := 4) (c := 0) (d := 1) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 2) (b := 4) (c := 0) (d := 3) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 1) (b := 3) (c := 0) (d := 2) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 1) (b := 3) (c := 0) (d := 4) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 2) (b := 3) (c := 0) (d := 1) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 2) (b := 3) (c := 0) (d := 4) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 1) (b := 4) (c := 0) (d := 2) (by decide) (by decide) (by decide) (by decide),
      sw_comm5 (a := 1) (b := 4) (c := 0) (d := 3) (by decide) (by decide) (by decide) (by decide)]
  have hneg : ∀ p : Equiv.Perm (Fin 5), (if r = p then (-1 : ℤ) else 0) = -(if r = p then 1 else 0) :=
    fun p => by split_ifs <;> ring
  unfold gP5; simp_rw [hneg]; ring

private lemma gD0_sym (r : Equiv.Perm (Fin 5)) : gD0 r⁻¹ = gD0 r := by
  have hi : ∀ a b c d : Fin 5, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (Equiv.swap a b * Equiv.swap c d)⁻¹ = Equiv.swap a b * Equiv.swap c d := fun a b c d h1 h2 h3 h4 => by
    have hs1 : (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap a b
    have hs2 : (Equiv.swap c d)⁻¹ = Equiv.swap c d := Equiv.symm_swap c d
    rw [mul_inv_rev, hs1, hs2, sw_comm5 h1.symm h3.symm h2.symm h4.symm]
  rw [gD0_eq_sum, gD0_eq_sum]
  simp only [gP5_inv,
    hi 1 2 3 4 (by decide) (by decide) (by decide) (by decide),
    hi 1 3 2 4 (by decide) (by decide) (by decide) (by decide),
    hi 1 4 2 3 (by decide) (by decide) (by decide) (by decide)]

private lemma gY_sym (r : Equiv.Perm (Fin 5)) : gY r⁻¹ = gY r := by
  have hi : ∀ a b c d : Fin 5, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (Equiv.swap a b * Equiv.swap c d)⁻¹ = Equiv.swap a b * Equiv.swap c d := fun a b c d h1 h2 h3 h4 => by
    have hs1 : (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap a b
    have hs2 : (Equiv.swap c d)⁻¹ = Equiv.swap c d := Equiv.symm_swap c d
    rw [mul_inv_rev, hs1, hs2, sw_comm5 h1.symm h3.symm h2.symm h4.symm]
  have ht : ∀ a b : Fin 5, (Equiv.swap (0 : Fin 5) a * Equiv.swap 0 b)⁻¹ =
      Equiv.swap 0 b * Equiv.swap 0 a := fun a b => by
    have hs1 : (Equiv.swap (0 : Fin 5) a)⁻¹ = Equiv.swap 0 a := Equiv.symm_swap 0 a
    have hs2 : (Equiv.swap (0 : Fin 5) b)⁻¹ = Equiv.swap 0 b := Equiv.symm_swap 0 b
    rw [mul_inv_rev, hs1, hs2]
  have hinv_eq : ∀ (p : Equiv.Perm (Fin 5)), (r⁻¹ = p) ↔ (r = p⁻¹) := fun p => by
    constructor <;> intro h <;> [rw [← h, inv_inv]; rw [h, inv_inv]]
  rw [gY_eq_sum, gY_eq_sum]
  simp only [yPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hinv_eq, ht,
    hi 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
    hi 0 1 2 4 (by decide) (by decide) (by decide) (by decide),
    hi 0 1 3 4 (by decide) (by decide) (by decide) (by decide),
    hi 0 2 1 3 (by decide) (by decide) (by decide) (by decide),
    hi 0 2 1 4 (by decide) (by decide) (by decide) (by decide),
    hi 0 2 3 4 (by decide) (by decide) (by decide) (by decide),
    hi 0 3 1 2 (by decide) (by decide) (by decide) (by decide),
    hi 0 3 1 4 (by decide) (by decide) (by decide) (by decide),
    hi 0 3 2 4 (by decide) (by decide) (by decide) (by decide),
    hi 0 4 1 2 (by decide) (by decide) (by decide) (by decide),
    hi 0 4 1 3 (by decide) (by decide) (by decide) (by decide),
    hi 0 4 2 3 (by decide) (by decide) (by decide) (by decide)]
  ring

private lemma gM4_sym (r : Equiv.Perm (Fin 5)) : gM4 r⁻¹ = gM4 r := by
  rw [gM4_eq_core, gM4_eq_core, gD0_sym, gY_sym]; unfold gOne
  by_cases h : r = 1
  · subst h; simp
  · rw [if_neg (by simpa using h), if_neg h]

private lemma gD0_conj {s : Equiv.Perm (Fin 5)} (hs : s 0 = 0) (r : Equiv.Perm (Fin 5)) :
    gD0 (s * r * s⁻¹) = gD0 r := by
  let q : Equiv.Perm (Fin 5) := s * r * s⁻¹
  have hsi : s⁻¹ 0 = 0 := (Equiv.symm_apply_eq s).mpr hs.symm
  have hs_i : ∀ x : Fin 5, s (s⁻¹ x) = x := Equiv.apply_symm_apply s
  have hi_s : ∀ x : Fin 5, s⁻¹ (s x) = x := Equiv.symm_apply_apply s
  have hq : ∀ i : Fin 5, q i = s (r (s⁻¹ i)) := fun _ => rfl
  have hq2 : ∀ i : Fin 5, q (q i) = s (r (r (s⁻¹ i))) := fun i => by rw [hq, hq, hi_s]
  have hfix : ∀ i : Fin 5, q i = i ↔ r (s⁻¹ i) = s⁻¹ i := fun i => by
    rw [hq]; exact ⟨fun h => by have h' := congrArg (⇑s⁻¹) h; rwa [hi_s] at h',
      fun h => by rw [h, hs_i]⟩
  have hinv : ∀ i : Fin 5, q (q i) = i ↔ r (r (s⁻¹ i)) = s⁻¹ i := fun i => by
    rw [hq2]; exact ⟨fun h => by have h' := congrArg (⇑s⁻¹) h; rwa [hi_s] at h',
      fun h => by rw [h, hs_i]⟩
  have h0 : q 0 = 0 ↔ r 0 = 0 := by
    rw [hq, hsi]; exact ⟨fun h => by have h' := congrArg (⇑s⁻¹) h; rwa [hi_s, hsi] at h',
      fun h => by rw [h, hs]⟩
  have hall : (∀ i : Fin 5, i ≠ 0 → q i ≠ i ∧ q (q i) = i) ↔
      (∀ i : Fin 5, i ≠ 0 → r i ≠ i ∧ r (r i) = i) :=
    ⟨fun h i hi => by
      have := h (s i) (fun he => hi (s.injective (he.trans hs.symm)))
      exact ⟨by rw [← hi_s i]; exact mt (hfix (s i)).mpr this.1,
        by rw [← hi_s i]; exact (hinv (s i)).mp this.2⟩,
     fun h i hi => ⟨mt (hfix i).mp (h (s⁻¹ i) (fun he => hi (s⁻¹.injective (he.trans hsi.symm)))).1,
       (hinv i).mpr (h (s⁻¹ i) (fun he => hi (s⁻¹.injective (he.trans hsi.symm)))).2⟩⟩
  have hpack : ∀ p : Equiv.Perm (Fin 5), isD0b p = true ↔
      (p 0 = 0 ∧ ∀ i : Fin 5, i ≠ 0 → p i ≠ i ∧ p (p i) = i) := fun p => by
    simp only [isD0b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨a, b1⟩, c1⟩, b2⟩, c2⟩, b3⟩, c3⟩, b4⟩, c4⟩ =>
        ⟨a, fun i hi => by fin_cases i <;> simp_all⟩,
      fun ⟨a, b⟩ => ⟨⟨⟨⟨⟨⟨⟨⟨a, (b 1 (by decide)).1⟩, (b 1 (by decide)).2⟩, (b 2 (by decide)).1⟩,
        (b 2 (by decide)).2⟩, (b 3 (by decide)).1⟩, (b 3 (by decide)).2⟩,
        (b 4 (by decide)).1⟩, (b 4 (by decide)).2⟩⟩
  have h1 : isD0b q = isD0b r := Bool.eq_iff_iff.mpr (by rw [hpack q, hpack r, h0, hall])
  change (if isD0b q = true then 1 else 0) = if isD0b r = true then 1 else 0
  rw [h1]

private lemma gY_conj {s : Equiv.Perm (Fin 5)} (hs : s 0 = 0) (r : Equiv.Perm (Fin 5)) :
    gY (s * r * s⁻¹) = gY r := by
  let q : Equiv.Perm (Fin 5) := s * r * s⁻¹
  have hsi : s⁻¹ 0 = 0 := (Equiv.symm_apply_eq s).mpr hs.symm
  have hs_i : ∀ x : Fin 5, s (s⁻¹ x) = x := Equiv.apply_symm_apply s
  have hi_s : ∀ x : Fin 5, s⁻¹ (s x) = x := Equiv.symm_apply_apply s
  have hq : ∀ i : Fin 5, q i = s (r (s⁻¹ i)) := fun _ => rfl
  have hq2 : ∀ i : Fin 5, q (q i) = s (r (r (s⁻¹ i))) := fun i => by rw [hq, hq, hi_s]
  have hq3 : ∀ i : Fin 5, q (q (q i)) = s (r (r (r (s⁻¹ i)))) := fun i => by rw [hq2, hq, hi_s]
  have hfix_card : (∑ i ∈ univ.erase (0 : Fin 5), if q i = i then 1 else 0) =
      ∑ i ∈ univ.erase (0 : Fin 5), if r i = i then 1 else 0 := by
    refine sum_bij (fun i _ => s⁻¹ i)
      (fun i hi => mem_erase.mpr ⟨fun hz => (mem_erase.mp hi).1 (s⁻¹.injective (hz.trans hsi.symm)), mem_univ _⟩)
      (fun _ _ _ _ h => s⁻¹.injective h)
      (fun i hi => ⟨s i, mem_erase.mpr ⟨fun hz => (mem_erase.mp hi).1 (s.injective (hz.trans hs.symm)), mem_univ _⟩,
        hi_s i⟩)
      (fun i _ => by
        have : q i = i ↔ r (s⁻¹ i) = s⁻¹ i := by
          rw [hq]; exact ⟨fun h => by have h' := congrArg (⇑s⁻¹) h; rwa [hi_s] at h',
            fun h => by rw [h, hs_i]⟩
        simp [this])
  have h0_eq : q 0 = 0 ↔ r 0 = 0 := by
    rw [hq, hsi]; exact ⟨fun h => by have h' := congrArg (⇑s⁻¹) h; rwa [hi_s, hsi] at h',
      fun h => by rw [h, hs]⟩
  have h02_eq : q (q 0) = 0 ↔ r (r 0) = 0 := by
    rw [hq2, hsi]; exact ⟨fun h => by have h' := congrArg (⇑s⁻¹) h; rwa [hi_s, hsi] at h',
      fun h => by rw [h, hs]⟩
  have h03_eq : q (q (q 0)) = 0 ↔ r (r (r 0)) = 0 := by
    rw [hq3, hsi]; exact ⟨fun h => by have h' := congrArg (⇑s⁻¹) h; rwa [hi_s, hsi] at h',
      fun h => by rw [h, hs]⟩
  have hall : (∀ i : Fin 5, q (q i) = i) ↔ (∀ i : Fin 5, r (r i) = i) :=
    ⟨fun h i => by
      have h1 := h (s i); rw [hq2, hi_s] at h1
      have h2 := congrArg (⇑s⁻¹) h1; rwa [hi_s, hi_s] at h2,
     fun h i => by rw [hq2, h, hs_i]⟩
  have hdm_pack : ∀ p : Equiv.Perm (Fin 5), isDm0b p = true ↔
      (p 0 ≠ 0 ∧ p (p 0) = 0 ∧ (∑ i ∈ univ.erase (0 : Fin 5), if p i = i then 1 else 0) = 1 ∧
       ∀ i : Fin 5, p (p i) = i) := fun p => by
    simp only [isDm0b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, fix14_eq_sum]
    exact ⟨fun ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d1⟩, d2⟩, d3⟩, d4⟩ => ⟨a, b, c, fun i => by fin_cases i <;> assumption⟩,
      fun ⟨a, b, c, d⟩ => ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d 1⟩, d 2⟩, d 3⟩, d 4⟩⟩
  have ht_pack : ∀ p : Equiv.Perm (Fin 5), isT0b p = true ↔
      (p 0 ≠ 0 ∧ p (p 0) ≠ 0 ∧ p (p (p 0)) = 0 ∧
       (∑ i ∈ univ.erase (0 : Fin 5), if p i = i then 1 else 0) = 2) := fun p => by
    simp only [isT0b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, fix14_eq_sum]
    exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩
  have hdm : isDm0b q = isDm0b r :=
    Bool.eq_iff_iff.mpr (by rw [hdm_pack q, hdm_pack r]; simp only [Ne, h0_eq, h02_eq, hfix_card, hall])
  have ht : isT0b q = isT0b r :=
    Bool.eq_iff_iff.mpr (by rw [ht_pack q, ht_pack r]; simp only [Ne, h0_eq, h02_eq, h03_eq, hfix_card])
  change (if isDm0b q = true then 1 else if isT0b q = true then -1 else 0) =
    if isDm0b r = true then 1 else if isT0b r = true then -1 else 0
  rw [hdm, ht]

private lemma gOne_conj {s : Equiv.Perm (Fin 5)} (r : Equiv.Perm (Fin 5)) :
    gOne (s * r * s⁻¹) = gOne r := by
  unfold gOne
  by_cases h : r = 1
  · subst h; simp
  · rw [if_neg (fun he => h (by
      have := congrArg (fun g => s⁻¹ * g * s) he; simpa [mul_assoc] using this)), if_neg h]

private def orb12Fns : List (Fin 5 → Fin 5) :=
  [fun x => x,
   sw5 3 4,
   fun x => sw5 2 3 (sw5 3 4 x),
   fun x => sw5 1 2 (sw5 3 4 x),
   fun x => sw5 1 2 (sw5 2 3 (sw5 3 4 x)),
   sw5 0 1,
   fun x => sw5 0 1 (sw5 3 4 x),
   fun x => sw5 0 1 (sw5 2 3 (sw5 3 4 x)),
   fun x => sw5 0 1 (sw5 1 2 x),
   fun x => sw5 0 1 (sw5 1 2 (sw5 3 4 x)),
   fun x => sw5 0 1 (sw5 1 2 (sw5 2 3 x)),
   fun x => sw5 0 1 (sw5 1 2 (sw5 2 3 (sw5 3 4 x)))]

private lemma gMul_gD0_left (b : Equiv.Perm (Fin 5) → ℤ) (r : Equiv.Perm (Fin 5)) :
    gMul gD0 b r =
      b ((Equiv.swap 1 2 * Equiv.swap 3 4)⁻¹ * r) +
      b ((Equiv.swap 1 3 * Equiv.swap 2 4)⁻¹ * r) +
      b ((Equiv.swap 1 4 * Equiv.swap 2 3)⁻¹ * r) := by
  have heq : gD0 = fun g => gP5 (Equiv.swap 1 2 * Equiv.swap 3 4) g +
      gP5 (Equiv.swap 1 3 * Equiv.swap 2 4) g + gP5 (Equiv.swap 1 4 * Equiv.swap 2 3) g :=
    funext gD0_eq_sum
  rw [heq, gMul_add_left, gMul_add_left, gMul_gP5_left, gMul_gP5_left, gMul_gP5_left]

private lemma gMul_gY_left (b : Equiv.Perm (Fin 5) → ℤ) (r : Equiv.Perm (Fin 5)) :
    gMul gY b r = (yPairs.map fun e =>
      e.2 * b ((Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2)⁻¹ * r)).sum := by
  have hlist : ∀ (l : List (((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) × ℤ)),
      gMul (fun g => (l.map fun e =>
        if g = Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2 then e.2 else 0).sum) b r =
      (l.map fun e => e.2 * b ((Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2)⁻¹ * r)).sum := by
    intro l; induction l with
    | nil => simp [gMul]
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [gMul_add_left, ih]; congr 1
      let p := Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2
      have hterm : (fun g => if g = p then e.2 else 0) = fun g => e.2 * gP5 p g := by
        funext g; unfold gP5; split_ifs <;> ring
      rw [hterm, gMul_const_left, gMul_gP5_left]
  rw [show gY = _ from funext gY_eq_sum]
  exact hlist yPairs

private lemma eval_d0sq_12 :
    orb12Fns.all (fun p =>
      evalD05 (fun x => sw5 3 4 (sw5 1 2 (p x))) +
      evalD05 (fun x => sw5 2 4 (sw5 1 3 (p x))) +
      evalD05 (fun x => sw5 2 3 (sw5 1 4 (p x))) ==
      3 * evalOne5 p + 2 * evalD05 p) = true := by decide

private lemma eval_d0y_12 :
    orb12Fns.all (fun p =>
      evalY5 (fun x => sw5 3 4 (sw5 1 2 (p x))) +
      evalY5 (fun x => sw5 2 4 (sw5 1 3 (p x))) +
      evalY5 (fun x => sw5 2 3 (sw5 1 4 (p x))) ==
      -evalY5 p) = true := by decide

private lemma eval_yy_12 :
    orb12Fns.all (fun p =>
      (yPairs.map fun e =>
        e.2 * evalY5 (fun x => sw5 e.1.2.1 e.1.2.2 (sw5 e.1.1.1 e.1.1.2 (p x)))).sum ==
      24 * evalOne5 p - 8 * evalD05 p + 4 * evalY5 p) = true := by decide

private def orb12Perms : List (Equiv.Perm (Fin 5)) :=
  [(1 : Equiv.Perm (Fin 5)),
   Equiv.swap 3 4,
   Equiv.swap 2 3 * Equiv.swap 3 4,
   Equiv.swap 1 2 * Equiv.swap 3 4,
   Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4,
   Equiv.swap 0 1,
   Equiv.swap 0 1 * Equiv.swap 3 4,
   Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4,
   Equiv.swap 0 1 * Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4]

private lemma mem_orb12Fns (q : Equiv.Perm (Fin 5)) (hq : q ∈ orb12Perms) :
    (q : Fin 5 → Fin 5) ∈ orb12Fns := by
  simp only [orb12Perms, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [orb12Fns, List.mem_cons, List.not_mem_nil, or_false]
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; rfl
  · right; left; exact funext fun x => (sw5_eq 3 4 x).symm
  · right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; right; right; left; exact funext fun x => (sw5_eq 0 1 x).symm
  · right; right; right; right; right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; right; right; right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; right; right; right; right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; right; right; right; right; right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; right; right; right; right; right; right; right; left; exact funext fun x => by simp [sw5_eq]
  · right; right; right; right; right; right; right; right; right; right; right; exact funext fun x => by simp [sw5_eq]

private lemma gOne_eq_evalOne5 (q : Equiv.Perm (Fin 5)) : gOne q = evalOne5 q := by
  unfold gOne evalOne5
  have h : (q = 1) ↔ (q 0 == 0 && q 1 == 1 && q 2 == 2 && q 3 == 3 && q 4 == 4) = true := by
    simpa [eq5] using perm5_eq_fn q 1
  by_cases c : q = 1
  · rw [if_pos c, if_pos (h.mp c)]
  · rw [if_neg c, if_neg (mt h.mpr c)]

private lemma eq_of_orb12 {f g : Equiv.Perm (Fin 5) → ℤ}
    (hf : ∀ s : Equiv.Perm (Fin 5), s 0 = 0 → ∀ r, f (s * r * s⁻¹) = f r)
    (hg : ∀ s : Equiv.Perm (Fin 5), s 0 = 0 → ∀ r, g (s * r * s⁻¹) = g r)
    (h12 : ∀ r ∈ orb12Perms, f r = g r)
    (r : Equiv.Perm (Fin 5)) : f r = g r := by
  have hrep := h12
  simp only [orb12Perms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hrep
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := hrep
  have hsw0 : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → (Equiv.swap a b) 0 = 0 := fun a b ha hb =>
    Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
  have hinv_sw : ∀ a b : Fin 5, (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap
  have hcj : ∀ (s q : Equiv.Perm (Fin 5)), s 0 = 0 → f (s * q * s⁻¹) = g (s * q * s⁻¹) → f q = g q :=
    fun s q hs h => by rw [← hf s hs q, ← hg s hs q]; exact h
  have hcj_app : ∀ (a b : Fin 5) (q : Equiv.Perm (Fin 5)) (i j : Fin 5),
      Equiv.swap a b i = j → ∀ k, q j = k → (Equiv.swap a b * q * (Equiv.swap a b)⁻¹) i = Equiv.swap a b k :=
    fun a b q i j hij k qk => by change Equiv.swap a b (q ((Equiv.swap a b)⁻¹ i)) = _; rw [hinv_sw, hij, qk]
  have hmk : ∀ (q p : Equiv.Perm (Fin 5)),
      q 0 = p 0 → q 1 = p 1 → q 2 = p 2 → q 3 = p 3 → q 4 = p 4 → q = p :=
    fun _ _ a0 a1 a2 a3 a4 => Equiv.ext fun x => by fin_cases x <;> assumption
  have hv_ne : ∀ {x y : Fin 5}, x ≠ y → x.val ≠ y.val := fun h he => h (Fin.ext he)
  have hlast : ∀ (q : Equiv.Perm (Fin 5)) (a b c d e : Fin 5),
      q 0 = a → q 1 = b → q 2 = c → q 3 = d →
      a ≠ e → b ≠ e → c ≠ e → d ≠ e → q 4 = e := by
    intro q a b c d e h0 h1 h2 h3 ha hb hc hd
    obtain ⟨x, hx⟩ := q.surjective e
    fin_cases x
    · exact (ha (h0.symm.trans hx)).elim
    · exact (hb (h1.symm.trans hx)).elim
    · exact (hc (h2.symm.trans hx)).elim
    · exact (hd (h3.symm.trans hx)).elim
    · exact hx
  have hq_ne : ∀ (q : Equiv.Perm (Fin 5)) (i j v : Fin 5),
      q i = v → j ≠ i → q j ≠ v := fun q i j v hi hji he => hji (q.injective (he.trans hi.symm))
  have hfix0 : ∀ q : Equiv.Perm (Fin 5), q 0 = 0 → f q = g q := by
    intro q q0
    by_cases h1 : q 1 = 1
    · by_cases h2 : q 2 = 2
      · by_cases h3 : q 3 = 3
        · have h4 := hlast q 0 1 2 3 4 q0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)
          rwa [hmk q 1 (by rw [q0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)]
        · have h34 : q 3 = 4 := by
            have := (q 3).isLt
            have := hv_ne (hq_ne q 0 3 0 q0 (by decide))
            have := hv_ne (hq_ne q 1 3 1 h1 (by decide))
            have := hv_ne (hq_ne q 2 3 2 h2 (by decide))
            have := hv_ne h3; exact Fin.ext (by omega)
          have h43 := hlast q 0 1 2 4 3 q0 h1 h2 h34 (by decide) (by decide) (by decide) (by decide)
          rwa [hmk q (Equiv.swap 3 4) (by rw [q0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h34]; decide) (by rw [h43]; decide)]
      · have hs2 : ∀ q' : Equiv.Perm (Fin 5), q' 0 = 0 → q' 1 = 1 → q' 2 = 3 → f q' = g q' := by
          intro q' p0 p1 p2
          by_cases h3 : q' 3 = 2
          · have h4 := hlast q' 0 1 3 2 4 p0 p1 p2 h3 (by decide) (by decide) (by decide) (by decide)
            refine hcj (Equiv.swap 2 4) q' (hsw0 2 4 (by decide) (by decide)) ?_
            have he := hmk (Equiv.swap 2 4 * q' * (Equiv.swap 2 4)⁻¹) (Equiv.swap 3 4)
              (by rw [hcj_app 2 4 q' 0 0 (by decide) 0 p0]; decide)
              (by rw [hcj_app 2 4 q' 1 1 (by decide) 1 p1]; decide)
              (by rw [hcj_app 2 4 q' 2 4 (by decide) 4 h4]; decide)
              (by rw [hcj_app 2 4 q' 3 3 (by decide) 2 h3]; decide)
              (by rw [hcj_app 2 4 q' 4 2 (by decide) 3 p2]; decide)
            rwa [he]
          · have h34 : q' 3 = 4 := by
              have := (q' 3).isLt
              have := hv_ne (hq_ne q' 0 3 0 p0 (by decide))
              have := hv_ne (hq_ne q' 1 3 1 p1 (by decide))
              have := hv_ne (hq_ne q' 2 3 3 p2 (by decide))
              have := hv_ne h3; exact Fin.ext (by omega)
            have h42 := hlast q' 0 1 3 4 2 p0 p1 p2 h34 (by decide) (by decide) (by decide) (by decide)
            rwa [hmk q' (Equiv.swap 2 3 * Equiv.swap 3 4)
              (by rw [p0]; decide) (by rw [p1]; decide) (by rw [p2]; decide) (by rw [h34]; decide) (by rw [h42]; decide)]
        have h2_34 : q 2 = 3 ∨ q 2 = 4 := by
          have := (q 2).isLt
          have := hv_ne (hq_ne q 0 2 0 q0 (by decide))
          have := hv_ne (hq_ne q 1 2 1 h1 (by decide))
          have := hv_ne h2
          by_cases c : (q 2).val = 3
          · exact Or.inl (Fin.ext c)
          · exact Or.inr (Fin.ext (by omega))
        rcases h2_34 with h2e | h2e
        · exact hs2 q q0 h1 h2e
        · refine hcj (Equiv.swap 3 4) q (hsw0 3 4 (by decide) (by decide)) (hs2 _ ?_ ?_ ?_)
          · rw [hcj_app 3 4 q 0 0 (by decide) 0 q0]; decide
          · rw [hcj_app 3 4 q 1 1 (by decide) 1 h1]; decide
          · rw [hcj_app 3 4 q 2 2 (by decide) 4 h2e]; decide
    · have hs1 : ∀ q' : Equiv.Perm (Fin 5), q' 0 = 0 → q' 1 = 2 → f q' = g q' := by
        intro q' p0 p1
        by_cases h2 : q' 2 = 1
        · by_cases h3 : q' 3 = 3
          · have h4 := hlast q' 0 2 1 3 4 p0 p1 h2 h3 (by decide) (by decide) (by decide) (by decide)
            let s : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 2 4
            have hs : s 0 = 0 := by decide
            refine hcj s q' hs ?_
            have hinv : s⁻¹ = s := by
              change (Equiv.swap (1:Fin 5) 3 * Equiv.swap 2 4)⁻¹ = Equiv.swap 1 3 * Equiv.swap 2 4
              rw [mul_inv_rev, hinv_sw, hinv_sw]
              exact sw_comm5 (by decide) (by decide) (by decide) (by decide)
            have hap : ∀ i j k : Fin 5, s i = j → q' j = k → (s * q' * s⁻¹) i = s k :=
              fun i j k hij qk => by change s (q' (s⁻¹ i)) = s k; rw [hinv, hij, qk]
            have he := hmk (s * q' * s⁻¹) (Equiv.swap 3 4)
              (by rw [hap 0 0 0 (by decide) p0]; decide)
              (by rw [hap 1 3 3 (by decide) h3]; decide)
              (by rw [hap 2 4 4 (by decide) h4]; decide)
              (by rw [hap 3 1 2 (by decide) p1]; decide)
              (by rw [hap 4 2 1 (by decide) h2]; decide)
            rwa [he]
          · have h34 : q' 3 = 4 := by
              have := (q' 3).isLt
              have := hv_ne (hq_ne q' 0 3 0 p0 (by decide))
              have := hv_ne (hq_ne q' 2 3 1 h2 (by decide))
              have := hv_ne (hq_ne q' 1 3 2 p1 (by decide))
              have := hv_ne h3; exact Fin.ext (by omega)
            have h43 := hlast q' 0 2 1 4 3 p0 p1 h2 h34 (by decide) (by decide) (by decide) (by decide)
            rwa [hmk q' (Equiv.swap 1 2 * Equiv.swap 3 4)
              (by rw [p0]; decide) (by rw [p1]; decide) (by rw [h2]; decide) (by rw [h34]; decide) (by rw [h43]; decide)]
        · have hs12 : ∀ q'' : Equiv.Perm (Fin 5), q'' 0 = 0 → q'' 1 = 2 → q'' 2 = 3 → f q'' = g q'' := by
            intro q'' s0 s1 s2
            by_cases h3 : q'' 3 = 1
            · have h4 := hlast q'' 0 2 3 1 4 s0 s1 s2 h3 (by decide) (by decide) (by decide) (by decide)
              refine hcj (Equiv.swap 1 4) q'' (hsw0 1 4 (by decide) (by decide)) ?_
              have he := hmk (Equiv.swap 1 4 * q'' * (Equiv.swap 1 4)⁻¹) (Equiv.swap 2 3 * Equiv.swap 3 4)
                (by rw [hcj_app 1 4 q'' 0 0 (by decide) 0 s0]; decide)
                (by rw [hcj_app 1 4 q'' 1 4 (by decide) 4 h4]; decide)
                (by rw [hcj_app 1 4 q'' 2 2 (by decide) 3 s2]; decide)
                (by rw [hcj_app 1 4 q'' 3 3 (by decide) 1 h3]; decide)
                (by rw [hcj_app 1 4 q'' 4 1 (by decide) 2 s1]; decide)
              rwa [he]
            · have h34 : q'' 3 = 4 := by
                have := (q'' 3).isLt
                have := hv_ne (hq_ne q'' 0 3 0 s0 (by decide))
                have := hv_ne (hq_ne q'' 1 3 2 s1 (by decide))
                have := hv_ne (hq_ne q'' 2 3 3 s2 (by decide))
                have := hv_ne h3; exact Fin.ext (by omega)
              have h41 := hlast q'' 0 2 3 4 1 s0 s1 s2 h34 (by decide) (by decide) (by decide) (by decide)
              rwa [hmk q'' (Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4)
                (by rw [s0]; decide) (by rw [s1]; decide) (by rw [s2]; decide) (by rw [h34]; decide) (by rw [h41]; decide)]
          have h2_34 : q' 2 = 3 ∨ q' 2 = 4 := by
            have := (q' 2).isLt
            have := hv_ne (hq_ne q' 0 2 0 p0 (by decide))
            have := hv_ne (hq_ne q' 1 2 2 p1 (by decide))
            have := hv_ne h2
            by_cases c : (q' 2).val = 3
            · exact Or.inl (Fin.ext c)
            · exact Or.inr (Fin.ext (by omega))
          rcases h2_34 with h2e | h2e
          · exact hs12 q' p0 p1 h2e
          · refine hcj (Equiv.swap 3 4) q' (hsw0 3 4 (by decide) (by decide)) (hs12 _ ?_ ?_ ?_)
            · rw [hcj_app 3 4 q' 0 0 (by decide) 0 p0]; decide
            · rw [hcj_app 3 4 q' 1 1 (by decide) 2 p1]; decide
            · rw [hcj_app 3 4 q' 2 2 (by decide) 4 h2e]; decide
      have h1_234 : q 1 = 2 ∨ q 1 = 3 ∨ q 1 = 4 := by
        have := (q 1).isLt
        have := hv_ne (hq_ne q 0 1 0 q0 (by decide))
        have := hv_ne h1
        by_cases c2 : (q 1).val = 2
        · exact Or.inl (Fin.ext c2)
        · by_cases c3 : (q 1).val = 3
          · exact Or.inr (Or.inl (Fin.ext c3))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
      rcases h1_234 with h1e | h1e | h1e
      · exact hs1 q q0 h1e
      · refine hcj (Equiv.swap 2 3) q (hsw0 2 3 (by decide) (by decide)) (hs1 _ ?_ ?_)
        · rw [hcj_app 2 3 q 0 0 (by decide) 0 q0]; decide
        · rw [hcj_app 2 3 q 1 1 (by decide) 3 h1e]; decide
      · refine hcj (Equiv.swap 2 4) q (hsw0 2 4 (by decide) (by decide)) (hs1 _ ?_ ?_)
        · rw [hcj_app 2 4 q 0 0 (by decide) 0 q0]; decide
        · rw [hcj_app 2 4 q 1 1 (by decide) 4 h1e]; decide
  by_cases h0 : r 0 = 0
  · exact hfix0 r h0
  · have hn1 : ∀ q : Equiv.Perm (Fin 5), q 0 = 1 → f q = g q := by
      intro q q0
      by_cases h1 : q 1 = 0
      · by_cases h2 : q 2 = 2
        · by_cases h3 : q 3 = 3
          · have h4 := hlast q 1 0 2 3 4 q0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)
            rwa [hmk q (Equiv.swap 0 1) (by rw [q0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)]
          · have h34 : q 3 = 4 := by
              have := (q 3).isLt
              have := hv_ne (hq_ne q 1 3 0 h1 (by decide))
              have := hv_ne (hq_ne q 0 3 1 q0 (by decide))
              have := hv_ne (hq_ne q 2 3 2 h2 (by decide))
              have := hv_ne h3; exact Fin.ext (by omega)
            have h43 := hlast q 1 0 2 4 3 q0 h1 h2 h34 (by decide) (by decide) (by decide) (by decide)
            rwa [hmk q (Equiv.swap 0 1 * Equiv.swap 3 4)
              (by rw [q0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h34]; decide) (by rw [h43]; decide)]
        · have hs2 : ∀ q' : Equiv.Perm (Fin 5), q' 0 = 1 → q' 1 = 0 → q' 2 = 3 → f q' = g q' := by
            intro q' p0 p1 p2
            by_cases h3 : q' 3 = 2
            · have h4 := hlast q' 1 0 3 2 4 p0 p1 p2 h3 (by decide) (by decide) (by decide) (by decide)
              refine hcj (Equiv.swap 2 4) q' (hsw0 2 4 (by decide) (by decide)) ?_
              have he := hmk (Equiv.swap 2 4 * q' * (Equiv.swap 2 4)⁻¹) (Equiv.swap 0 1 * Equiv.swap 3 4)
                (by rw [hcj_app 2 4 q' 0 0 (by decide) 1 p0]; decide)
                (by rw [hcj_app 2 4 q' 1 1 (by decide) 0 p1]; decide)
                (by rw [hcj_app 2 4 q' 2 4 (by decide) 4 h4]; decide)
                (by rw [hcj_app 2 4 q' 3 3 (by decide) 2 h3]; decide)
                (by rw [hcj_app 2 4 q' 4 2 (by decide) 3 p2]; decide)
              rwa [he]
            · have h34 : q' 3 = 4 := by
                have := (q' 3).isLt
                have := hv_ne (hq_ne q' 1 3 0 p1 (by decide))
                have := hv_ne (hq_ne q' 0 3 1 p0 (by decide))
                have := hv_ne (hq_ne q' 2 3 3 p2 (by decide))
                have := hv_ne h3; exact Fin.ext (by omega)
              have h42 := hlast q' 1 0 3 4 2 p0 p1 p2 h34 (by decide) (by decide) (by decide) (by decide)
              rwa [hmk q' (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4)
                (by rw [p0]; decide) (by rw [p1]; decide) (by rw [p2]; decide) (by rw [h34]; decide) (by rw [h42]; decide)]
          have h2_34 : q 2 = 3 ∨ q 2 = 4 := by
            have := (q 2).isLt
            have := hv_ne (hq_ne q 1 2 0 h1 (by decide))
            have := hv_ne (hq_ne q 0 2 1 q0 (by decide))
            have := hv_ne h2
            by_cases c : (q 2).val = 3
            · exact Or.inl (Fin.ext c)
            · exact Or.inr (Fin.ext (by omega))
          rcases h2_34 with h2e | h2e
          · exact hs2 q q0 h1 h2e
          · refine hcj (Equiv.swap 3 4) q (hsw0 3 4 (by decide) (by decide)) (hs2 _ ?_ ?_ ?_)
            · rw [hcj_app 3 4 q 0 0 (by decide) 1 q0]; decide
            · rw [hcj_app 3 4 q 1 1 (by decide) 0 h1]; decide
            · rw [hcj_app 3 4 q 2 2 (by decide) 4 h2e]; decide
      · have hn2 : ∀ q' : Equiv.Perm (Fin 5), q' 0 = 1 → q' 1 = 2 → f q' = g q' := by
          intro q' p0 p1
          by_cases h2 : q' 2 = 0
          · by_cases h3 : q' 3 = 3
            · have h4 := hlast q' 1 2 0 3 4 p0 p1 h2 h3 (by decide) (by decide) (by decide) (by decide)
              rwa [hmk q' (Equiv.swap 0 1 * Equiv.swap 1 2)
                (by rw [p0]; decide) (by rw [p1]; decide) (by rw [h2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)]
            · have h34 : q' 3 = 4 := by
                have := (q' 3).isLt
                have := hv_ne (hq_ne q' 2 3 0 h2 (by decide))
                have := hv_ne (hq_ne q' 0 3 1 p0 (by decide))
                have := hv_ne (hq_ne q' 1 3 2 p1 (by decide))
                have := hv_ne h3; exact Fin.ext (by omega)
              have h43 := hlast q' 1 2 0 4 3 p0 p1 h2 h34 (by decide) (by decide) (by decide) (by decide)
              rwa [hmk q' (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4)
                (by rw [p0]; decide) (by rw [p1]; decide) (by rw [h2]; decide) (by rw [h34]; decide) (by rw [h43]; decide)]
          · have hn3 : ∀ q'' : Equiv.Perm (Fin 5), q'' 0 = 1 → q'' 1 = 2 → q'' 2 = 3 → f q'' = g q'' := by
              intro q'' s0 s1 s2
              by_cases h3 : q'' 3 = 0
              · have h4 := hlast q'' 1 2 3 0 4 s0 s1 s2 h3 (by decide) (by decide) (by decide) (by decide)
                rwa [hmk q'' (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3)
                  (by rw [s0]; decide) (by rw [s1]; decide) (by rw [s2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)]
              · have h34 : q'' 3 = 4 := by
                  have := (q'' 3).isLt
                  have := hv_ne (hq_ne q'' 0 3 1 s0 (by decide))
                  have := hv_ne (hq_ne q'' 1 3 2 s1 (by decide))
                  have := hv_ne (hq_ne q'' 2 3 3 s2 (by decide))
                  have := hv_ne h3; exact Fin.ext (by omega)
                have h40 := hlast q'' 1 2 3 4 0 s0 s1 s2 h34 (by decide) (by decide) (by decide) (by decide)
                rwa [hmk q'' (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4)
                  (by rw [s0]; decide) (by rw [s1]; decide) (by rw [s2]; decide) (by rw [h34]; decide) (by rw [h40]; decide)]
            have h2_34 : q' 2 = 3 ∨ q' 2 = 4 := by
              have := (q' 2).isLt
              have := hv_ne (hq_ne q' 0 2 1 p0 (by decide))
              have := hv_ne (hq_ne q' 1 2 2 p1 (by decide))
              have := hv_ne h2
              by_cases c : (q' 2).val = 3
              · exact Or.inl (Fin.ext c)
              · exact Or.inr (Fin.ext (by omega))
            rcases h2_34 with h2e | h2e
            · exact hn3 q' p0 p1 h2e
            · refine hcj (Equiv.swap 3 4) q' (hsw0 3 4 (by decide) (by decide)) (hn3 _ ?_ ?_ ?_)
              · rw [hcj_app 3 4 q' 0 0 (by decide) 1 p0]; decide
              · rw [hcj_app 3 4 q' 1 1 (by decide) 2 p1]; decide
              · rw [hcj_app 3 4 q' 2 2 (by decide) 4 h2e]; decide
        have h1_234 : q 1 = 2 ∨ q 1 = 3 ∨ q 1 = 4 := by
          have := (q 1).isLt
          have := hv_ne (hq_ne q 0 1 1 q0 (by decide))
          have := hv_ne h1
          by_cases c2 : (q 1).val = 2
          · exact Or.inl (Fin.ext c2)
          · by_cases c3 : (q 1).val = 3
            · exact Or.inr (Or.inl (Fin.ext c3))
            · exact Or.inr (Or.inr (Fin.ext (by omega)))
        rcases h1_234 with h1e | h1e | h1e
        · exact hn2 q q0 h1e
        · refine hcj (Equiv.swap 2 3) q (hsw0 2 3 (by decide) (by decide)) (hn2 _ ?_ ?_)
          · rw [hcj_app 2 3 q 0 0 (by decide) 1 q0]; decide
          · rw [hcj_app 2 3 q 1 1 (by decide) 3 h1e]; decide
        · refine hcj (Equiv.swap 2 4) q (hsw0 2 4 (by decide) (by decide)) (hn2 _ ?_ ?_)
          · rw [hcj_app 2 4 q 0 0 (by decide) 1 q0]; decide
          · rw [hcj_app 2 4 q 1 1 (by decide) 4 h1e]; decide
    have h0_1234 : r 0 = 1 ∨ r 0 = 2 ∨ r 0 = 3 ∨ r 0 = 4 := by
      have := (r 0).isLt; have := hv_ne h0
      by_cases c1 : (r 0).val = 1
      · exact Or.inl (Fin.ext c1)
      · by_cases c2 : (r 0).val = 2
        · exact Or.inr (Or.inl (Fin.ext c2))
        · by_cases c3 : (r 0).val = 3
          · exact Or.inr (Or.inr (Or.inl (Fin.ext c3)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (by omega))))
    rcases h0_1234 with h0e | h0e | h0e | h0e
    · exact hn1 r h0e
    · refine hcj (Equiv.swap 1 2) r (hsw0 1 2 (by decide) (by decide)) (hn1 _ ?_)
      rw [hcj_app 1 2 r 0 0 (by decide) 2 h0e]; decide
    · refine hcj (Equiv.swap 1 3) r (hsw0 1 3 (by decide) (by decide)) (hn1 _ ?_)
      rw [hcj_app 1 3 r 0 0 (by decide) 3 h0e]; decide
    · refine hcj (Equiv.swap 1 4) r (hsw0 1 4 (by decide) (by decide)) (hn1 _ ?_)
      rw [hcj_app 1 4 r 0 0 (by decide) 4 h0e]; decide

private lemma gD0_sq (r : Equiv.Perm (Fin 5)) :
    gMul gD0 gD0 r = 3 * gOne r + 2 * gD0 r := by
  refine eq_of_orb12 (g := fun q => 3 * gOne q + 2 * gD0 q)
    (fun s hs => gMul_conj_inv s (gD0_conj hs) (gD0_conj hs))
    (fun s hs q => by rw [gOne_conj, gD0_conj hs]) ?_ r
  intro q hq
  rw [gMul_gD0_left, gOne_eq_evalOne5]
  have hc := eq_of_beq (List.all_eq_true.mp eval_d0sq_12 q (mem_orb12Fns q hq))
  have hf : ∀ a b c d : Fin 5, (⇑((Equiv.swap a b * Equiv.swap c d)⁻¹ * q) : Fin 5 → Fin 5) =
      fun x => sw5 c d (sw5 a b (q x)) := fun _ _ _ _ => funext fun x => by
    simp [mul_inv_rev, sw5_eq]
  change evalD05 _ + evalD05 _ + evalD05 _ = 3 * evalOne5 q + 2 * evalD05 q
  simp only [hf]; exact hc

private lemma gD0_mul_gY (r : Equiv.Perm (Fin 5)) : gMul gD0 gY r = -gY r := by
  refine eq_of_orb12 (g := fun q => -gY q)
    (fun s hs => gMul_conj_inv s (gD0_conj hs) (gY_conj hs))
    (fun s hs q => by rw [gY_conj hs]) ?_ r
  intro q hq
  rw [gMul_gD0_left]
  have hc := eq_of_beq (List.all_eq_true.mp eval_d0y_12 q (mem_orb12Fns q hq))
  have hf : ∀ a b c d : Fin 5, (⇑((Equiv.swap a b * Equiv.swap c d)⁻¹ * q) : Fin 5 → Fin 5) =
      fun x => sw5 c d (sw5 a b (q x)) := fun _ _ _ _ => funext fun x => by
    simp [mul_inv_rev, sw5_eq]
  change evalY5 _ + evalY5 _ + evalY5 _ = -evalY5 q
  simp only [hf]; exact hc

private lemma gY_mul_gD0 (r : Equiv.Perm (Fin 5)) : gMul gY gD0 r = -gY r := by
  rw [gMul_sym_flip gD0_sym gY_sym, gD0_mul_gY, gY_sym]

private lemma gY_sq (r : Equiv.Perm (Fin 5)) :
    gMul gY gY r = 24 * gOne r - 8 * gD0 r + 4 * gY r := by
  refine eq_of_orb12 (g := fun q => 24 * gOne q - 8 * gD0 q + 4 * gY q)
    (fun s hs => gMul_conj_inv s (gY_conj hs) (gY_conj hs))
    (fun s hs q => by rw [gOne_conj, gD0_conj hs, gY_conj hs]) ?_ r
  intro q hq
  rw [gMul_gY_left, gOne_eq_evalOne5]
  have hc := eq_of_beq (List.all_eq_true.mp eval_yy_12 q (mem_orb12Fns q hq))
  have hmap : (yPairs.map fun e =>
      e.2 * gY ((Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2)⁻¹ * q)) =
      (yPairs.map fun e =>
      e.2 * evalY5 (fun x => sw5 e.1.2.1 e.1.2.2 (sw5 e.1.1.1 e.1.1.2 (q x)))) :=
    List.map_congr_left fun e _ => by
      have hf : (⇑((Equiv.swap e.1.1.1 e.1.1.2 * Equiv.swap e.1.2.1 e.1.2.2)⁻¹ * q) : Fin 5 → Fin 5) =
          fun x => sw5 e.1.2.1 e.1.2.2 (sw5 e.1.1.1 e.1.1.2 (q x)) := funext fun x => by
        simp [mul_inv_rev, sw5_eq]
      change e.2 * evalY5 _ = e.2 * evalY5 _; rw [hf]
  rw [hmap]; exact hc

private lemma gM4_sq (r : Equiv.Perm (Fin 5)) : gMul gM4 gM4 r = 24 * gM4 r := by
  have heq : gM4 = fun g => 6 * gOne g - 2 * gD0 g + 2 * gY g := funext gM4_eq_core
  rw [heq]
  simp only [gMul_add_left, gMul_sub_left, gMul_add_right, gMul_sub_right,
    gMul_const_left, gMul_const_right, gMul_gOne_left, gMul_gOne_right,
    gD0_sq, gD0_mul_gY, gY_mul_gD0, gY_sq]
  ring

private def gPk {k : ℕ} (p r : Equiv.Perm (Fin k)) : ℤ := if r = p then 1 else 0

private lemma gMul_gPk_left {k : ℕ} (p : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin k) → ℤ)
    (r : Equiv.Perm (Fin k)) : gMul (gPk p) b r = b (p⁻¹ * r) := by
  unfold gMul gPk
  rw [sum_eq_single p]
  · simp
  · intro g _ hne; simp [hne]
  · intro h; exact (h (mem_univ _)).elim

private lemma gMul_gPk_gPk {k : ℕ} (p q r : Equiv.Perm (Fin k)) :
    gMul (gPk p) (gPk q) r = gPk (p * q) r := by
  rw [gMul_gPk_left]; unfold gPk
  by_cases h : p⁻¹ * r = q
  · rw [if_pos h, if_pos (by rw [← h, mul_inv_cancel_left])]
  · rw [if_neg h, if_neg (by intro he; exact h (by rw [he, inv_mul_cancel_left]))]

private lemma gPk_inv {k : ℕ} (p r : Equiv.Perm (Fin k)) : gPk p r⁻¹ = gPk p⁻¹ r := by
  unfold gPk
  by_cases h : r⁻¹ = p
  · rw [if_pos h, if_pos (by rw [← h, inv_inv])]
  · rw [if_neg h, if_neg (by intro he; exact h (by rw [he, inv_inv]))]

private lemma g2_id_01 (r : Equiv.Perm (Fin 3)) :
    gAnti (gSw 0 1) (gA 0 1 2) r = 2 * gOne r := by
  have hg : ∀ u v : Fin 3, gSw u v = gPk (Equiv.swap u v) := fun _ _ => rfl
  unfold gAnti gA
  simp only [hg, gMul_add_left, gMul_sub_left, gMul_add_right, gMul_sub_right, gMul_gPk_gPk]
  rw [show Equiv.swap (0:Fin 3) 1 * Equiv.swap 0 1 = 1 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (0:Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 1 2 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 0 2 from Equiv.ext fun x => by fin_cases x <;> decide]
  change gPk 1 r + _ - _ + (_ + _ - _) = 2 * gPk 1 r
  ring

private lemma g2_id_sq (r : Equiv.Perm (Fin 3)) :
    gAnti (gSw 0 1) (gSw 0 2) r + gMul (gA 0 1 2) (gA 0 1 2) r = 3 * gOne r := by
  have hg : ∀ u v : Fin 3, gSw u v = gPk (Equiv.swap u v) := fun _ _ => rfl
  unfold gAnti gA
  simp only [hg, gMul_add_left, gMul_sub_left, gMul_add_right, gMul_sub_right, gMul_gPk_gPk]
  rw [show Equiv.swap (0:Fin 3) 1 * Equiv.swap 0 1 = 1 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (0:Fin 3) 2 * Equiv.swap 0 2 = 1 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (1:Fin 3) 2 * Equiv.swap 1 2 = 1 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (0:Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 1 2 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 2 = Equiv.swap 0 1 * Equiv.swap 1 2 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 1 * Equiv.swap 1 2 from rfl,
      show Equiv.swap (0:Fin 3) 1 * Equiv.swap 0 2 = Equiv.swap 0 2 * Equiv.swap 1 2 from Equiv.ext fun x => by fin_cases x <;> decide,
      show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 2 * Equiv.swap 1 2 from Equiv.ext fun x => by fin_cases x <;> decide]
  change _ + _ + (gPk 1 r + _ - _ + (_ + gPk 1 r - _) - (_ + _ - gPk 1 r)) = 3 * gPk 1 r
  ring

private def gSgn4 (r : Equiv.Perm (Fin 4)) : ℤ := (((Equiv.Perm.sign r : ℤˣ) : ℤ))
private def gA4 (r : Equiv.Perm (Fin 4)) : ℤ := if Equiv.Perm.sign r = 1 then 1 else 0
private def gC4 (r : Equiv.Perm (Fin 4)) : ℤ :=
  ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j), gSw i j r
private def gV4 (r : Equiv.Perm (Fin 4)) : ℤ :=
  gPk 1 r + gPk (Equiv.swap 0 1 * Equiv.swap 2 3) r +
  gPk (Equiv.swap 0 2 * Equiv.swap 1 3) r + gPk (Equiv.swap 0 3 * Equiv.swap 1 2) r
private def gP22 (r : Equiv.Perm (Fin 4)) : ℤ := 3 * gV4 r - gA4 r
private def gP211 (r : Equiv.Perm (Fin 4)) : ℤ :=
  2 * (4 * gOne r - gV4 r + (1 - gA4 r) - 2 * gC4 r)
private def gM3 (r : Equiv.Perm (Fin 4)) : ℤ :=
  4 * gOne r - gAnti (gSw 0 1) (gA 0 2 3) r - gAnti (gA 0 1 2) (gA 0 1 3) r

private lemma gSgn4_sym (r : Equiv.Perm (Fin 4)) : gSgn4 r⁻¹ = gSgn4 r := by
  unfold gSgn4; simp [Equiv.Perm.sign_inv]

private lemma gA4_eq_sgn (r : Equiv.Perm (Fin 4)) : 2 * gA4 r = 1 + gSgn4 r := by
  unfold gA4 gSgn4
  rcases Int.units_eq_one_or (Equiv.Perm.sign r) with h | h <;> simp [h]

private lemma gA4_sym (r : Equiv.Perm (Fin 4)) : gA4 r⁻¹ = gA4 r := by
  unfold gA4; simp [Equiv.Perm.sign_inv]

private lemma gC4_eq_sum (r : Equiv.Perm (Fin 4)) :
    gC4 r = gPk (Equiv.swap 0 1) r + gPk (Equiv.swap 0 2) r + gPk (Equiv.swap 0 3) r +
            gPk (Equiv.swap 1 2) r + gPk (Equiv.swap 1 3) r + gPk (Equiv.swap 2 3) r := by
  unfold gC4
  rw [Fin.sum_univ_four]
  have f0 : univ.filter (fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
  have f1 : univ.filter (fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
  have f2 : univ.filter (fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
  have f3 : univ.filter (fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
  rw [f0, f1, f2, f3,
      sum_insert (by decide : (1:Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      sum_insert (by decide : (2:Fin 4) ∉ ({3} : Finset (Fin 4))),
      sum_singleton,
      sum_insert (by decide : (2:Fin 4) ∉ ({3} : Finset (Fin 4))),
      sum_singleton, sum_singleton, sum_empty]
  change (gPk _ r + (gPk _ r + gPk _ r)) + (gPk _ r + gPk _ r) + gPk _ r + 0 = _
  ring

private lemma gC4_sym (r : Equiv.Perm (Fin 4)) : gC4 r⁻¹ = gC4 r := by
  have hs : ∀ a b : Fin 4, (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap
  rw [gC4_eq_sum, gC4_eq_sum]; simp only [gPk_inv, hs]

private lemma gV4_sym (r : Equiv.Perm (Fin 4)) : gV4 r⁻¹ = gV4 r := by
  unfold gV4; simp only [gPk_inv, inv_one,
    show (Equiv.swap (0:Fin 4) 1 * Equiv.swap 2 3)⁻¹ = Equiv.swap 0 1 * Equiv.swap 2 3 from
      Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 2 * Equiv.swap 1 3)⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 from
      Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 3 * Equiv.swap 1 2)⁻¹ = Equiv.swap 0 3 * Equiv.swap 1 2 from
      Equiv.ext fun x => by fin_cases x <;> decide]

private lemma gP22_sym (r : Equiv.Perm (Fin 4)) : gP22 r⁻¹ = gP22 r := by
  unfold gP22; rw [gV4_sym, gA4_sym]

private lemma gP211_sym (r : Equiv.Perm (Fin 4)) : gP211 r⁻¹ = gP211 r := by
  unfold gP211; rw [gV4_sym, gA4_sym, gC4_sym]
  unfold gOne; by_cases h : r = 1
  · subst h; simp
  · rw [if_neg (by simpa using h), if_neg h]

private lemma card_perm4 : (Fintype.card (Equiv.Perm (Fin 4)) : ℤ) = 24 := by
  have : Fintype.card (Equiv.Perm (Fin 4)) = Nat.factorial 4 := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [this]; norm_num

private lemma sum_gSgn4 : (∑ g : Equiv.Perm (Fin 4), gSgn4 g) = 0 := by
  have hneg : ∑ g : Equiv.Perm (Fin 4), gSgn4 g = -∑ g : Equiv.Perm (Fin 4), gSgn4 g := by
    rw [← sum_neg_distrib]
    refine (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap (0:Fin 4) 1)) gSgn4).symm.trans ?_
    refine sum_congr rfl fun g _ => ?_
    unfold gSgn4
    have hsw : Equiv.Perm.sign (Equiv.swap (0:Fin 4) 1) = -1 := Equiv.Perm.sign_swap (by decide)
    simp [map_mul, hsw]
  linarith

private lemma gSgn4_sq (r : Equiv.Perm (Fin 4)) : gMul gSgn4 gSgn4 r = 24 * gSgn4 r := by
  unfold gMul gSgn4
  have hterm : ∀ g : Equiv.Perm (Fin 4),
      (((Equiv.Perm.sign g : ℤˣ) : ℤ) * ((Equiv.Perm.sign (g⁻¹ * r) : ℤˣ) : ℤ)) =
      ((Equiv.Perm.sign r : ℤˣ) : ℤ) := fun g => by
    rw [map_mul, map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
  simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul, card_perm4]

private lemma gA4_sq (r : Equiv.Perm (Fin 4)) : gMul gA4 gA4 r = 12 * gA4 r := by
  have h4 : 4 * gMul gA4 gA4 r = gMul (fun g => 1 + gSgn4 g) (fun g => 1 + gSgn4 g) r := by
    unfold gMul; rw [mul_sum]; refine sum_congr rfl fun g _ => ?_
    have h1 := gA4_eq_sgn g; have h2 := gA4_eq_sgn (g⁻¹ * r)
    dsimp only
    rw [← h1, ← h2]; ring
  have hc1 : gMul (fun _ => 1) (fun _ => (1 : ℤ)) r = 24 := by
    unfold gMul; simp [card_perm4]
  have hc2 : gMul (fun _ => 1) gSgn4 r = 0 := by
    unfold gMul
    simp only [one_mul]
    refine (Equiv.sum_comp (Equiv.mulLeft r) (fun g => gSgn4 (g⁻¹ * r))).symm.trans ?_
    refine (sum_congr rfl fun g _ => ?_).trans sum_gSgn4
    dsimp only [Equiv.coe_mulLeft]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, gSgn4_sym]
  have hc3 : gMul gSgn4 (fun _ => 1) r = 0 := by
    unfold gMul; simpa using sum_gSgn4
  rw [gMul_add_left, gMul_add_right, gMul_add_right, hc1, hc2, hc3, gSgn4_sq] at h4
  have := gA4_eq_sgn r; linarith

private lemma gOneMinA4_sq (r : Equiv.Perm (Fin 4)) :
    gMul (fun g => 1 - gA4 g) (fun g => 1 - gA4 g) r = 12 * gA4 r := by
  have hc1 : gMul (fun _ => 1) (fun _ => (1 : ℤ)) r = 24 := by unfold gMul; simp [card_perm4]
  have hc2 : gMul (fun _ => 1) gA4 r = 12 := by
    unfold gMul
    have h2 : 2 * ∑ g : Equiv.Perm (Fin 4), gA4 (g⁻¹ * r) =
        ∑ g : Equiv.Perm (Fin 4), (1 + gSgn4 (g⁻¹ * r)) := by
      rw [mul_sum]; exact sum_congr rfl fun g _ => gA4_eq_sgn _
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_perm4] at h2
    have h0 : ∑ g : Equiv.Perm (Fin 4), gSgn4 (g⁻¹ * r) = 0 := by
      refine (Equiv.sum_comp (Equiv.mulLeft r) (fun g => gSgn4 (g⁻¹ * r))).symm.trans ?_
      refine (sum_congr rfl fun g _ => ?_).trans sum_gSgn4
      dsimp only [Equiv.coe_mulLeft]
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, gSgn4_sym]
    simp only [one_mul]; linarith
  have hc3 : gMul gA4 (fun _ => 1) r = 12 := by
    unfold gMul
    have h2 : 2 * ∑ g : Equiv.Perm (Fin 4), gA4 g =
        ∑ g : Equiv.Perm (Fin 4), (1 + gSgn4 g) := by
      rw [mul_sum]; exact sum_congr rfl fun g _ => gA4_eq_sgn _
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_perm4, sum_gSgn4] at h2
    simp only [mul_one]; linarith
  rw [gMul_sub_left, gMul_sub_right, gMul_sub_right, hc1, hc2, hc3, gA4_sq]; ring

private lemma gMul_gV4_left (b : Equiv.Perm (Fin 4) → ℤ) (r : Equiv.Perm (Fin 4)) :
    gMul gV4 b r =
      b r + b (Equiv.swap 0 1 * Equiv.swap 2 3 * r) +
      b (Equiv.swap 0 2 * Equiv.swap 1 3 * r) +
      b (Equiv.swap 0 3 * Equiv.swap 1 2 * r) := by
  have heq : gV4 = fun g => gPk 1 g + gPk (Equiv.swap 0 1 * Equiv.swap 2 3) g +
      gPk (Equiv.swap 0 2 * Equiv.swap 1 3) g + gPk (Equiv.swap 0 3 * Equiv.swap 1 2) g := rfl
  rw [heq, gMul_add_left, gMul_add_left, gMul_add_left,
      gMul_gPk_left, gMul_gPk_left, gMul_gPk_left, gMul_gPk_left,
      inv_one, one_mul,
      show (Equiv.swap (0:Fin 4) 1 * Equiv.swap 2 3)⁻¹ = Equiv.swap 0 1 * Equiv.swap 2 3 from
        Equiv.ext fun x => by fin_cases x <;> decide,
      show (Equiv.swap (0:Fin 4) 2 * Equiv.swap 1 3)⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 from
        Equiv.ext fun x => by fin_cases x <;> decide,
      show (Equiv.swap (0:Fin 4) 3 * Equiv.swap 1 2)⁻¹ = Equiv.swap 0 3 * Equiv.swap 1 2 from
        Equiv.ext fun x => by fin_cases x <;> decide]

private lemma gMul_gC4_left (b : Equiv.Perm (Fin 4) → ℤ) (r : Equiv.Perm (Fin 4)) :
    gMul gC4 b r =
      b (Equiv.swap 0 1 * r) + b (Equiv.swap 0 2 * r) + b (Equiv.swap 0 3 * r) +
      b (Equiv.swap 1 2 * r) + b (Equiv.swap 1 3 * r) + b (Equiv.swap 2 3 * r) := by
  have hs : ∀ a b : Fin 4, (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap
  rw [show gC4 = _ from funext gC4_eq_sum]
  simp only [gMul_add_left, gMul_gPk_left, hs]

private lemma gV4_sq (r : Equiv.Perm (Fin 4)) : gMul gV4 gV4 r = 4 * gV4 r := by
  have heq : gV4 = fun g => gPk 1 g + gPk (Equiv.swap 0 1 * Equiv.swap 2 3) g +
      gPk (Equiv.swap 0 2 * Equiv.swap 1 3) g + gPk (Equiv.swap 0 3 * Equiv.swap 1 2) g := rfl
  rw [heq]
  simp only [gMul_add_left, gMul_add_right, gMul_gPk_gPk, one_mul, mul_one,
    show (Equiv.swap (0:Fin 4) 1 * Equiv.swap 2 3) * (Equiv.swap 0 1 * Equiv.swap 2 3) = 1 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 2 * Equiv.swap 1 3) * (Equiv.swap 0 2 * Equiv.swap 1 3) = 1 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 3 * Equiv.swap 1 2) * (Equiv.swap 0 3 * Equiv.swap 1 2) = 1 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 1 * Equiv.swap 2 3) * (Equiv.swap 0 2 * Equiv.swap 1 3) = Equiv.swap 0 3 * Equiv.swap 1 2 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 2 * Equiv.swap 1 3) * (Equiv.swap 0 1 * Equiv.swap 2 3) = Equiv.swap 0 3 * Equiv.swap 1 2 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 1 * Equiv.swap 2 3) * (Equiv.swap 0 3 * Equiv.swap 1 2) = Equiv.swap 0 2 * Equiv.swap 1 3 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 3 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 2 3) = Equiv.swap 0 2 * Equiv.swap 1 3 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 2 * Equiv.swap 1 3) * (Equiv.swap 0 3 * Equiv.swap 1 2) = Equiv.swap 0 1 * Equiv.swap 2 3 from Equiv.ext fun x => by fin_cases x <;> decide,
    show (Equiv.swap (0:Fin 4) 3 * Equiv.swap 1 2) * (Equiv.swap 0 2 * Equiv.swap 1 3) = Equiv.swap 0 1 * Equiv.swap 2 3 from Equiv.ext fun x => by fin_cases x <;> decide]
  ring

private lemma gV4_mul_gA4 (r : Equiv.Perm (Fin 4)) : gMul gV4 gA4 r = 4 * gA4 r := by
  have hsgn : ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
      Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1 := fun a b c d h1 h2 => by
    rw [map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]; decide
  rw [gMul_gV4_left]; unfold gA4
  simp only [map_mul,
    hsgn 0 1 2 3 (by decide) (by decide),
    hsgn 0 2 1 3 (by decide) (by decide),
    hsgn 0 3 1 2 (by decide) (by decide), one_mul]
  ring

private lemma gA4_mul_gV4 (r : Equiv.Perm (Fin 4)) : gMul gA4 gV4 r = 4 * gA4 r := by
  rw [gMul_sym_flip gV4_sym gA4_sym, gV4_mul_gA4, gA4_sym]

private lemma gV4_mul_oneMinA4 (r : Equiv.Perm (Fin 4)) :
    gMul gV4 (fun g => 1 - gA4 g) r = 4 * (1 - gA4 r) := by
  rw [gMul_sub_right, gV4_mul_gA4]
  have : gMul gV4 (fun _ => (1 : ℤ)) r = 4 := by rw [gMul_gV4_left]; ring
  rw [this]; ring

private lemma gOneMinA4_mul_gV4 (r : Equiv.Perm (Fin 4)) :
    gMul (fun g => 1 - gA4 g) gV4 r = 4 * (1 - gA4 r) := by
  have hsym : ∀ g, 1 - gA4 g⁻¹ = 1 - gA4 g := fun g => by rw [gA4_sym]
  rw [gMul_sym_flip gV4_sym hsym, gV4_mul_oneMinA4, gA4_sym]

private lemma gOneMinA4_mul_gC4 (r : Equiv.Perm (Fin 4)) :
    gMul (fun g => 1 - gA4 g) gC4 r = 6 * gA4 r := by
  rw [gMul_sym_flip gC4_sym (fun g => by rw [gA4_sym]), gMul_gC4_left]
  unfold gA4
  simp only [map_mul,
    Equiv.Perm.sign_swap (by decide : (0:Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (0:Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0:Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1:Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (1:Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2:Fin 4) ≠ 3), Equiv.Perm.sign_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign r) with h | h <;> simp [h]

private lemma gC4_mul_oneMinA4 (r : Equiv.Perm (Fin 4)) :
    gMul gC4 (fun g => 1 - gA4 g) r = 6 * gA4 r := by
  rw [gMul_sym_flip (fun g => by rw [gA4_sym]) gC4_sym, gOneMinA4_mul_gC4, gA4_sym]

-- Tiny exact `Fin 4 → Fin 4` checker on the 24 elements of `S_4`
private def sw4 (a b x : Fin 4) : Fin 4 := if x == a then b else if x == b then a else x
private lemma sw4_eq (a b x : Fin 4) : sw4 a b x = Equiv.swap a b x := by
  unfold sw4; by_cases ha : x = a
  · subst ha; simp
  · by_cases hb : x = b
    · subst hb; simp [ha]
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
private def isC4b (p : Fin 4 → Fin 4) : Bool :=
  let fx := (if p 0 == 0 then 1 else 0) + (if p 1 == 1 then 1 else 0) +
            (if p 2 == 2 then 1 else 0) + (if p 3 == 3 then 1 else 0)
  fx == 2 && p (p 0) == 0 && p (p 1) == 1 && p (p 2) == 2 && p (p 3) == 3
private def isA4b (p : Fin 4 → Fin 4) : Bool :=
  let inv := (if p 0 > p 1 then 1 else 0) + (if p 0 > p 2 then 1 else 0) + (if p 0 > p 3 then 1 else 0) +
             (if p 1 > p 2 then 1 else 0) + (if p 1 > p 3 then 1 else 0) + (if p 2 > p 3 then 1 else 0)
  inv % 2 == 0
private def isV4b (p : Fin 4 → Fin 4) : Bool :=
  p (p 0) == 0 && p (p 1) == 1 && p (p 2) == 2 && p (p 3) == 3 &&
  ((p 0 == 0 && p 1 == 1 && p 2 == 2 && p 3 == 3) ||
   (p 0 != 0 && p 1 != 1 && p 2 != 2 && p 3 != 3))
private def isOne4b (p : Fin 4 → Fin 4) : Bool :=
  p 0 == 0 && p 1 == 1 && p 2 == 2 && p 3 == 3
private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  let a4 : List (Fin 4) := [0, 1, 2, 3]
  a4.flatMap fun a => (a4.filter (· != a)).flatMap fun b =>
  (a4.filter (fun x => x != a && x != b)).flatMap fun c =>
  (a4.filter (fun x => x != a && x != b && x != c)).map fun d => (a, b, c, d)
private def app4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (x : Fin 4) : Fin 4 :=
  match x.val with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2
private lemma mem_perms4 (r : Equiv.Perm (Fin 4)) : (r 0, r 1, r 2, r 3) ∈ perms4 := by
  have hi : ∀ i j : Fin 4, i ≠ j → r i ≠ r j := fun _ _ h he => h (r.injective he)
  have hm : ∀ x : Fin 4, x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by decide
  simp only [perms4, List.mem_flatMap, List.mem_filter, List.mem_map, bne_iff_ne, Bool.and_eq_true]
  exact ⟨r 0, hm _, r 1, ⟨hm _, hi 1 0 (by decide)⟩,
    r 2, ⟨hm _, hi 2 0 (by decide), hi 2 1 (by decide)⟩,
    r 3, ⟨hm _, ⟨hi 3 0 (by decide), hi 3 1 (by decide)⟩, hi 3 2 (by decide)⟩, rfl⟩
private lemma app4_eq (r : Equiv.Perm (Fin 4)) : app4 (r 0, r 1, r 2, r 3) = r :=
  funext fun x => by fin_cases x <;> rfl

private lemma gC4_eq_b (r : Equiv.Perm (Fin 4)) : gC4 r = if isC4b r then 1 else 0 := by
  have hok : perms4.all (fun t =>
      let p := app4 t
      let eq4 (q : Fin 4 → Fin 4) : Bool := p 0 == q 0 && p 1 == q 1 && p 2 == q 2 && p 3 == q 3
      ((if eq4 (sw4 0 1) then 1 else 0) + (if eq4 (sw4 0 2) then 1 else 0) +
       (if eq4 (sw4 0 3) then 1 else 0) + (if eq4 (sw4 1 2) then 1 else 0) +
       (if eq4 (sw4 1 3) then 1 else 0) + (if eq4 (sw4 2 3) then 1 else 0) : ℤ) ==
      (if isC4b p then 1 else 0)) = true := by decide +kernel
  have hm := eq_of_beq (List.all_eq_true.mp hok _ (mem_perms4 r))
  rw [app4_eq] at hm
  have heq : ∀ a b : Fin 4,
      (r 0 == sw4 a b 0 && r 1 == sw4 a b 1 && r 2 == sw4 a b 2 && r 3 == sw4 a b 3) =
      decide (r = Equiv.swap a b) := fun a b => Bool.eq_iff_iff.mpr <| by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, sw4_eq]
    exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => Equiv.ext fun x => by fin_cases x <;> simp [*],
      fun h => ⟨⟨⟨congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h,
                  congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h⟩,
                  congrArg (fun p : Equiv.Perm (Fin 4) => p 2) h⟩,
                  congrArg (fun p : Equiv.Perm (Fin 4) => p 3) h⟩⟩
  rw [gC4_eq_sum]; unfold gPk
  simp only [heq, decide_eq_true_eq] at hm
  exact hm

private lemma gV4_eq_b (r : Equiv.Perm (Fin 4)) : gV4 r = if isV4b r then 1 else 0 := by
  have hok : perms4.all (fun t =>
      let p := app4 t
      let eq4 (q : Fin 4 → Fin 4) : Bool := p 0 == q 0 && p 1 == q 1 && p 2 == q 2 && p 3 == q 3
      ((if eq4 id then 1 else 0) +
       (if eq4 (fun x => sw4 0 1 (sw4 2 3 x)) then 1 else 0) +
       (if eq4 (fun x => sw4 0 2 (sw4 1 3 x)) then 1 else 0) +
       (if eq4 (fun x => sw4 0 3 (sw4 1 2 x)) then 1 else 0) : ℤ) ==
      (if isV4b p then 1 else 0)) = true := by decide +kernel
  have hm := eq_of_beq (List.all_eq_true.mp hok _ (mem_perms4 r))
  rw [app4_eq] at hm
  have heq : ∀ q : Equiv.Perm (Fin 4),
      (r 0 == q 0 && r 1 == q 1 && r 2 == q 2 && r 3 == q 3) = decide (r = q) := fun q =>
    Bool.eq_iff_iff.mpr <| by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => Equiv.ext fun x => by fin_cases x <;> simp [*],
        fun h => ⟨⟨⟨congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h,
                    congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h⟩,
                    congrArg (fun p : Equiv.Perm (Fin 4) => p 2) h⟩,
                    congrArg (fun p : Equiv.Perm (Fin 4) => p 3) h⟩⟩
  have hf : ∀ a b c d x : Fin 4, sw4 a b (sw4 c d x) = (Equiv.swap a b * Equiv.swap c d) x :=
    fun _ _ _ _ x => by simp [sw4_eq]
  have hid : (id : Fin 4 → Fin 4) = ⇑(1 : Equiv.Perm (Fin 4)) := rfl
  unfold gV4 gPk
  simp only [hid, hf, heq, decide_eq_true_eq] at hm
  exact hm

private lemma gA4_eq_b (r : Equiv.Perm (Fin 4)) : gA4 r = if isA4b r then 1 else 0 := by
  have hsgn : Equiv.Perm.sign r = if isA4b r then 1 else -1 := by
    have hswap_mul : ∀ (s : Equiv.Perm (Fin 4)) (a b : Fin 4), a ≠ b →
        isA4b ⇑(Equiv.swap a b * s) = !isA4b ⇑s := fun s a b hab => by
      have hok : perms4.all (fun t =>
          isA4b (fun x => sw4 a b (app4 t x)) == !isA4b (app4 t)) = true := by
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide +kernel
      have hm := eq_of_beq (List.all_eq_true.mp hok _ (mem_perms4 s))
      rw [app4_eq] at hm
      convert hm using 2; funext x; change (Equiv.swap a b) (s x) = sw4 a b (s x); simp [sw4_eq]
    have h1 : isA4b ⇑(1 : Equiv.Perm (Fin 4)) = true := by decide
    have hswap_gen : ∀ q : Equiv.Perm (Fin 4),
        Equiv.Perm.sign q = if isA4b ⇑q then 1 else -1 := fun q => by
      induction q using Equiv.Perm.swap_induction_on with
      | one => rw [h1]; simp
      | swap_mul p a b hab ih =>
        rw [map_mul, Equiv.Perm.sign_swap hab, ih, hswap_mul p a b hab]
        cases isA4b ⇑p <;> simp
    exact hswap_gen r
  unfold gA4; rw [hsgn]; cases isA4b r <;> simp

private lemma gOne_eq_b (r : Equiv.Perm (Fin 4)) : gOne r = if isOne4b r then 1 else 0 := by
  unfold gOne isOne4b
  have h : (r 0 == 0 && r 1 == 1 && r 2 == 2 && r 3 == 3) = decide (r = 1) :=
    Bool.eq_iff_iff.mpr <| by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => Equiv.ext fun x => by fin_cases x <;> simp [*],
        fun h => ⟨⟨⟨congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h,
                    congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h⟩,
                    congrArg (fun p : Equiv.Perm (Fin 4) => p 2) h⟩,
                    congrArg (fun p : Equiv.Perm (Fin 4) => p 3) h⟩⟩
  rw [h]; simp

private lemma gV4_mul_gC4 (r : Equiv.Perm (Fin 4)) : gMul gV4 gC4 r = 2 * (1 - gA4 r) := by
  have hok : perms4.all (fun t =>
      let p := app4 t
      ((if isC4b p then 1 else 0) +
       (if isC4b (fun x => sw4 0 1 (sw4 2 3 (p x))) then 1 else 0) +
       (if isC4b (fun x => sw4 0 2 (sw4 1 3 (p x))) then 1 else 0) +
       (if isC4b (fun x => sw4 0 3 (sw4 1 2 (p x))) then 1 else 0) : ℤ) ==
      2 * (1 - if isA4b p then 1 else 0)) = true := by decide +kernel
  have hm := eq_of_beq (List.all_eq_true.mp hok _ (mem_perms4 r))
  rw [app4_eq] at hm
  rw [gMul_gV4_left, gC4_eq_b, gC4_eq_b, gC4_eq_b, gC4_eq_b, gA4_eq_b]
  have hf : ∀ a b c d : Fin 4, ⇑(Equiv.swap a b * Equiv.swap c d * r) =
      fun x => sw4 a b (sw4 c d (r x)) := fun _ _ _ _ => funext fun x => by simp [sw4_eq]
  simp only [hf]; exact hm

private lemma gC4_mul_gV4 (r : Equiv.Perm (Fin 4)) : gMul gC4 gV4 r = 2 * (1 - gA4 r) := by
  rw [gMul_sym_flip gV4_sym gC4_sym, gV4_mul_gC4, gA4_sym]

private lemma gC4_sq (r : Equiv.Perm (Fin 4)) :
    gMul gC4 gC4 r = 4 * gOne r - gV4 r + 3 * gA4 r := by
  have hok : perms4.all (fun t =>
      let p := app4 t
      ((if isC4b (fun x => sw4 0 1 (p x)) then 1 else 0) +
       (if isC4b (fun x => sw4 0 2 (p x)) then 1 else 0) +
       (if isC4b (fun x => sw4 0 3 (p x)) then 1 else 0) +
       (if isC4b (fun x => sw4 1 2 (p x)) then 1 else 0) +
       (if isC4b (fun x => sw4 1 3 (p x)) then 1 else 0) +
       (if isC4b (fun x => sw4 2 3 (p x)) then 1 else 0) : ℤ) ==
      4 * (if isOne4b p then 1 else 0) - (if isV4b p then 1 else 0) +
      3 * (if isA4b p then 1 else 0)) = true := by decide +kernel
  have hm := eq_of_beq (List.all_eq_true.mp hok _ (mem_perms4 r))
  rw [app4_eq] at hm
  rw [gMul_gC4_left, gOne_eq_b, gV4_eq_b, gA4_eq_b]
  simp only [gC4_eq_b]
  have hf : ∀ a b : Fin 4, ⇑(Equiv.swap a b * r) = fun x => sw4 a b (r x) :=
    fun _ _ => funext fun x => by simp [sw4_eq]
  simp only [hf]; exact hm

private lemma gP22_sq (r : Equiv.Perm (Fin 4)) : gMul gP22 gP22 r = 12 * gP22 r := by
  have heq : gP22 = fun g => 3 * gV4 g - gA4 g := rfl
  rw [heq]
  simp only [gMul_sub_left, gMul_sub_right, gMul_const_left, gMul_const_right,
    gV4_sq, gV4_mul_gA4, gA4_mul_gV4, gA4_sq]
  ring

private lemma gP211_sq (r : Equiv.Perm (Fin 4)) : gMul gP211 gP211 r = 16 * gP211 r := by
  let U : Equiv.Perm (Fin 4) → ℤ := fun g => 4 * gOne g - gV4 g
  let W : Equiv.Perm (Fin 4) → ℤ := fun g => 1 - gA4 g
  let Z : Equiv.Perm (Fin 4) → ℤ := fun g => W g - 2 * gC4 g
  have hU_sq : ∀ q, gMul U U q = 4 * U q := fun q => by
    dsimp [U]; simp only [gMul_sub_left, gMul_sub_right, gMul_const_left, gMul_const_right,
      gMul_gOne_left, gMul_gOne_right, gV4_sq]; ring
  have hV4_Z : ∀ q, gMul gV4 Z q = 0 := fun q => by
    dsimp [Z]; rw [gMul_sub_right, gMul_const_right, gV4_mul_oneMinA4, gV4_mul_gC4]; ring
  have hZ_V4 : ∀ q, gMul Z gV4 q = 0 := fun q => by
    dsimp [Z]; rw [gMul_sub_left, gMul_const_left, gOneMinA4_mul_gV4, gC4_mul_gV4]; ring
  have hUZ : ∀ q, gMul U Z q = 4 * Z q := fun q => by
    dsimp [U]; rw [gMul_sub_left, gMul_const_left, gMul_gOne_left, hV4_Z]; ring
  have hZU : ∀ q, gMul Z U q = 4 * Z q := fun q => by
    dsimp [U]; rw [gMul_sub_right, gMul_const_right, gMul_gOne_right, hZ_V4]; ring
  have hZ_sq : ∀ q, gMul Z Z q = 4 * U q := fun q => by
    have h1 := gMul_sub_left W (fun g => 2 * gC4 g) Z q
    have h2 := gMul_sub_right W W (fun g => 2 * gC4 g) q
    have h3 := gMul_sub_right gC4 W (fun g => 2 * gC4 g) q
    have h4 : gMul (fun g => 2 * gC4 g) Z q = 2 * gMul gC4 Z q := gMul_const_left 2 gC4 Z q
    have h5 : gMul W (fun g => 2 * gC4 g) q = 2 * gMul W gC4 q := gMul_const_right 2 W gC4 q
    have h6 : gMul gC4 (fun g => 2 * gC4 g) q = 2 * gMul gC4 gC4 q := gMul_const_right 2 gC4 gC4 q
    have hW1 : gMul W W q = 12 * gA4 q := gOneMinA4_sq q
    have hW2 : gMul W gC4 q = 6 * gA4 q := gOneMinA4_mul_gC4 q
    have hW3 : gMul gC4 W q = 6 * gA4 q := gC4_mul_oneMinA4 q
    have hC := gC4_sq q
    calc gMul Z Z q = gMul W Z q - 2 * gMul gC4 Z q := by
          rw [show gMul Z Z q = gMul (fun g => W g - 2 * gC4 g) Z q from rfl, h1, h4]
      _ = (gMul W W q - 2 * gMul W gC4 q) - 2 * (gMul gC4 W q - 2 * gMul gC4 gC4 q) := by
          rw [show gMul W Z q = gMul W (fun g => W g - 2 * gC4 g) q from rfl,
              show gMul gC4 Z q = gMul gC4 (fun g => W g - 2 * gC4 g) q from rfl,
              h2, h3, h5, h6]
      _ = 4 * U q := by rw [hW1, hW2, hW3, hC]; dsimp [U]; ring
  have heq : gP211 = fun g => 2 * (U g + Z g) := funext fun g => by
    unfold gP211; dsimp [U, W, Z]; ring
  rw [heq]
  simp only [gMul_const_left, gMul_const_right, gMul_add_left, gMul_add_right,
    hU_sq, hUZ, hZU, hZ_sq]
  ring

private lemma gK4_sos24 (r : Equiv.Perm (Fin 4)) :
    24 * (2 * gOne r - gC4 r) + 4 = 4 * gP22 r + 6 * gP211 r + 8 * gSgn4 r := by
  have hs := gA4_eq_sgn r
  unfold gP22 gP211; linarith

private lemma gM3_eq_gP22 (r : Equiv.Perm (Fin 4)) : gM3 r = gP22 r := by
  have hg : ∀ u v : Fin 4, gSw u v = gPk (Equiv.swap u v) := fun _ _ => rfl
  have hexp : gM3 r = 4 * gPk 1 r -
      (gPk (Equiv.swap 0 1 * Equiv.swap 0 2) r + gPk (Equiv.swap 0 1 * Equiv.swap 0 3) r -
       gPk (Equiv.swap 0 1 * Equiv.swap 2 3) r +
       (gPk (Equiv.swap 0 2 * Equiv.swap 0 1) r + gPk (Equiv.swap 0 3 * Equiv.swap 0 1) r -
        gPk (Equiv.swap 2 3 * Equiv.swap 0 1) r)) -
      (gPk (Equiv.swap 0 1 * Equiv.swap 0 1) r + gPk (Equiv.swap 0 1 * Equiv.swap 0 3) r -
       gPk (Equiv.swap 0 1 * Equiv.swap 1 3) r +
       (gPk (Equiv.swap 0 2 * Equiv.swap 0 1) r + gPk (Equiv.swap 0 2 * Equiv.swap 0 3) r -
        gPk (Equiv.swap 0 2 * Equiv.swap 1 3) r) -
       (gPk (Equiv.swap 1 2 * Equiv.swap 0 1) r + gPk (Equiv.swap 1 2 * Equiv.swap 0 3) r -
        gPk (Equiv.swap 1 2 * Equiv.swap 1 3) r) +
       (gPk (Equiv.swap 0 1 * Equiv.swap 0 1) r + gPk (Equiv.swap 0 1 * Equiv.swap 0 2) r -
        gPk (Equiv.swap 0 1 * Equiv.swap 1 2) r +
        (gPk (Equiv.swap 0 3 * Equiv.swap 0 1) r + gPk (Equiv.swap 0 3 * Equiv.swap 0 2) r -
         gPk (Equiv.swap 0 3 * Equiv.swap 1 2) r) -
        (gPk (Equiv.swap 1 3 * Equiv.swap 0 1) r + gPk (Equiv.swap 1 3 * Equiv.swap 0 2) r -
         gPk (Equiv.swap 1 3 * Equiv.swap 1 2) r))) := by
    unfold gM3 gAnti gA gOne
    simp only [hg, gMul_add_left, gMul_sub_left, gMul_add_right, gMul_sub_right, gMul_gPk_gPk]
    rw [show (if r = 1 then (1 : ℤ) else 0) = gPk 1 r from rfl]
    ring
  rw [hexp]
  have heq : ∀ (p q : Equiv.Perm (Fin 4)), (∀ x : Fin 4, p x = q x) → p = q := fun _ _ h => Equiv.ext h
  have hsw : ∀ (p q : Equiv.Perm (Fin 4)), (∀ x : Fin 4, p x = q x) → gPk p r = gPk q r :=
    fun _ _ h => by rw [heq _ _ h]
  rw [hsw (Equiv.swap 2 3 * Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 2 3) (fun x => by fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]),
      hsw (Equiv.swap 0 1 * Equiv.swap 0 1) 1 (fun x => by fin_cases x <;> simp),
      hsw (Equiv.swap 0 1 * Equiv.swap 1 3) (Equiv.swap 0 3 * Equiv.swap 0 1) (fun x => by fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]),
      hsw (Equiv.swap 1 2 * Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 0 2) (fun x => by fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]),
      hsw (Equiv.swap 1 2 * Equiv.swap 0 3) (Equiv.swap 0 3 * Equiv.swap 1 2) (fun x => by fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]),
      hsw (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 2 * Equiv.swap 0 1) (fun x => by fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]),
      hsw (Equiv.swap 1 3 * Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 0 3) (fun x => by fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]),
      hsw (Equiv.swap 1 3 * Equiv.swap 0 2) (Equiv.swap 0 2 * Equiv.swap 1 3) (fun x => by fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def])]
  -- Match directly against `3 * gV4 - gA4` via `perms4` (`decide +kernel` on 24 Fin 4 tuples)!
  have hok : perms4.all (fun t =>
      let p := app4 t
      let eq4 (q : Fin 4 → Fin 4) : ℤ :=
        if p 0 == q 0 && p 1 == q 1 && p 2 == q 2 && p 3 == q 3 then 1 else 0
      let swp (a b c d : Fin 4) : Fin 4 → Fin 4 := fun x => sw4 a b (sw4 c d x)
      (2 * eq4 id + 2 * eq4 (swp 0 1 2 3) + 2 * eq4 (swp 0 2 1 3) + 2 * eq4 (swp 0 3 1 2) -
       eq4 (swp 0 1 0 2) - eq4 (swp 0 2 0 1) - eq4 (swp 0 1 0 3) - eq4 (swp 0 3 0 1) -
       eq4 (swp 0 2 0 3) - eq4 (swp 0 3 0 2) - eq4 (swp 1 2 1 3) - eq4 (swp 1 3 1 2)) ==
      (3 * (if isV4b p then 1 else 0) - if isA4b p then 1 else 0)) = true := by decide +kernel
  have hm := eq_of_beq (List.all_eq_true.mp hok _ (mem_perms4 r))
  rw [app4_eq] at hm
  have hpk : ∀ q : Equiv.Perm (Fin 4),
      (if r 0 == q 0 && r 1 == q 1 && r 2 == q 2 && r 3 == q 3 then (1 : ℤ) else 0) = gPk q r := fun q => by
    unfold gPk
    have h : (r 0 == q 0 && r 1 == q 1 && r 2 == q 2 && r 3 == q 3) = decide (r = q) :=
      Bool.eq_iff_iff.mpr <| by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => Equiv.ext fun x => by fin_cases x <;> simp [*],
          fun h => ⟨⟨⟨congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h,
                      congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h⟩,
                      congrArg (fun p : Equiv.Perm (Fin 4) => p 2) h⟩,
                      congrArg (fun p : Equiv.Perm (Fin 4) => p 3) h⟩⟩
    rw [h]; simp
  have hswp : ∀ a b c d x : Fin 4, sw4 a b (sw4 c d x) = (Equiv.swap a b * Equiv.swap c d) x :=
    fun _ _ _ _ x => by simp [sw4_eq]
  have hid : (id : Fin 4 → Fin 4) = ⇑(1 : Equiv.Perm (Fin 4)) := rfl
  simp only [hid, hswp, hpk, ← gV4_eq_b, ← gA4_eq_b] at hm
  unfold gP22; linarith

private lemma gM3_sym (g : Equiv.Perm (Fin 4)) : gM3 g⁻¹ = gM3 g := by
  rw [gM3_eq_gP22, gM3_eq_gP22, gP22_sym]

private lemma gM3_sq (r : Equiv.Perm (Fin 4)) : gMul gM3 gM3 r = 12 * gM3 r := by
  rw [show gM3 = gP22 from funext gM3_eq_gP22, gP22_sq]


private lemma swap_anti_cesiA {n : ℕ} {v i j : Fin n}
    (hvi : v ≠ i) (hvj : v ≠ j) (hij : i ≠ j) :
    (pLinAct (Equiv.swap v i)).comp (cesiA v i j) +
    (cesiA v i j).comp (pLinAct (Equiv.swap v i)) = (2 : ℝ) • LinearMap.id := by
  let f : Fin 3 ↪ Fin n :=
    ⟨![v, i, j], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]⟩
  change (pLinAct (Equiv.swap (f 0) (f 1))).comp (cesiA (f 0) (f 1) (f 2)) +
    (cesiA (f 0) (f 1) (f 2)).comp (pLinAct (Equiv.swap (f 0) (f 1))) = (2 : ℝ) • LinearMap.id
  rw [← liftOp_int_sw f 0 1, ← liftOp_int_cesiA f 0 1 2, ← liftOp_int_one f,
      liftOp_int_anti, liftOp_smul]
  congr 1; funext r; simpa using congrArg (fun z : ℤ => (z : ℝ)) (g2_id_01 r)

private lemma cesiA_sq_add_swaps {n : ℕ} {v i j : Fin n}
    (hvi : v ≠ i) (hvj : v ≠ j) (hij : i ≠ j) :
    (pLinAct (Equiv.swap v i)).comp (pLinAct (Equiv.swap v j)) +
    (pLinAct (Equiv.swap v j)).comp (pLinAct (Equiv.swap v i)) +
    (cesiA v i j).comp (cesiA v i j) = (3 : ℝ) • LinearMap.id := by
  let f : Fin 3 ↪ Fin n :=
    ⟨![v, i, j], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]⟩
  change (pLinAct (Equiv.swap (f 0) (f 1))).comp (pLinAct (Equiv.swap (f 0) (f 2))) +
    (pLinAct (Equiv.swap (f 0) (f 2))).comp (pLinAct (Equiv.swap (f 0) (f 1))) +
    (cesiA (f 0) (f 1) (f 2)).comp (cesiA (f 0) (f 1) (f 2)) = (3 : ℝ) • LinearMap.id
  rw [← liftOp_int_sw f 0 1, ← liftOp_int_sw f 0 2, ← liftOp_int_cesiA f 0 1 2,
      ← liftOp_int_one f, liftOp_int_anti, liftOp_int_mul, liftOp_add, liftOp_smul]
  congr 1; funext r; simpa using congrArg (fun z : ℤ => (z : ℝ)) (g2_id_sq r)

private lemma cesi_M3_nonneg {n : ℕ} {v i j k : Fin n}
    (hvi : v ≠ i) (hvj : v ≠ j) (hvk : v ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PVec n) :
    0 ≤ pIP F ((((4 : ℝ) • LinearMap.id -
      ((pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
       (cesiA v j k).comp (pLinAct (Equiv.swap v i)) +
       (cesiA v i j).comp (cesiA v i k) +
       (cesiA v i k).comp (cesiA v i j))) : PVec n →ₗ[ℝ] PVec n) F) := by
  let f : Fin 4 ↪ Fin n :=
    ⟨![v, i, j, k], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]⟩
  have heq : (4 : ℝ) • LinearMap.id -
      ((pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
       (cesiA v j k).comp (pLinAct (Equiv.swap v i)) +
       (cesiA v i j).comp (cesiA v i k) +
       (cesiA v i k).comp (cesiA v i j)) =
      liftOp f (fun g => (gM3 g : ℝ)) := by
    change (4 : ℝ) • LinearMap.id -
      ((pLinAct (Equiv.swap (f 0) (f 1))).comp (cesiA (f 0) (f 2) (f 3)) +
       (cesiA (f 0) (f 2) (f 3)).comp (pLinAct (Equiv.swap (f 0) (f 1))) +
       (cesiA (f 0) (f 1) (f 2)).comp (cesiA (f 0) (f 1) (f 3)) +
       (cesiA (f 0) (f 1) (f 3)).comp (cesiA (f 0) (f 1) (f 2))) = _
    rw [← liftOp_int_one f, ← liftOp_int_sw f 0 1,
        ← liftOp_int_cesiA f 0 2 3, ← liftOp_int_cesiA f 0 1 2, ← liftOp_int_cesiA f 0 1 3,
        add_assoc ((liftOp f _).comp _ + _), liftOp_int_anti, liftOp_int_anti,
        liftOp_smul, liftOp_add, liftOp_sub]
    congr 1; funext g; simp [gM3]; ring
  rw [heq]
  exact liftOp_nonneg_of_int_sq f gM3 (by norm_num) gM3_sym gM3_sq F

private lemma cesi_M4_nonneg {n : ℕ} {v i j k l : Fin n}
    (hvi : v ≠ i) (hvj : v ≠ j) (hvk : v ≠ k) (hvl : v ≠ l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (F : PVec n) :
    0 ≤ pIP F ((((6 : ℝ) • LinearMap.id -
      ((cesiA v i j).comp (cesiA v k l) + (cesiA v k l).comp (cesiA v i j) +
       (cesiA v i k).comp (cesiA v j l) + (cesiA v j l).comp (cesiA v i k) +
       (cesiA v i l).comp (cesiA v j k) + (cesiA v j k).comp (cesiA v i l))) : PVec n →ₗ[ℝ] PVec n) F) := by
  let f : Fin 5 ↪ Fin n :=
    ⟨![v, i, j, k, l], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]⟩
  have heq : (6 : ℝ) • LinearMap.id -
      ((cesiA v i j).comp (cesiA v k l) + (cesiA v k l).comp (cesiA v i j) +
       (cesiA v i k).comp (cesiA v j l) + (cesiA v j l).comp (cesiA v i k) +
       (cesiA v i l).comp (cesiA v j k) + (cesiA v j k).comp (cesiA v i l)) =
      liftOp f (fun g => (gM4 g : ℝ)) := by
    change (6 : ℝ) • LinearMap.id -
      ((cesiA (f 0) (f 1) (f 2)).comp (cesiA (f 0) (f 3) (f 4)) +
       (cesiA (f 0) (f 3) (f 4)).comp (cesiA (f 0) (f 1) (f 2)) +
       (cesiA (f 0) (f 1) (f 3)).comp (cesiA (f 0) (f 2) (f 4)) +
       (cesiA (f 0) (f 2) (f 4)).comp (cesiA (f 0) (f 1) (f 3)) +
       (cesiA (f 0) (f 1) (f 4)).comp (cesiA (f 0) (f 2) (f 3)) +
       (cesiA (f 0) (f 2) (f 3)).comp (cesiA (f 0) (f 1) (f 4))) = _
    rw [← liftOp_int_one f,
        ← liftOp_int_cesiA f 0 1 2, ← liftOp_int_cesiA f 0 3 4,
        ← liftOp_int_cesiA f 0 1 3, ← liftOp_int_cesiA f 0 2 4,
        ← liftOp_int_cesiA f 0 1 4, ← liftOp_int_cesiA f 0 2 3,
        add_assoc ((liftOp f _).comp _ + _ + _ + _),
        add_assoc ((liftOp f _).comp _ + _),
        liftOp_int_anti, liftOp_int_anti, liftOp_int_anti,
        liftOp_smul, liftOp_add, liftOp_add, liftOp_sub]
    congr 1; funext g
    simp [gM4]; ring
  rw [heq]
  exact liftOp_nonneg_of_int_sq f gM4 (by norm_num) gM4_sym gM4_sq F

private def pSwapEnergy {n : ℕ} (i j : Fin n) (F : PVec n) : ℝ :=
  ∑ π : Equiv.Perm (Fin n), F π * (F π - F (Equiv.swap i j * π))

private lemma pSwapEnergy_eq_ip {n : ℕ} (i j : Fin n) (F : PVec n) :
    pSwapEnergy i j F = pIP F F - pIP F (pLinAct (Equiv.swap i j) F) := by
  unfold pSwapEnergy pIP pLinAct
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun π _ => by simp; ring

private lemma pSwapEnergy_nonneg {n : ℕ} (i j : Fin n) (F : PVec n) :
    0 ≤ pSwapEnergy i j F := by
  have hswap : (∑ π : Equiv.Perm (Fin n),
      F (Equiv.swap i j * π) * (F (Equiv.swap i j * π) - F π)) = pSwapEnergy i j F := by
    unfold pSwapEnergy
    refine (sum_congr rfl fun π _ => ?_).trans
      (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
        (fun π => F π * (F π - F (Equiv.swap i j * π))))
    simp [← mul_assoc]
  have hsum : (∑ π : Equiv.Perm (Fin n), (F π - F (Equiv.swap i j * π)) ^ 2) =
      2 * pSwapEnergy i j F := by
    have hsplit : (∑ π : Equiv.Perm (Fin n), (F π - F (Equiv.swap i j * π)) ^ 2) =
        pSwapEnergy i j F +
        ∑ π, F (Equiv.swap i j * π) * (F (Equiv.swap i j * π) - F π) := by
      unfold pSwapEnergy; rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    linarith
  nlinarith [sum_nonneg fun π (_ : π ∈ univ) => sq_nonneg (F π - F (Equiv.swap i j * π))]

private lemma pSwapEnergy_symm {n : ℕ} (i j : Fin n) (F : PVec n) :
    pSwapEnergy i j F = pSwapEnergy j i F := by
  unfold pSwapEnergy; simp [Equiv.swap_comm]

private lemma pSwapEnergy_self {n : ℕ} (i : Fin n) (F : PVec n) : pSwapEnergy i i F = 0 := by
  unfold pSwapEnergy
  exact sum_eq_zero fun π _ => by
    rw [show Equiv.swap i i * π = π from Equiv.ext fun x => by simp]; ring

/-- Cesi's general weighted octopus inequality (Caputo-Liggett-Richthammer 2010),
proved via `‖w_hat F‖^2 ≤ Iw^2 ‖F‖^2` and Cauchy-Schwarz. -/
private lemma octopus_hpart4 {n : ℕ} (U : Finset (Fin n)) (g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U, ∑ l ∈ U.erase k, g i j k l) =
    (∑ i ∈ U, ∑ j ∈ U.erase i, g i j i j) +
    (∑ i ∈ U, ∑ j ∈ U.erase i, g i j j i) +
    (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ l ∈ (U.erase i).erase j, g i j i l) +
    (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ l ∈ (U.erase i).erase j, g i j j l) +
    (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k i) +
    (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k j) +
    (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k, g i j k l) := by
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hstep : ∀ j ∈ U.erase i,
      (∑ k ∈ U, ∑ l ∈ U.erase k, g i j k l) =
      g i j i j + g i j j i +
      (∑ l ∈ (U.erase i).erase j, g i j i l) +
      (∑ l ∈ (U.erase i).erase j, g i j j l) +
      (∑ k ∈ (U.erase i).erase j, g i j k i) +
      (∑ k ∈ (U.erase i).erase j, g i j k j) +
      (∑ k ∈ (U.erase i).erase j, ∑ l ∈ ((U.erase i).erase j).erase k, g i j k l) := by
    intro j hj
    have hjU : j ∈ U := mem_of_mem_erase hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hi_ej : i ∈ U.erase j := mem_erase.mpr ⟨hji.symm, hi⟩
    have hj_ei : j ∈ U.erase i := hj
    have hk_split : (∑ k ∈ U, ∑ l ∈ U.erase k, g i j k l) =
        (∑ l ∈ U.erase i, g i j i l) + (∑ l ∈ U.erase j, g i j j l) +
        ∑ k ∈ (U.erase i).erase j, ∑ l ∈ U.erase k, g i j k l := by
      rw [← add_sum_erase U (fun k => ∑ l ∈ U.erase k, g i j k l) hi,
          ← add_sum_erase (U.erase i) (fun k => ∑ l ∈ U.erase k, g i j k l) hj_ei]; ring
    have hl1 : (∑ l ∈ U.erase i, g i j i l) =
        g i j i j + ∑ l ∈ (U.erase i).erase j, g i j i l :=
      (add_sum_erase (U.erase i) _ hj_ei).symm
    have hl2 : (∑ l ∈ U.erase j, g i j j l) =
        g i j j i + ∑ l ∈ (U.erase i).erase j, g i j j l := by
      rw [← add_sum_erase (U.erase j) _ hi_ej, erase_right_comm]
    have hl3 : ∀ k ∈ (U.erase i).erase j, (∑ l ∈ U.erase k, g i j k l) =
        g i j k i + g i j k j + ∑ l ∈ ((U.erase i).erase j).erase k, g i j k l := by
      intro k hk
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      have hi_ek : i ∈ U.erase k := mem_erase.mpr ⟨hki.symm, hi⟩
      have hj_eki : j ∈ (U.erase k).erase i := mem_erase.mpr ⟨hji, mem_erase.mpr ⟨hkj.symm, hjU⟩⟩
      rw [← add_sum_erase (U.erase k) _ hi_ek, ← add_sum_erase ((U.erase k).erase i) _ hj_eki,
        show ((U.erase k).erase i).erase j = ((U.erase i).erase j).erase k by
          ext x; simp [mem_erase]; tauto]
      ring
    rw [hk_split, hl1, hl2, sum_congr rfl hl3, sum_add_distrib, sum_add_distrib]
    ring
  rw [sum_congr rfl hstep]

private lemma octopus_hS2S2 {n : ℕ} (v : Fin n) (x : Fin n → ℝ) (F : PVec n) :
    let U : Finset (Fin n) := univ.erase v
    let S₂ : PVec n →ₗ[ℝ] PVec n := ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j
    pIP F ((S₂.comp S₂) F) =
    (2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
      pIP F ((cesiA v i j).comp (cesiA v i j) F) +
    (2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      (x i ^ 2 * x j * x k) *
        pIP F (((cesiA v i j).comp (cesiA v i k) +
                (cesiA v i k).comp (cesiA v i j)) F) +
    (1 / 6 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k,
        (x i * x j * x k * x l) *
          pIP F (((cesiA v i j).comp (cesiA v k l) + (cesiA v k l).comp (cesiA v i j) +
                  (cesiA v i k).comp (cesiA v j l) + (cesiA v j l).comp (cesiA v i k) +
                  (cesiA v i l).comp (cesiA v j k) + (cesiA v j k).comp (cesiA v i l)) F) := by
  intro U S₂
  have hpart4 := octopus_hpart4 U
  have hraw : pIP F ((S₂.comp S₂) F) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U, ∑ l ∈ U.erase k,
        (x i * x j * x k * x l) * pIP F ((cesiA v i j).comp (cesiA v k l) F) := by
    simp only [S₂, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, pIP_sum_right, pIP_smul_right, mul_sum]
    trans ∑ i ∈ U, ∑ k ∈ U, ∑ j ∈ U.erase i, ∑ l ∈ U.erase k,
        (x i * x j) * ((x k * x l) * pIP F ((cesiA v k l) ((cesiA v i j) F)))
    · exact sum_congr rfl fun _ _ => sum_comm
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    trans ∑ i ∈ U, ∑ l ∈ U.erase k, ∑ j ∈ U.erase i,
        (x i * x j) * ((x k * x l) * pIP F ((cesiA v k l) ((cesiA v i j) F)))
    · exact sum_congr rfl fun _ _ => sum_comm
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hraw, hpart4]
  -- Helper for relabeling triples `(i, j, k)` of distinct elements in `U`
  have hsym3 : ∀ (g : Fin n → Fin n → Fin n → ℝ),
      (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g j i k := fun g => by
    have hw : ∀ (f : Fin n → Fin n → Fin n → ℝ),
        (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f i j k) =
        ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0 := fun f => by
      refine sum_congr rfl fun i _ => ?_
      have hf1 : ∀ j ∈ U, (∑ k ∈ U, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0) =
          if i ≠ j then ∑ k ∈ (U.erase i).erase j, f i j k else 0 := fun j _ => by
        by_cases hij : i ≠ j
        · simp only [if_pos hij]
          rw [← sum_filter]; congr 1; ext k; simp [mem_erase]; tauto
        · simp [hij]
      symm
      rw [sum_congr rfl hf1, ← sum_filter]
      congr 1; ext j; simp [mem_erase, ne_comm]; tauto
    rw [hw, hw, sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    by_cases h : j ≠ i ∧ j ≠ k ∧ i ≠ k
    · simp [h, show i ≠ j ∧ i ≠ k ∧ j ≠ k from ⟨h.1.symm, h.2.2, h.2.1⟩]
    · simp [h, show ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k) by tauto]
  have hsym3_23 : ∀ (g : Fin n → Fin n → Fin n → ℝ),
      (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i k j := fun g => by
    refine sum_congr rfl fun i _ => ?_
    have hw : ∀ (f : Fin n → Fin n → ℝ),
        (∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f j k) =
        ∑ j ∈ U.erase i, ∑ k ∈ U.erase i, if j ≠ k then f j k else 0 := fun f =>
      sum_congr rfl fun j _ => by rw [← sum_filter]; congr 1; ext k; simp [mem_erase, ne_comm]; tauto
    rw [hw, hw, sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
      by_cases h : k ≠ j <;> simp [h, show j ≠ k ↔ k ≠ j from ne_comm]
  have hsym2 : (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j * x j * x i) *
        pIP F ((cesiA v i j).comp (cesiA v j i) F)) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
        pIP F ((cesiA v i j).comp (cesiA v i j) F) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [cesiA_symm v j i]; ring
  have h2a : (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j * x i * x j) *
        pIP F ((cesiA v i j).comp (cesiA v i j) F)) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
        pIP F ((cesiA v i j).comp (cesiA v i j) F) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  -- Combine the four 3-distinct terms into `2 * sum_{i,j,k} x_i^2 x_j x_k {A_ij, A_ik}`
  have h3_il : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ l ∈ (U.erase i).erase j,
        (x i * x j * x i * x l) * pIP F ((cesiA v i j).comp (cesiA v i l) F)) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) * pIP F ((cesiA v i j).comp (cesiA v i k) F) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h3_jl : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ l ∈ (U.erase i).erase j,
        (x i * x j * x j * x l) * pIP F ((cesiA v i j).comp (cesiA v j l) F)) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) * pIP F ((cesiA v i j).comp (cesiA v i k) F) := by
    rw [hsym3]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
      rw [cesiA_symm v j i]; ring
  have h3_ki : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i * x j * x k * x i) * pIP F ((cesiA v i j).comp (cesiA v k i) F)) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) * pIP F ((cesiA v i k).comp (cesiA v i j) F) := by
    rw [hsym3_23]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
      rw [cesiA_symm v j i]; ring
  have h3_kj : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i * x j * x k * x j) * pIP F ((cesiA v i j).comp (cesiA v k j) F)) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) * pIP F ((cesiA v i k).comp (cesiA v i j) F) := by
    rw [hsym3, hsym3_23]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [cesiA_symm v j i, cesiA_symm v k i]; ring
  -- Symmetrize the 4-distinct term over the 6 pairings of `(i, j, k, l)`
  have hsym4 : ∀ (g : Fin n → Fin n → Fin n → Fin n → ℝ)
      (π : Fin 4 ≃ Fin 4),
      let Q := fun (i j k l : Fin n) =>
        g (![i, j, k, l] (π 0)) (![i, j, k, l] (π 1))
          (![i, j, k, l] (π 2)) (![i, j, k, l] (π 3))
      (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k, g i j k l) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k, Q i j k l := by
    intro g π
    have hflat : ∀ (h : Fin n → Fin n → Fin n → Fin n → ℝ),
        (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k, h i j k l) =
        ∑ t ∈ (univ : Finset (Fin 4 → Fin n)).filter
          (fun t => (∀ a, t a ∈ U) ∧ Function.Injective t),
          h (t 0) (t 1) (t 2) (t 3) := by
      intro h
      have hbi : ∑ t ∈ (univ : Finset (Fin 4 → Fin n)).filter
            (fun t => (∀ a, t a ∈ U) ∧ Function.Injective t),
            h (t 0) (t 1) (t 2) (t 3) =
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k, h i j k l := by
        rw [show (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k, h i j k l) =
            ∑ p ∈ (U.sigma fun i => (U.erase i).sigma fun j =>
              ((U.erase i).erase j).sigma fun k => ((U.erase i).erase j).erase k),
              h p.1 p.2.1 p.2.2.1 p.2.2.2 by
          simp only [sum_sigma]]
        refine sum_bij (fun t _ => ⟨t 0, ⟨t 1, ⟨t 2, t 3⟩⟩⟩) ?_ ?_ ?_ ?_
        · intro t ht
          obtain ⟨_, hU, hinj⟩ := mem_filter.mp ht
          refine mem_sigma.mpr ⟨hU 0, mem_sigma.mpr ⟨mem_erase.mpr ⟨fun h => absurd (hinj h) (by decide), hU 1⟩,
            mem_sigma.mpr ⟨mem_erase.mpr ⟨fun h => absurd (hinj h) (by decide),
              mem_erase.mpr ⟨fun h => absurd (hinj h) (by decide), hU 2⟩⟩,
            mem_erase.mpr ⟨fun h => absurd (hinj h) (by decide),
              mem_erase.mpr ⟨fun h => absurd (hinj h) (by decide),
                mem_erase.mpr ⟨fun h => absurd (hinj h) (by decide), hU 3⟩⟩⟩⟩⟩⟩
        · intro t₁ _ t₂ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨h0, h1, h2, h3⟩ := heq
          funext a; fin_cases a
          · exact h0
          · exact h1
          · exact h2
          · exact h3
        · intro ⟨i, ⟨j, ⟨k, l⟩⟩⟩ hp
          simp only [mem_sigma, mem_erase] at hp
          have hne : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l :=
            ⟨fun h => hp.2.1.1 h.symm, fun h => hp.2.2.1.2.1 h.symm,
             fun h => hp.2.2.2.2.2.1 h.symm, fun h => hp.2.2.1.1 h.symm,
             fun h => hp.2.2.2.2.1 h.symm, fun h => hp.2.2.2.1 h.symm⟩
          refine ⟨![i, j, k, l], mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
          · intro a; fin_cases a
            · exact hp.1
            · exact hp.2.1.2
            · exact hp.2.2.1.2.2
            · exact hp.2.2.2.2.2.2
          · intro a b hab
            fin_cases a <;> fin_cases b <;>
              first | rfl | exact absurd (by simpa using hab) hne.1
                    | exact absurd (by simpa using hab) hne.1.symm
                    | exact absurd (by simpa using hab) hne.2.1
                    | exact absurd (by simpa using hab) hne.2.1.symm
                    | exact absurd (by simpa using hab) hne.2.2.1
                    | exact absurd (by simpa using hab) hne.2.2.1.symm
                    | exact absurd (by simpa using hab) hne.2.2.2.1
                    | exact absurd (by simpa using hab) hne.2.2.2.1.symm
                    | exact absurd (by simpa using hab) hne.2.2.2.2.1
                    | exact absurd (by simpa using hab) hne.2.2.2.2.1.symm
                    | exact absurd (by simpa using hab) hne.2.2.2.2.2
                    | exact absurd (by simpa using hab) hne.2.2.2.2.2.symm
        · intro _ _; rfl
      exact hbi.symm
    dsimp only; rw [hflat g, hflat]
    refine sum_bij (fun t _ => t ∘ π.symm) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, hU, hinj⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_univ _, fun a => hU (π.symm a), hinj.comp π.symm.injective⟩
    · intro t₁ _ t₂ _ heq
      funext a
      have := congrFun heq (π a)
      simpa using this
    · intro t ht
      obtain ⟨_, hU, hinj⟩ := mem_filter.mp ht
      exact ⟨t ∘ π, mem_filter.mpr ⟨mem_univ _, fun a => hU _, hinj.comp π.injective⟩,
        by funext a; simp⟩
    · intro t _
      have h4 : ∀ a : Fin 4, ![t (π.symm 0), t (π.symm 1), t (π.symm 2), t (π.symm 3)] a = t (π.symm a) :=
        fun a => by fin_cases a <;> rfl
      simp only [Function.comp_apply, h4, Equiv.symm_apply_apply]
  let g4 (i j k l : Fin n) : ℝ :=
    (x i * x j * x k * x l) * pIP F ((cesiA v i j).comp (cesiA v k l) F)
  let S4 := ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
    ∑ l ∈ ((U.erase i).erase j).erase k, g4 i j k l
  have h4_eq : ∀ (a b c d : Fin 4) (h : Function.Injective ![a, b, c, d]),
      (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k,
          (x i * x j * x k * x l) *
            pIP F ((cesiA v (![i, j, k, l] a) (![i, j, k, l] b)).comp
                   (cesiA v (![i, j, k, l] c) (![i, j, k, l] d)) F)) = S4 := by
    intro a b c d hinj
    let π : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![a, b, c, d]
      (Finite.injective_iff_bijective.mp hinj)
    have := hsym4 g4 π
    dsimp only [S4]
    rw [this]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    dsimp only [g4, π]
    simp only [Equiv.ofBijective_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hprod : x i * x j * x k * x l =
        x (![i, j, k, l] a) * x (![i, j, k, l] b) *
        x (![i, j, k, l] c) * x (![i, j, k, l] d) := by
      have heq := Equiv.prod_comp π (fun t : Fin 4 => x (![i, j, k, l] t))
      simp only [Fin.prod_univ_four, π, Equiv.ofBijective_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at heq
      exact heq.symm
    rw [hprod]
  have h4_sum : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
      ∑ l ∈ ((U.erase i).erase j).erase k,
        (x i * x j * x k * x l) *
          pIP F (((cesiA v i j).comp (cesiA v k l) + (cesiA v k l).comp (cesiA v i j) +
                  (cesiA v i k).comp (cesiA v j l) + (cesiA v j l).comp (cesiA v i k) +
                  (cesiA v i l).comp (cesiA v j k) + (cesiA v j k).comp (cesiA v i l)) F)) =
      6 * S4 := by
    simp_rw [LinearMap.add_apply, pIP_add_right, mul_add, sum_add_distrib]
    have p1 := h4_eq 0 1 2 3 (by decide)
    have p2 := h4_eq 2 3 0 1 (by decide)
    have p3 := h4_eq 0 2 1 3 (by decide)
    have p4 := h4_eq 1 3 0 2 (by decide)
    have p5 := h4_eq 0 3 1 2 (by decide)
    have p6 := h4_eq 1 2 0 3 (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p1 p2 p3 p4 p5 p6
    linarith
  rw [h2a, hsym2, h3_il, h3_jl, h3_ki, h3_kj, h4_sum]
  have h3_comb : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) *
          pIP F (((cesiA v i j).comp (cesiA v i k) +
                  (cesiA v i k).comp (cesiA v i j)) F)) =
      (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) * pIP F ((cesiA v i j).comp (cesiA v i k) F)) +
      (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        (x i ^ 2 * x j * x k) * pIP F ((cesiA v i k).comp (cesiA v i j) F)) := by
    simp_rw [LinearMap.add_apply, pIP_add_right, mul_add, sum_add_distrib]
  linarith

private lemma weighted_octopus {n : ℕ} (v : Fin n) (x : Fin n → ℝ)
    (hxv : x v = 0) (hx : ∀ u, 0 ≤ x u) (F : PVec n) :
    (1 / 2 : ℝ) * ∑ u₁ : Fin n, ∑ u₂ : Fin n, (x u₁ * x u₂) * pSwapEnergy u₁ u₂ F ≤
      (∑ u : Fin n, x u) * ∑ u : Fin n, x u * pSwapEnergy v u F := by
  let U : Finset (Fin n) := univ.erase v
  let Iw : ℝ := (∑ i ∈ U, x i ^ 2) + (1 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j
  let S₁ : PVec n →ₗ[ℝ] PVec n := ∑ i ∈ U, x i ^ 2 • pLinAct (Equiv.swap v i)
  let S₂ : PVec n →ₗ[ℝ] PVec n := ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) • cesiA v i j
  let wHat : PVec n →ₗ[ℝ] PVec n := S₁ + (1 / 2 : ℝ) • S₂
  have hIw_nn : 0 ≤ Iw :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (hx i) (hx j)))
  have hwHat_adj : pAdj wHat :=
    pAdj_add
      (pAdj_sum U _ fun i _ => pAdj_smul _ (pAdj_swap v i))
      (pAdj_smul _ (pAdj_sum U _ fun i _ => pAdj_sum _ _ fun j _ => pAdj_smul _ (cesiA_adj v i j)))
  have hdiff_eq : (∑ u : Fin n, x u) * (∑ u : Fin n, x u * pSwapEnergy v u F) -
      (1 / 2 : ℝ) * (∑ u₁ : Fin n, ∑ u₂ : Fin n, (x u₁ * x u₂) * pSwapEnergy u₁ u₂ F) =
      Iw * pIP F F - pIP F (wHat F) := by
    have hsumU : ∀ f : Fin n → ℝ, f v = 0 → ∑ u : Fin n, f u = ∑ u ∈ U, f u := fun f hf => by
      rw [← add_sum_erase univ f (mem_univ v), hf, zero_add]
    rw [hsumU x hxv, hsumU (fun u => x u * pSwapEnergy v u F) (by simp [hxv])]
    rw [hsumU (fun u₁ => ∑ u₂ : Fin n, (x u₁ * x u₂) * pSwapEnergy u₁ u₂ F) (by simp [hxv])]
    have hinner : ∀ i ∈ U, (∑ u₂ : Fin n, (x i * x u₂) * pSwapEnergy i u₂ F) =
        ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy i j F := by
      intro i hi
      rw [hsumU (fun u₂ => (x i * x u₂) * pSwapEnergy i u₂ F) (by simp [hxv])]
      rw [← add_sum_erase U _ hi, pSwapEnergy_self, mul_zero, zero_add]
    have hsq_sum : (∑ i ∈ U, x i) * (∑ j ∈ U, x j * pSwapEnergy v j F) =
        (∑ i ∈ U, x i ^ 2 * pSwapEnergy v i F) +
        (1 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i,
          (x i * x j) * (pSwapEnergy v i F + pSwapEnergy v j F) := by
      have h1 : (∑ i ∈ U, x i) * (∑ j ∈ U, x j * pSwapEnergy v j F) =
          ∑ i ∈ U, ∑ j ∈ U, (x i * x j) * pSwapEnergy v j F := by
        rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      have h2 : (∑ i ∈ U, ∑ j ∈ U, (x i * x j) * pSwapEnergy v j F) =
          (∑ i ∈ U, x i ^ 2 * pSwapEnergy v i F) +
          ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v j F := by
        have : ∀ i ∈ U, (∑ j ∈ U, (x i * x j) * pSwapEnergy v j F) =
            x i ^ 2 * pSwapEnergy v i F + ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v j F := by
          intro i hi; rw [← add_sum_erase U _ hi]; ring
        rw [← sum_add_distrib]; exact sum_congr rfl this
      have hswap : (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v i F) =
          ∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v j F := by
        rw [show (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v i F) =
            ∑ i ∈ U, ∑ j ∈ U, if i ≠ j then (x i * x j) * pSwapEnergy v i F else 0 by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter]; congr 1; ext j; simp [mem_erase, ne_comm]; tauto]
        rw [show (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v j F) =
            ∑ i ∈ U, ∑ j ∈ U, if i ≠ j then (x i * x j) * pSwapEnergy v j F else 0 by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter]; congr 1; ext j; simp [mem_erase, ne_comm]; tauto]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          by_cases h : j ≠ i
          · simp [h, h.symm, mul_comm]
          · simp [h, show ¬ i ≠ j by tauto]
      rw [h1, h2]
      have h3 : (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * (pSwapEnergy v i F + pSwapEnergy v j F)) =
          (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v i F) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, (x i * x j) * pSwapEnergy v j F) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      linarith
    rw [sum_congr rfl hinner, hsq_sum]
    simp only [pSwapEnergy_eq_ip, wHat, S₁, S₂, cesiA, Iw, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      pIP_add_right, pIP_smul_right, pIP_sum_right, pIP_sub_right]
    simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
      show ∀ a b c : ℝ, a * b * c = a * (b * c) from fun _ _ _ => mul_assoc _ _ _, ← mul_sum]
    have ht1 : (∑ i ∈ U, (x i * ∑ j ∈ U.erase i, x j) * (pIP F F - pIP F ((pLinAct (Equiv.swap v i)) F))) =
        (∑ i ∈ U, x i * ∑ j ∈ U.erase i, x j) * pIP F F -
        ∑ i ∈ U, (x i * ∑ j ∈ U.erase i, x j) * pIP F ((pLinAct (Equiv.swap v i)) F) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    have ht2 : (∑ i ∈ U, x i * ∑ j ∈ U.erase i, x j * (pIP F F - pIP F ((pLinAct (Equiv.swap v j)) F))) =
        (∑ i ∈ U, x i * ∑ j ∈ U.erase i, x j) * pIP F F -
        ∑ i ∈ U, x i * ∑ j ∈ U.erase i, x j * pIP F ((pLinAct (Equiv.swap v j)) F) := by
      calc (∑ i ∈ U, x i * ∑ j ∈ U.erase i, x j * (pIP F F - pIP F ((pLinAct (Equiv.swap v j)) F)))
          = ∑ i ∈ U, ((x i * ∑ j ∈ U.erase i, x j) * pIP F F -
              x i * ∑ j ∈ U.erase i, x j * pIP F ((pLinAct (Equiv.swap v j)) F)) :=
            sum_congr rfl fun i _ => by
              rw [show (∑ j ∈ U.erase i, x j * (pIP F F - pIP F ((pLinAct (Equiv.swap v j)) F))) =
                (∑ j ∈ U.erase i, x j) * pIP F F -
                ∑ j ∈ U.erase i, x j * pIP F ((pLinAct (Equiv.swap v j)) F) by
                simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]]; ring
        _ = _ := by rw [sum_sub_distrib, ← sum_mul]
    rw [ht1, ht2]
    ring
  -- Prove `Iw^2 ‖F‖^2 - ‖wHat F‖^2 ≥ 0` using `swap_anti_cesiA`, `cesiA_sq_add_swaps`, `M3`, `M4`
  have hsq_nn : 0 ≤ Iw ^ 2 * pIP F F - pIP (wHat F) (wHat F) := by
    have hw_sq : pIP (wHat F) (wHat F) = pIP F ((wHat.comp wHat) F) :=
      hwHat_adj F (wHat F)
    rw [hw_sq]
    have hexp : Iw ^ 2 * pIP F F - pIP F ((wHat.comp wHat) F) =
        (1 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          (x i ^ 2 * x j * x k) *
            pIP F ((((4 : ℝ) • LinearMap.id -
              ((pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
               (cesiA v j k).comp (pLinAct (Equiv.swap v i)) +
               (cesiA v i j).comp (cesiA v i k) +
               (cesiA v i k).comp (cesiA v i j))) : PVec n →ₗ[ℝ] PVec n) F) +
        (1 / 24 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
          ∑ l ∈ ((U.erase i).erase j).erase k,
            (x i * x j * x k * x l) *
              pIP F ((((6 : ℝ) • LinearMap.id -
                ((cesiA v i j).comp (cesiA v k l) + (cesiA v k l).comp (cesiA v i j) +
                 (cesiA v i k).comp (cesiA v j l) + (cesiA v j l).comp (cesiA v i k) +
                 (cesiA v i l).comp (cesiA v j k) + (cesiA v j k).comp (cesiA v i l))) : PVec n →ₗ[ℝ] PVec n) F) := by
      -- Expand `wHat.comp wHat = S₁² + (1/2)(S₁S₂ + S₂S₁) + (1/4) S₂²` by index-set partitions
      have hne_v : ∀ a ∈ U, v ≠ a := fun a ha => (mem_erase.mp ha).1.symm
      have hpart2 : ∀ (g : Fin n → Fin n → ℝ),
          (∑ i ∈ U, ∑ j ∈ U, g i j) =
          (∑ i ∈ U, g i i) + ∑ i ∈ U, ∑ j ∈ U.erase i, g i j := fun g => by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => (add_sum_erase U (g i) hi).symm
      have hpart3 : ∀ (g : Fin n → Fin n → Fin n → ℝ),
          (∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j, g i j k) =
          (∑ i ∈ U, ∑ k ∈ U.erase i, g i i k) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, g i j i) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k) := fun g => by
        rw [hpart2]
        have : ∀ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U.erase j, g i j k =
            (∑ j ∈ U.erase i, g i j i) +
            ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k := by
          intro i hi; rw [← sum_add_distrib]
          refine sum_congr rfl fun j hj => ?_
          have hij : i ∈ U.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩
          rw [← add_sum_erase (U.erase j) (g i j) hij, erase_right_comm]
        rw [sum_congr rfl this, sum_add_distrib, add_assoc]
      have hpart4 := octopus_hpart4 U
      have hS1S1 : pIP F ((S₁.comp S₁) F) =
          (∑ i ∈ U, x i ^ 4 * pIP F F) +
          (1 / 2 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
            pIP F (((pLinAct (Equiv.swap v i)).comp (pLinAct (Equiv.swap v j)) +
                    (pLinAct (Equiv.swap v j)).comp (pLinAct (Equiv.swap v i))) F) := by
        simp only [S₁, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          map_sum, map_smul, pIP_sum_right, pIP_smul_right, mul_sum]
        rw [hpart2]
        have hd : ∀ i ∈ U, x i ^ 2 * (x i ^ 2 *
            pIP F ((pLinAct (Equiv.swap v i)) ((pLinAct (Equiv.swap v i)) F))) =
            x i ^ 4 * pIP F F := by
          intro i _
          have := congrArg (fun T : PVec n →ₗ[ℝ] PVec n => T F) (pLinAct_swap_sq v i)
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
          rw [this]; ring
        have hsym : ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
              pIP F ((pLinAct (Equiv.swap v i)) ((pLinAct (Equiv.swap v j)) F)) =
            ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
              pIP F ((pLinAct (Equiv.swap v j)) ((pLinAct (Equiv.swap v i)) F)) := by
          have : ∀ (f : Fin n → Fin n → ℝ),
              (∑ i ∈ U, ∑ j ∈ U.erase i, f i j) =
              ∑ i ∈ U, ∑ j ∈ U, if i ≠ j then f i j else 0 := fun f =>
            sum_congr rfl fun i _ => by rw [← sum_filter]; congr 1; ext j; simp [mem_erase, ne_comm]; tauto
          rw [this, this, sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
            by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h, mul_comm]
        rw [sum_congr rfl hd]
        have hpull : (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * (x j ^ 2 *
            pIP F ((pLinAct (Equiv.swap v i)) ((pLinAct (Equiv.swap v j)) F)))) =
            ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
            pIP F ((pLinAct (Equiv.swap v i)) ((pLinAct (Equiv.swap v j)) F)) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        rw [show (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * (x j ^ 2 *
            pIP F ((pLinAct (Equiv.swap v j)) ((pLinAct (Equiv.swap v i)) F)))) =
            ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
            pIP F ((pLinAct (Equiv.swap v j)) ((pLinAct (Equiv.swap v i)) F)) from
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
        simp_rw [LinearMap.add_apply, LinearMap.comp_apply, pIP_add_right, mul_add,
          sum_add_distrib, ← mul_sum]
        linarith [hsym]
      have hS1S2 : pIP F ((S₁.comp S₂ + S₂.comp S₁) F) =
          (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j + x j ^ 3 * x i) * 2 * pIP F F) +
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            (x i ^ 2 * x j * x k) *
              pIP F (((pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
                      (cesiA v j k).comp (pLinAct (Equiv.swap v i))) F) := by
        have hL : pIP F ((S₁.comp S₂) F) =
            ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j,
              (x i ^ 2 * (x j * x k)) * pIP F ((pLinAct (Equiv.swap v i)) (cesiA v j k F)) := by
          simp only [S₁, S₂, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul, pIP_sum_right, pIP_smul_right, mul_sum]
          refine (sum_congr rfl fun _ _ => sum_comm).trans ?_
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        have hR : pIP F ((S₂.comp S₁) F) =
            ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j,
              (x i ^ 2 * (x j * x k)) * pIP F (cesiA v j k (pLinAct (Equiv.swap v i) F)) := by
          simp only [S₁, S₂, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul, pIP_sum_right, pIP_smul_right, mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        have hsum_anti : pIP F ((S₁.comp S₂ + S₂.comp S₁) F) =
            ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j,
              (x i ^ 2 * x j * x k) *
                pIP F (((pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
                        (cesiA v j k).comp (pLinAct (Equiv.swap v i))) F) := by
          rw [LinearMap.add_apply, pIP_add_right, hL, hR, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => by
            rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by
              rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_
              simp only [LinearMap.add_apply, LinearMap.comp_apply, pIP_add_right]; ring
        rw [hsum_anti, hpart3]
        have h1 : ∀ i ∈ U, ∀ k ∈ U.erase i,
            (x i ^ 2 * x i * x k) *
              pIP F (((pLinAct (Equiv.swap v i)).comp (cesiA v i k) +
                      (cesiA v i k).comp (pLinAct (Equiv.swap v i))) F) =
            (x i ^ 3 * x k) * 2 * pIP F F := by
          intro i hi k hk
          rw [swap_anti_cesiA (hne_v i hi) (hne_v k (mem_of_mem_erase hk)) (mem_erase.mp hk).1.symm]
          simp only [LinearMap.smul_apply, LinearMap.id_apply, pIP_smul_right]; ring
        have h2 : ∀ i ∈ U, ∀ j ∈ U.erase i,
            (x i ^ 2 * x j * x i) *
              pIP F (((pLinAct (Equiv.swap v i)).comp (cesiA v j i) +
                      (cesiA v j i).comp (pLinAct (Equiv.swap v i))) F) =
            (x i ^ 3 * x j) * 2 * pIP F F := by
          intro i hi j hj
          rw [cesiA_symm v j i,
              swap_anti_cesiA (hne_v i hi) (hne_v j (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm]
          simp only [LinearMap.smul_apply, LinearMap.id_apply, pIP_smul_right]; ring
        rw [sum_congr rfl fun i hi => sum_congr rfl fun k hk => h1 i hi k hk,
            sum_congr rfl fun i hi => sum_congr rfl fun j hj => h2 i hi j hj]
        have hswap_cube : (∑ i ∈ U, ∑ j ∈ U.erase i, (x j ^ 3 * x i) * 2 * pIP F F) =
            ∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j) * 2 * pIP F F := by
          have : ∀ (f : Fin n → Fin n → ℝ),
              (∑ i ∈ U, ∑ j ∈ U.erase i, f i j) =
              ∑ i ∈ U, ∑ j ∈ U, if i ≠ j then f i j else 0 := fun f =>
            sum_congr rfl fun i _ => by rw [← sum_filter]; congr 1; ext j; simp [mem_erase, ne_comm]; tauto
          rw [this, this, sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
            by_cases h : j ≠ i <;> simp [h, show i ≠ j ↔ j ≠ i from ne_comm]
        rw [show (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j + x j ^ 3 * x i) * 2 * pIP F F) =
            (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j) * 2 * pIP F F) +
            (∑ i ∈ U, ∑ j ∈ U.erase i, (x j ^ 3 * x i) * 2 * pIP F F) by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring]
        linarith
      have hS2S2 := octopus_hS2S2 v x F
      -- Expand `Iw^2` by the exact same `hpart2, hpart3, hpart4` partition!
      have hIw_sq : Iw ^ 2 =
          (∑ i ∈ U, x i ^ 4) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j + x j ^ 3 * x i)) +
          (3 / 2 : ℝ) * (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) +
          2 * (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k) +
          (1 / 4 : ℝ) * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l := by
        let s1 := ∑ i ∈ U, x i ^ 2
        let s2 := ∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j
        have hs1s1 : s1 * s1 = (∑ i ∈ U, x i ^ 4) +
            ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 := by
          have : s1 * s1 = ∑ i ∈ U, ∑ j ∈ U, x i ^ 2 * x j ^ 2 := by
            dsimp [s1]; rw [sum_mul]; exact sum_congr rfl fun _ _ => by rw [mul_sum]
          rw [this, hpart2]; congr 1; exact sum_congr rfl fun _ _ => by ring
        have hs1s2 : s1 * s2 =
            (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j + x j ^ 3 * x i)) +
            ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
          have : s1 * s2 = ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U.erase j, x i ^ 2 * x j * x k := by
            dsimp [s1, s2]; rw [sum_mul]
            refine sum_congr rfl fun _ _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [this, hpart3]
          have h1 : (∑ i ∈ U, ∑ k ∈ U.erase i, x i ^ 2 * x i * x k) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 3 * x j :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          have h2 : (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j * x i) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, x j ^ 3 * x i := by
            have hx3 : ∀ (f : Fin n → Fin n → ℝ),
                (∑ i ∈ U, ∑ j ∈ U.erase i, f i j) =
                ∑ i ∈ U, ∑ j ∈ U, if i ≠ j then f i j else 0 := fun f =>
              sum_congr rfl fun i _ => by rw [← sum_filter]; congr 1; ext j; simp [mem_erase, ne_comm]; tauto
            have := sum_congr rfl fun i (_ : i ∈ U) =>
              sum_congr rfl fun j (_ : j ∈ U.erase i) => (by ring : x i ^ 2 * x j * x i = x i ^ 3 * x j)
            rw [this, hx3, hx3, sum_comm]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
              by_cases h : j ≠ i <;> simp [h, show i ≠ j ↔ j ≠ i from ne_comm]
          rw [h2, h1]
          congr 1; rw [← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by rw [← sum_add_distrib]
        have hs2s2 : s2 * s2 =
            2 * (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) +
            4 * (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k) +
            ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
              ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l := by
          have : s2 * s2 = ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ U, ∑ l ∈ U.erase k,
              x i * x j * x k * x l := by
            dsimp [s2]; rw [sum_mul]; refine sum_congr rfl fun _ _ => ?_
            rw [sum_mul]; refine sum_congr rfl fun _ _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [this, hpart4]
          have hsym3 : ∀ (g : Fin n → Fin n → Fin n → ℝ),
              (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g j i k := fun g => by
            have hw : ∀ (f : Fin n → Fin n → Fin n → ℝ),
                (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f i j k) =
                ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U,
                  if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0 := fun f => by
              refine sum_congr rfl fun i _ => ?_
              have hf1 : ∀ j ∈ U, (∑ k ∈ U, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0) =
                  if i ≠ j then ∑ k ∈ (U.erase i).erase j, f i j k else 0 := fun j _ => by
                by_cases hij : i ≠ j
                · simp only [if_pos hij]
                  rw [← sum_filter]; congr 1; ext k; simp [mem_erase]; tauto
                · simp [hij]
              symm
              rw [sum_congr rfl hf1, ← sum_filter]
              congr 1; ext j; simp [mem_erase, ne_comm]; tauto
            rw [hw, hw, sum_comm]
            exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
              by_cases h : j ≠ i ∧ j ≠ k ∧ i ≠ k
              · simp [h, show i ≠ j ∧ i ≠ k ∧ j ≠ k from ⟨h.1.symm, h.2.2, h.2.1⟩]
              · simp [h, show ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k) by tauto]
          have hsym3_23 : ∀ (g : Fin n → Fin n → Fin n → ℝ),
              (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i j k) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, g i k j := fun g =>
            sum_congr rfl fun i _ => by
              have hw : ∀ (f : Fin n → Fin n → ℝ),
                  (∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, f j k) =
                  ∑ j ∈ U.erase i, ∑ k ∈ U.erase i, if j ≠ k then f j k else 0 := fun f =>
                sum_congr rfl fun j _ => by
                  rw [← sum_filter]; congr 1; ext k; simp [mem_erase, ne_comm]; tauto
              rw [hw, hw, sum_comm]
              exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
                by_cases h : k ≠ j <;> simp [h, show j ≠ k ↔ k ≠ j from ne_comm]
          have e1 : (∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j * x i * x j) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          have e2 : (∑ i ∈ U, ∑ j ∈ U.erase i, x i * x j * x j * x i) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          have f1 : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ l ∈ (U.erase i).erase j, x i * x j * x i * x l) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          have f2 : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ l ∈ (U.erase i).erase j, x i * x j * x j * x l) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
            rw [hsym3]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          have f3 : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i * x j * x k * x i) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
            rw [hsym3_23]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          have f4 : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i * x j * x k * x j) =
              ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k := by
            rw [hsym3]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          rw [e1, e2, f1, f2, f3, f4]; ring
        have hIw_eq : Iw = s1 + (1 / 2 : ℝ) * s2 := rfl
        rw [hIw_eq]
        calc (s1 + (1 / 2 : ℝ) * s2) ^ 2
            = s1 * s1 + s1 * s2 + (1 / 4 : ℝ) * (s2 * s2) := by ring
          _ = _ := by rw [hs1s1, hs1s2, hs2s2]; ring
      have h2_id : (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 2 * x j ^ 2) *
            pIP F (((pLinAct (Equiv.swap v i)).comp (pLinAct (Equiv.swap v j)) +
                    (pLinAct (Equiv.swap v j)).comp (pLinAct (Equiv.swap v i)) +
                    (cesiA v i j).comp (cesiA v i j)) F)) =
          3 * (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) * pIP F F := by
        have : ∀ i ∈ U, ∀ j ∈ U.erase i,
            pIP F (((pLinAct (Equiv.swap v i)).comp (pLinAct (Equiv.swap v j)) +
                    (pLinAct (Equiv.swap v j)).comp (pLinAct (Equiv.swap v i)) +
                    (cesiA v i j).comp (cesiA v i j)) F) = 3 * pIP F F := by
          intro i hi j hj
          rw [cesiA_sq_add_swaps (hne_v i hi) (hne_v j (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm]
          simp [pIP_smul_right]
        rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [this i hi j hj]]
        simp_rw [← mul_assoc, ← sum_mul]; ring
      have hwHat_comp : pIP F ((wHat.comp wHat) F) =
          pIP F ((S₁.comp S₁) F) + (1 / 2 : ℝ) * pIP F ((S₁.comp S₂ + S₂.comp S₁) F) +
          (1 / 4 : ℝ) * pIP F ((S₂.comp S₂) F) := by
        simp only [wHat, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
          LinearMap.smul_comp, LinearMap.add_apply, LinearMap.smul_apply,
          pIP_add_right, pIP_smul_right]
        ring
      rw [hwHat_comp, hS1S1, hS1S2, hS2S2, hIw_sq]
      have h2_split :
          (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F ((pLinAct (Equiv.swap v i)) ((pLinAct (Equiv.swap v j)) F))) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F ((pLinAct (Equiv.swap v j)) ((pLinAct (Equiv.swap v i)) F))) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F ((cesiA v i j) ((cesiA v i j) F))) =
          3 * (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) * pIP F F := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        calc _ = ∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
              pIP F (((pLinAct (Equiv.swap v i)).comp (pLinAct (Equiv.swap v j)) +
                      (pLinAct (Equiv.swap v j)).comp (pLinAct (Equiv.swap v i)) +
                      (cesiA v i j).comp (cesiA v i j)) F) := by
              refine sum_congr rfl fun i _ => ?_
              rw [← sum_add_distrib, ← sum_add_distrib]
              refine sum_congr rfl fun j _ => ?_
              simp only [LinearMap.add_apply, LinearMap.comp_apply, pIP_add_right]; ring
          _ = 3 * (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) * pIP F F := h2_id
      have h12 : ∀ (S : Fin n → Fin n → Fin n → PVec n →ₗ[ℝ] PVec n) (c : ℝ),
          (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            x i ^ 2 * x j * x k * pIP F ((c • LinearMap.id - S i j k : PVec n →ₗ[ℝ] PVec n) F)) =
          c * (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k) * pIP F F -
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            x i ^ 2 * x j * x k * pIP F (S i j k F) := by
        intro S c
        have hstep : ∀ i j k : Fin n,
            x i ^ 2 * x j * x k * pIP F ((c • LinearMap.id - S i j k : PVec n →ₗ[ℝ] PVec n) F) =
            c * (x i ^ 2 * x j * x k) * pIP F F - x i ^ 2 * x j * x k * pIP F (S i j k F) := by
          intro i j k
          rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              pIP_sub_right, pIP_smul_right]; ring
        have hs1 : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            x i ^ 2 * x j * x k * pIP F ((c • LinearMap.id - S i j k : PVec n →ₗ[ℝ] PVec n) F)) =
            (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, c * (x i ^ 2 * x j * x k) * pIP F F) -
            (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k * pIP F (S i j k F)) := by
          rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
          rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
          rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => hstep i j k
        rw [hs1]; congr 1
        rw [mul_sum, sum_mul]; refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, sum_mul]; refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, sum_mul]
      have h12_4 : ∀ (S : Fin n → Fin n → Fin n → Fin n → PVec n →ₗ[ℝ] PVec n) (c : ℝ),
          (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k,
              x i * x j * x k * x l * pIP F ((c • LinearMap.id - S i j k l : PVec n →ₗ[ℝ] PVec n) F)) =
          c * (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l) * pIP F F -
          ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l * pIP F (S i j k l F) := by
        intro S c
        have hstep : ∀ i j k l : Fin n,
            x i * x j * x k * x l * pIP F ((c • LinearMap.id - S i j k l : PVec n →ₗ[ℝ] PVec n) F) =
            c * (x i * x j * x k * x l) * pIP F F - x i * x j * x k * x l * pIP F (S i j k l F) := by
          intro i j k l
          rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              pIP_sub_right, pIP_smul_right]; ring
        have hs1 : (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
            ∑ l ∈ ((U.erase i).erase j).erase k,
              x i * x j * x k * x l * pIP F ((c • LinearMap.id - S i j k l : PVec n →ₗ[ℝ] PVec n) F)) =
            (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
              ∑ l ∈ ((U.erase i).erase j).erase k, c * (x i * x j * x k * x l) * pIP F F) -
            (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
              ∑ l ∈ ((U.erase i).erase j).erase k, x i * x j * x k * x l * pIP F (S i j k l F)) := by
          rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
          rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
          rw [← sum_sub_distrib]; refine sum_congr rfl fun k _ => ?_
          rw [← sum_sub_distrib]; exact sum_congr rfl fun l _ => hstep i j k l
        rw [hs1]; congr 1
        rw [mul_sum, sum_mul]; refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, sum_mul]; refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, sum_mul]; refine sum_congr rfl fun k _ => ?_
        rw [mul_sum, sum_mul]
      rw [h12 (fun i j k =>
            (pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
            (cesiA v j k).comp (pLinAct (Equiv.swap v i)) +
            (cesiA v i j).comp (cesiA v i k) +
            (cesiA v i k).comp (cesiA v i j)) 4,
          h12_4 (fun i j k l =>
            (cesiA v i j).comp (cesiA v k l) + (cesiA v k l).comp (cesiA v i j) +
            (cesiA v i k).comp (cesiA v j l) + (cesiA v j l).comp (cesiA v i k) +
            (cesiA v i l).comp (cesiA v j k) + (cesiA v j k).comp (cesiA v i l)) 6]
      have h3_split :
          (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k *
            pIP F (((pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
                    (cesiA v j k).comp (pLinAct (Equiv.swap v i)) +
                    (cesiA v i j).comp (cesiA v i k) +
                    (cesiA v i k).comp (cesiA v i j)) F)) =
          (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k *
            pIP F (((pLinAct (Equiv.swap v i)).comp (cesiA v j k) +
                    (cesiA v j k).comp (pLinAct (Equiv.swap v i))) F)) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, x i ^ 2 * x j * x k *
            pIP F (((cesiA v i j).comp (cesiA v i k) +
                    (cesiA v i k).comp (cesiA v i j)) F)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => by
          rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by
            rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_
            simp only [LinearMap.add_apply, pIP_add_right, add_assoc]; ring
      rw [h3_split]
      have h2_lhs :
          (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F (((pLinAct (Equiv.swap v i)).comp (pLinAct (Equiv.swap v j)) +
                    (pLinAct (Equiv.swap v j)).comp (pLinAct (Equiv.swap v i))) F)) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F ((cesiA v i j).comp (cesiA v i j) F)) =
          3 * (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2) * pIP F F := by
        rw [← h2_split]
        have h1 : (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F (((pLinAct (Equiv.swap v i)).comp (pLinAct (Equiv.swap v j)) +
                    (pLinAct (Equiv.swap v j)).comp (pLinAct (Equiv.swap v i))) F)) =
          (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F ((pLinAct (Equiv.swap v i)) ((pLinAct (Equiv.swap v j)) F))) +
          (∑ i ∈ U, ∑ j ∈ U.erase i, x i ^ 2 * x j ^ 2 *
            pIP F ((pLinAct (Equiv.swap v j)) ((pLinAct (Equiv.swap v i)) F))) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
          rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
          simp only [LinearMap.add_apply, LinearMap.comp_apply, pIP_add_right]; ring
        rw [h1]; congr 1
      have h4_eq : (∑ i ∈ U, x i ^ 4 * pIP F F) = (∑ i ∈ U, x i ^ 4) * pIP F F :=
        (sum_mul U (fun i => x i ^ 4) (pIP F F)).symm
      have h31_eq : (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j + x j ^ 3 * x i) * 2 * pIP F F) =
          2 * (∑ i ∈ U, ∑ j ∈ U.erase i, (x i ^ 3 * x j + x j ^ 3 * x i)) * pIP F F := by
        rw [mul_sum, sum_mul]; refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, sum_mul]; exact sum_congr rfl fun j _ => by ring
      rw [h4_eq, h31_eq]
      dsimp only [U] at h2_lhs ⊢
      linarith [h2_lhs]
    rw [hexp]
    refine add_nonneg ?_ ?_
    · refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => sum_nonneg fun j hj =>
        sum_nonneg fun k hk => ?_)
      have hvi := (mem_erase.mp hi).1.symm
      have hvj := (mem_erase.mp (mem_of_mem_erase hj)).1.symm
      have hvk := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hk))).1.symm
      have hij := (mem_erase.mp hj).1.symm
      have hik := (mem_erase.mp (mem_of_mem_erase hk)).1.symm
      have hjk := (mem_erase.mp hk).1.symm
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hx j)) (hx k))
        (cesi_M3_nonneg hvi hvj hvk hij hik hjk F)
    · refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => sum_nonneg fun j hj =>
        sum_nonneg fun k hk => sum_nonneg fun l hl => ?_)
      have hvi := (mem_erase.mp hi).1.symm
      have hvj := (mem_erase.mp (mem_of_mem_erase hj)).1.symm
      have hvk := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hk))).1.symm
      have hvl := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hl)))).1.symm
      have hij := (mem_erase.mp hj).1.symm
      have hik := (mem_erase.mp (mem_of_mem_erase hk)).1.symm
      have hil := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hl))).1.symm
      have hjk := (mem_erase.mp hk).1.symm
      have hjl := (mem_erase.mp (mem_of_mem_erase hl)).1.symm
      have hkl := (mem_erase.mp hl).1.symm
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j)) (hx k)) (hx l))
        (cesi_M4_nonneg hvi hvj hvk hvl hij hik hil hjk hjl hkl F)
  have hcs : pIP F (wHat F) ^ 2 ≤ pIP F F * pIP (wHat F) (wHat F) := by
    simpa [pIP, sq] using sum_mul_sq_le_sq_mul_sq univ F (wHat F)
  have hnn_rhs : 0 ≤ Iw * pIP F F := mul_nonneg hIw_nn (pIP_self_nonneg F)
  have hbound : pIP F (wHat F) ≤ Iw * pIP F F := by
    nlinarith [sq_nonneg (pIP F (wHat F) - Iw * pIP F F), pIP_self_nonneg F]
  linarith

/-! Section 3: Aldous' spectral gap conjecture (`σ = (n-1, 1)`) -/

private noncomputable def graphEnergy {n : ℕ} (w : Fin n → Fin n → ℝ) (g : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j), w i j * (g i - g j) ^ 2

private noncomputable def pTotalEnergy {n : ℕ} (w : Fin n → Fin n → ℝ) (F : PVec n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j), w i j * pSwapEnergy i j F

private noncomputable def stdGap (n : ℕ) (w : Fin n → Fin n → ℝ) : ℝ :=
  sInf {r | ∃ g : Fin n → ℝ, (∑ i, g i) = 0 ∧ g ≠ 0 ∧ r = graphEnergy w g / ∑ i, (g i) ^ 2}

private lemma graphEnergy_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) (g : Fin n → ℝ) : 0 ≤ graphEnergy w g :=
  sum_nonneg fun i _ => sum_nonneg fun j hj =>
    mul_nonneg (hw i j (mem_filter.mp hj).2) (sq_nonneg _)

private lemma stdSet_nonempty {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℝ) :
    {r | ∃ g : Fin n → ℝ, (∑ i, g i) = 0 ∧ g ≠ 0 ∧
      r = graphEnergy w g / ∑ i, (g i) ^ 2}.Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let g : Fin n → ℝ := fun i => if i = i0 then 1 else if i = i1 then -1 else 0
  refine ⟨_, g, ?_, ?_, rfl⟩
  · rw [← add_sum_erase univ g (mem_univ i0),
        ← add_sum_erase (univ.erase i0) g (mem_erase.mpr ⟨hne01.symm, mem_univ i1⟩)]
    have h0 : ∑ i ∈ (univ.erase i0).erase i1, g i = 0 :=
      sum_eq_zero fun i hi => by
        simp [g, (mem_erase.mp hi).1, (mem_erase.mp (mem_erase.mp hi).2).1]
    rw [h0, add_zero]; simp [g, hne01.symm]
  · intro hz; have := congrFun hz i0; simp [g] at this

private lemma stdSet_bddBelow {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) :
    BddBelow {r | ∃ g : Fin n → ℝ, (∑ i, g i) = 0 ∧ g ≠ 0 ∧
      r = graphEnergy w g / ∑ i, (g i) ^ 2} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, _, hne, rfl⟩
  have ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  exact div_nonneg (graphEnergy_nonneg w hw g)
    (lt_of_lt_of_le (sq_pos_of_ne_zero hi) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i))).le

private lemma stdGap_mul_norm_le {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) {g : Fin n → ℝ} (hsum : ∑ i, g i = 0) :
    stdGap n w * ∑ i, (g i) ^ 2 ≤ graphEnergy w g := by
  by_cases hne : g = 0
  · subst hne; simp [graphEnergy]
  · have ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
    have hpos : 0 < ∑ k, (g k) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hi) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i))
    exact (le_div_iff₀ hpos).mp (csInf_le (stdSet_bddBelow w hw) ⟨g, hsum, hne, rfl⟩)

private lemma harmonic_ext {m : ℕ} (hm : 2 ≤ m) (w : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) :
    let v : Fin (m + 1) := Fin.last m
    let x : Fin m → ℝ := fun u => w u.castSucc v
    let D : ℝ := ∑ u : Fin m, x u
    let w' : Fin m → Fin m → ℝ :=
      fun i j => w i.castSucc j.castSucc + if D = 0 then 0 else x i * x j / D
    stdGap (m + 1) w ≤ stdGap m w' := by
  intro v x D w'
  have hx_nn : ∀ u, 0 ≤ x u := fun u => hw u.castSucc v (Fin.castSucc_lt_last u)
  have hD_nn : 0 ≤ D := sum_nonneg fun u _ => hx_nn u
  have hw'_nn : ∀ i j, i < j → 0 ≤ w' i j := fun i j hij => by
    refine add_nonneg (hw _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)) ?_
    split_ifs with hD
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hx_nn i) (hx_nn j)) hD_nn
  refine le_csInf (stdSet_nonempty hm w') ?_
  rintro _ ⟨g, hgsum, hgne, rfl⟩
  let a : ℝ := if D = 0 then 0 else (∑ u : Fin m, x u * g u) / D
  let f : Fin (m + 1) → ℝ := Fin.snoc g a
  let c : ℝ := (∑ i : Fin (m + 1), f i) / ((m + 1 : ℕ) : ℝ)
  let f0 : Fin (m + 1) → ℝ := fun i => f i - c
  have hf0_sum : ∑ i, f0 i = 0 := by
    simp only [f0, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, c]
    field_simp
    ring
  have hf_norm : ∑ i, (f i) ^ 2 = (∑ u, (g u) ^ 2) + a ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [f, Fin.snoc_castSucc, Fin.snoc_last]
  have hf_sum : ∑ i, f i = a := by
    rw [Fin.sum_univ_castSucc]
    simp [f, Fin.snoc_castSucc, Fin.snoc_last, hgsum]
  have hf0_norm : ∑ i, (f0 i) ^ 2 ≥ ∑ u, (g u) ^ 2 := by
    have hcalc : ∑ i, (f0 i) ^ 2 = (∑ i, (f i) ^ 2) - a ^ 2 / ((m + 1 : ℕ) : ℝ) := by
      simp only [f0, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, hf_sum, c]
      have hmpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hmpos]; ring
    rw [hcalc, hf_norm]
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have : a ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ a ^ 2 :=
      div_le_self (sq_nonneg a) h1
    linarith
  have ⟨u0, hu0⟩ : ∃ u0, g u0 ≠ 0 := by by_contra h; push Not at h; exact hgne (funext h)
  have hg_pos : 0 < ∑ u, (g u) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hu0) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ u0))
  have hf0_pos : 0 < ∑ i, (f0 i) ^ 2 := lt_of_lt_of_le hg_pos hf0_norm
  have hf0_ne : f0 ≠ 0 := fun hz => by simp [hz] at hf0_pos
  have hf0_en : graphEnergy w f0 = graphEnergy w' g := by
    have hshift : graphEnergy w f0 = graphEnergy w f := by
      unfold graphEnergy
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [f0]; ring
    rw [hshift]
    unfold graphEnergy
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j ∈ univ.filter (fun j : Fin (m + 1) => Fin.last m < j),
        w (Fin.last m) j * (f (Fin.last m) - f j) ^ 2 = 0 :=
      sum_eq_zero fun j hj => ((not_lt_of_ge (Fin.le_last j)) (mem_filter.mp hj).2).elim
    rw [hlast, add_zero]
    have hsplit : ∀ i : Fin m,
        ∑ j ∈ univ.filter (fun j : Fin (m + 1) => i.castSucc < j),
          w i.castSucc j * (f i.castSucc - f j) ^ 2 =
        (∑ j ∈ univ.filter (fun j : Fin m => i < j),
          w i.castSucc j.castSucc * (g i - g j) ^ 2) +
        x i * (g i - a) ^ 2 := by
      intro i
      rw [sum_filter, Fin.sum_univ_castSucc, if_pos (Fin.castSucc_lt_last i)]
      simp only [Fin.castSucc_lt_castSucc_iff, f, Fin.snoc_castSucc, Fin.snoc_last, x, v, sum_filter]
    rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib]
    have hstar : (∑ i : Fin m, x i * (g i - a) ^ 2) =
        ∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
          (if D = 0 then 0 else x i * x j / D) * (g i - g j) ^ 2 := by
      by_cases hD0 : D = 0
      · have hx0 : ∀ u, x u = 0 := fun u =>
          le_antisymm (hD0 ▸ single_le_sum (fun k _ => hx_nn k) (mem_univ u)) (hx_nn u)
        simp [hD0, hx0]
      · simp only [hD0, ↓reduceIte]
        have hdbl : (∑ i : Fin m, ∑ j : Fin m, (x i * x j / D) * (g i - g j) ^ 2) =
            2 * ∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
              (x i * x j / D) * (g i - g j) ^ 2 := by
          have htri : ∀ i j : Fin m,
              (x i * x j / D) * (g i - g j) ^ 2 =
              (if i < j then (x i * x j / D) * (g i - g j) ^ 2 else 0) +
              (if j < i then (x i * x j / D) * (g i - g j) ^ 2 else 0) := by
            intro i j
            rcases lt_trichotomy i j with h | rfl | h
            · simp [h, lt_asymm h]
            · simp
            · simp [h, lt_asymm h]
          rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => htri i j]
          simp_rw [sum_add_distrib]
          have hsym : (∑ i : Fin m, ∑ j : Fin m,
                if j < i then (x i * x j / D) * (g i - g j) ^ 2 else 0) =
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j then (x i * x j / D) * (g i - g j) ^ 2 else 0 := by
            rw [sum_comm]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
              by_cases h : i < j <;> simp [h]; ring
          simp_rw [sum_filter] at *; linarith
        have hL : (∑ i : Fin m, ∑ j : Fin m, (x i * x j / D) * (g i - g j) ^ 2) =
            2 * ∑ i : Fin m, x i * (g i - a) ^ 2 := by
          have hexp : ∀ i j : Fin m,
              (x i * x j / D) * (g i - g j) ^ 2 =
              (x i * g i ^ 2) * (x j / D) + (x j * g j ^ 2) * (x i / D) -
              2 * (x i * g i) * (x j * g j) / D := fun _ _ => by ring
          simp_rw [hexp, sum_sub_distrib, sum_add_distrib]
          have h1 : (∑ i : Fin m, ∑ j : Fin m, (x i * g i ^ 2) * (x j / D)) =
              ∑ i : Fin m, x i * g i ^ 2 := by
            refine sum_congr rfl fun i _ => ?_
            rw [← mul_sum, ← sum_div]
            change x i * g i ^ 2 * (D / D) = _
            field_simp [hD0]
          have h2 : (∑ i : Fin m, ∑ j : Fin m, (x j * g j ^ 2) * (x i / D)) =
              ∑ i : Fin m, x i * g i ^ 2 := by rw [sum_comm]; exact h1
          have h3 : (∑ i : Fin m, ∑ j : Fin m, 2 * (x i * g i) * (x j * g j) / D) =
              2 * (∑ u : Fin m, x u * g u) ^ 2 / D := by
            simp_rw [show ∀ i j : Fin m, 2 * (x i * g i) * (x j * g j) / D =
                (2 / D) * ((x i * g i) * (x j * g j)) from fun _ _ => by ring,
              ← mul_sum, ← sum_mul]
            ring
          rw [h1, h2, h3]
          have ha_eq : a = (∑ u : Fin m, x u * g u) / D := by simp [a, hD0]
          have hrhs : (∑ i : Fin m, x i * (g i - a) ^ 2) =
              (∑ i : Fin m, x i * g i ^ 2) - (∑ u : Fin m, x u * g u) ^ 2 / D := by
            simp_rw [show ∀ i, x i * (g i - a) ^ 2 =
                x i * g i ^ 2 - 2 * a * (x i * g i) + a ^ 2 * x i from fun _ => by ring,
              sum_add_distrib, sum_sub_distrib, ← mul_sum]
            change _ - _ + a ^ 2 * D = _
            rw [ha_eq]; field_simp [hD0]; ring
          rw [hrhs]; ring
        linarith
    rw [hstar, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by dsimp [w']; ring
  calc stdGap (m + 1) w
      ≤ graphEnergy w f0 / ∑ i, (f0 i) ^ 2 :=
        csInf_le (stdSet_bddBelow w hw) ⟨f0, hf0_sum, hf0_ne, rfl⟩
    _ = graphEnergy w' g / ∑ i, (f0 i) ^ 2 := by rw [hf0_en]
    _ ≤ graphEnergy w' g / ∑ u, (g u) ^ 2 :=
        div_le_div_of_nonneg_left (graphEnergy_nonneg w' hw'_nn g) hg_pos hf0_norm

-- Caputo-Liggett-Richthammer theorem: `stdGap n w * ‖F‖^2 ≤ pTotalEnergy w F` for `∑ F = 0`!
private lemma clr_theorem :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (w : Fin n → Fin n → ℝ), (∀ i j, i < j → 0 ≤ w i j) →
      ∀ (F : PVec n), (∑ π : Equiv.Perm (Fin n), F π) = 0 →
        stdGap n w * pIP F F ≤ pTotalEnergy w F := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      intro w hw F hFsum
      let s01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, s01} := by decide
      have hne : (1 : Equiv.Perm (Fin 2)) ≠ s01 := by decide
      have hsum : F 1 + F s01 = 0 := by simpa [huniv, hne] using hFsum
      have hnorm : pIP F F = 2 * F 1 ^ 2 := by
        unfold pIP; rw [huniv, sum_pair hne, show F s01 = -F 1 by linarith]; ring
      have hener : pTotalEnergy w F = 4 * w 0 1 * F 1 ^ 2 := by
        unfold pTotalEnergy
        have hf0 : ({0, 1} : Finset (Fin 2)).filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
        have hf1 : ({0, 1} : Finset (Fin 2)).filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
        rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, sum_pair (by decide : (0 : Fin 2) ≠ 1)]
        simp only [hf0, hf1, sum_singleton, sum_empty, add_zero]
        unfold pSwapEnergy
        rw [huniv, sum_pair hne]
        have hs_sq : s01 * s01 = 1 := by decide
        have hs_eq : Equiv.swap (0 : Fin 2) 1 = s01 := rfl
        have hFs : F s01 = -F 1 := by linarith
        simp only [mul_one, hs_eq, hs_sq, hFs]
        ring
      have hgap : stdGap 2 w ≤ 2 * w 0 1 := by
        let g : Fin 2 → ℝ := ![1, -1]
        have hgs : ∑ i : Fin 2, g i = 0 := by
          rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, sum_pair (by decide)]; norm_num [g]
        have hgne : g ≠ 0 := fun h => by have := congrFun h 0; norm_num [g] at this
        have hgn : ∑ i : Fin 2, (g i) ^ 2 = 2 := by
          rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, sum_pair (by decide)]; norm_num [g]
        have hge : graphEnergy w g = 4 * w 0 1 := by
          unfold graphEnergy
          have hf0 : ({0, 1} : Finset (Fin 2)).filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
          have hf1 : ({0, 1} : Finset (Fin 2)).filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
          rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, sum_pair (by decide)]
          simp only [hf0, hf1, sum_singleton, sum_empty, add_zero]; norm_num [g]; ring
        have := csInf_le (stdSet_bddBelow w hw) ⟨g, hgs, hgne, rfl⟩
        rw [hge, hgn] at this; unfold stdGap; linarith
      rw [hnorm, hener]; nlinarith [sq_nonneg (F 1)]
    · have hm : 2 ≤ m := by omega
      intro w hw F hFsum
      let N := m + 1
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hfact : (Nat.factorial m : ℝ) > 0 := by exact_mod_cast Nat.factorial_pos m
      have hfact_m1 : (Nat.factorial (m - 1) : ℝ) > 0 := by exact_mod_cast Nat.factorial_pos (m - 1)
      have hcard_fix : ∀ (k a : Fin N),
          ((univ : Finset (Equiv.Perm (Fin N))).filter (fun π => π k = a)).card =
          Nat.factorial m := by
        intro k a
        let e : {π : Equiv.Perm (Fin N) // π k = a} ≃ Equiv.Perm (Fin m) :=
          { toFun := fun ⟨π, hπ⟩ =>
              have hne1 : ∀ u : Fin m, π (k.succAbove u) ≠ a := fun u h =>
                Fin.succAbove_ne k u (π.injective (h.trans hπ.symm))
              have hne2 : ∀ u : Fin m, π.symm (a.succAbove u) ≠ k := fun u h =>
                Fin.succAbove_ne a u (π.symm.injective (h.trans
                  ((Equiv.symm_apply_eq π).mpr hπ.symm).symm))
              { toFun := fun u => (Fin.exists_succAbove_eq (hne1 u)).choose
                invFun := fun u => (Fin.exists_succAbove_eq (hne2 u)).choose
                left_inv := fun u =>
                  Fin.succAbove_right_injective (p := k) (by
                    rw [(Fin.exists_succAbove_eq (hne2 _)).choose_spec,
                        (Fin.exists_succAbove_eq (hne1 u)).choose_spec, Equiv.symm_apply_apply])
                right_inv := fun u =>
                  Fin.succAbove_right_injective (p := a) (by
                    rw [(Fin.exists_succAbove_eq (hne1 _)).choose_spec,
                        (Fin.exists_succAbove_eq (hne2 u)).choose_spec, Equiv.apply_symm_apply]) }
            invFun := fun σ =>
              ⟨{ toFun := fun x => if hx : x = k then a else Fin.succAbove a (σ (Fin.exists_succAbove_eq hx).choose)
                 invFun := fun y => if hy : y = a then k else Fin.succAbove k (σ.symm (Fin.exists_succAbove_eq hy).choose)
                 left_inv := fun x => by
                   by_cases hx : x = k
                   · subst hx; simp
                   · simp only [hx, ↓reduceDIte]
                     have hne : Fin.succAbove a (σ (Fin.exists_succAbove_eq hx).choose) ≠ a :=
                       Fin.succAbove_ne a _
                     simp only [hne, ↓reduceDIte]
                     have hs := (Fin.exists_succAbove_eq hne).choose_spec
                     have hs' : (Fin.exists_succAbove_eq hne).choose = σ (Fin.exists_succAbove_eq hx).choose :=
                       Fin.succAbove_right_injective hs
                     rw [hs', Equiv.symm_apply_apply]
                     exact (Fin.exists_succAbove_eq hx).choose_spec
                 right_inv := fun y => by
                   by_cases hy : y = a
                   · subst hy; simp
                   · simp only [hy, ↓reduceDIte]
                     have hne : Fin.succAbove k (σ.symm (Fin.exists_succAbove_eq hy).choose) ≠ k :=
                       Fin.succAbove_ne k _
                     simp only [hne, ↓reduceDIte]
                     have hs := (Fin.exists_succAbove_eq hne).choose_spec
                     have hs' : (Fin.exists_succAbove_eq hne).choose = σ.symm (Fin.exists_succAbove_eq hy).choose :=
                       Fin.succAbove_right_injective hs
                     rw [hs', Equiv.apply_symm_apply]
                     exact (Fin.exists_succAbove_eq hy).choose_spec }, by simp⟩
            left_inv := fun ⟨π, hπ⟩ => by
              apply Subtype.ext; apply Equiv.ext; intro x; dsimp only
              by_cases hx : x = k
              · subst hx; simp [hπ]
              · have hπ_ne : ∀ u : Fin m, π (k.succAbove u) ≠ a := fun u h =>
                  Fin.succAbove_ne k u (π.injective (h.trans hπ.symm))
                change (if h : x = k then a else
                  a.succAbove (Fin.exists_succAbove_eq (hπ_ne (Fin.exists_succAbove_eq h).choose)).choose) = π x
                rw [dif_neg hx, (Fin.exists_succAbove_eq (hπ_ne _)).choose_spec,
                    (Fin.exists_succAbove_eq hx).choose_spec]
            right_inv := fun σ => by
              apply Equiv.ext; intro u; dsimp only [Equiv.coe_fn_mk]
              have hne : Fin.succAbove k u ≠ k := Fin.succAbove_ne k u
              have hne2 : (if hx : Fin.succAbove k u = k then a else
                  Fin.succAbove a (σ (Fin.exists_succAbove_eq hx).choose)) ≠ a := by
                simp only [hne, ↓reduceDIte]; exact Fin.succAbove_ne a _
              apply Fin.succAbove_right_injective (p := a)
              rw [(Fin.exists_succAbove_eq hne2).choose_spec]
              simp only [hne, ↓reduceDIte]
              congr 1; exact congrArg σ (Fin.succAbove_right_injective
                (Fin.exists_succAbove_eq hne).choose_spec) }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
      have hcard_pair : ∀ (k l a b : Fin N), k ≠ l → a ≠ b →
          ((univ : Finset (Equiv.Perm (Fin N))).filter (fun π => π k = a ∧ π l = b)).card =
          Nat.factorial (m - 1) := by
        intro k l a b hkl hab
        have htot : ∑ b' ∈ univ.erase a,
            ((univ : Finset (Equiv.Perm (Fin N))).filter (fun π => π k = a ∧ π l = b')).card =
            Nat.factorial m := by
          rw [← hcard_fix k a]
          rw [← card_biUnion]
          · congr 1; ext π; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase, and_true]
            exact ⟨fun ⟨_, _, h, _⟩ => h,
              fun h => ⟨π l, fun he => hkl (π.injective (h.trans he.symm)), h, rfl⟩⟩
          · intro b1 _ b2 _ hne
            exact Finset.disjoint_left.mpr fun π h1 h2 =>
              hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
        have heq_all : ∀ b' ∈ univ.erase a,
            ((univ : Finset (Equiv.Perm (Fin N))).filter (fun π => π k = a ∧ π l = b')).card =
            ((univ : Finset (Equiv.Perm (Fin N))).filter (fun π => π k = a ∧ π l = b)).card := by
          intro b' hb'
          have hba' : b' ≠ a := (mem_erase.mp hb').1
          refine card_bij (fun π _ => Equiv.swap b' b * π) ?_ ?_ ?_
          · intro π hπ
            obtain ⟨_, h1, h2⟩ := mem_filter.mp hπ
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
            · simp [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hba'.symm hab]
            · simp [Equiv.Perm.mul_apply, h2]
          · intro _ _ _ _ h; exact mul_left_cancel h
          · intro π hπ
            obtain ⟨_, h1, h2⟩ := mem_filter.mp hπ
            refine ⟨Equiv.swap b' b * π, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp [← mul_assoc]⟩
            · simp [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hba'.symm hab]
            · simp [Equiv.Perm.mul_apply, h2]
        rw [sum_congr rfl heq_all, sum_const, card_erase_of_mem (mem_univ a), card_univ,
          Fintype.card_fin, smul_eq_mul] at htot
        have hfac : Nat.factorial m = m * Nat.factorial (m - 1) := by
          cases m with | zero => omega | succ k => simp [Nat.factorial_succ]
        rw [show N - 1 = m from rfl, hfac] at htot
        exact Nat.eq_of_mul_eq_mul_left (by omega) htot
      -- Explicit 1-card marginal projection `F = F₁ + F⊥`
      let g (k : Fin N) (a : Fin N) : ℝ :=
        (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), F π) / (Nat.factorial m : ℝ)
      have hg_sum_a : ∀ k : Fin N, ∑ a : Fin N, g k a = 0 := by
        intro k
        simp only [g, ← sum_div]
        have : ∑ a : Fin N, ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), F π =
            ∑ π : Equiv.Perm (Fin N), F π := by
          simp_rw [sum_filter]; rw [sum_comm]; simp
        rw [this, hFsum, zero_div]
      have hg_sum_k : ∀ a : Fin N, ∑ k : Fin N, g k a = 0 := by
        intro a
        simp only [g, ← sum_div]
        have : ∑ k : Fin N, ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), F π =
            ∑ π : Equiv.Perm (Fin N), F π := by
          simp_rw [sum_filter]; rw [sum_comm]
          refine sum_congr rfl fun π _ => ?_
          rw [sum_eq_single (π.symm a)]
          · simp
          · intro k _ hne; rw [if_neg]; intro h; exact hne ((Equiv.symm_apply_eq π).mpr h.symm).symm
          · intro h; exact (h (mem_univ _)).elim
        rw [this, hFsum, zero_div]
      let c1 : ℝ := (m : ℝ) / (N : ℝ)
      let F1 : PVec N := fun π => c1 * ∑ k : Fin N, g k (π k)
      let Fp : PVec N := F - F1
      have hcorr : ∀ (f₁ f₂ : Fin N → Fin N → ℝ),
          (∀ k, ∑ a, f₁ k a = 0) → (∀ k, ∑ a, f₂ k a = 0) →
          (∀ a, ∑ k, f₁ k a = 0) → (∀ a, ∑ k, f₂ k a = 0) →
          (∑ π : Equiv.Perm (Fin N), (∑ k, f₁ k (π k)) * (∑ l, f₂ l (π l))) =
            ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) * ∑ k : Fin N, ∑ a : Fin N, f₁ k a * f₂ k a := by
        intro f₁ f₂ h1a h2a h1k h2k
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        have hpair : ∀ k l : Fin N,
            (∑ π : Equiv.Perm (Fin N), f₁ k (π k) * f₂ l (π l)) =
            if k = l then (Nat.factorial m : ℝ) * ∑ a, f₁ k a * f₂ k a
            else -(Nat.factorial (m - 1) : ℝ) * ∑ a, f₁ k a * f₂ l a := by
          intro k l
          by_cases hkl : k = l
          · subst hkl; rw [if_pos rfl]
            have : ∀ a : Fin N,
                ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), f₁ k (π k) * f₂ k (π k) =
                (Nat.factorial m : ℝ) * (f₁ k a * f₂ k a) := by
              intro a
              rw [sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2]]
              simp [hcard_fix k a]
            rw [mul_sum, ← sum_congr rfl fun a _ => this a]
            simp_rw [sum_filter]; rw [sum_comm]; simp
          · rw [if_neg hkl]
            have : ∑ π : Equiv.Perm (Fin N), f₁ k (π k) * f₂ l (π l) =
                ∑ a : Fin N, ∑ b ∈ univ.erase a,
                  (Nat.factorial (m - 1) : ℝ) * (f₁ k a * f₂ l b) := by
              have hsplit : ∀ a b : Fin N, a ≠ b →
                  ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a ∧ π l = b),
                    f₁ k (π k) * f₂ l (π l) =
                  (Nat.factorial (m - 1) : ℝ) * (f₁ k a * f₂ l b) := by
                intro a b hab
                rw [sum_congr rfl fun π hπ => by
                  obtain ⟨h1, h2⟩ := (mem_filter.mp hπ).2; rw [h1, h2]]
                simp [hcard_pair k l a b hkl hab]
              rw [show (∑ a : Fin N, ∑ b ∈ univ.erase a,
                    (Nat.factorial (m - 1) : ℝ) * (f₁ k a * f₂ l b)) =
                  ∑ a : Fin N, ∑ b : Fin N,
                    ∑ π : Equiv.Perm (Fin N), if π k = a ∧ π l = b then f₁ k (π k) * f₂ l (π l) else 0 by
                refine sum_congr rfl fun a _ => ?_
                rw [show (∑ b : Fin N, _) = ∑ b ∈ univ.erase a, _ by
                  rw [← add_sum_erase univ _ (mem_univ a)]
                  have hz : (∑ π : Equiv.Perm (Fin N),
                      if π k = a ∧ π l = a then f₁ k (π k) * f₂ l (π l) else 0) = 0 :=
                    sum_eq_zero fun π _ => by
                      rw [if_neg]; rintro ⟨h1, h2⟩; exact hkl (π.injective (h1.trans h2.symm))
                  rw [hz, zero_add]]
                exact sum_congr rfl fun b hb => by
                  rw [← sum_filter, hsplit a b (mem_erase.mp hb).1.symm]]
              rw [sum_comm]
              conv_rhs => arg 2; ext b; rw [sum_comm]
              rw [sum_comm]
              refine sum_congr rfl fun π _ => ?_
              rw [sum_eq_single (π l)]
              · rw [sum_eq_single (π k)]
                · rw [if_pos ⟨rfl, rfl⟩]
                · intro a _ hne; rw [if_neg]; rintro ⟨h1, _⟩; exact hne h1.symm
                · intro h; exact (h (mem_univ _)).elim
              · intro b _ hne
                exact sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨_, h2⟩; exact hne h2.symm
              · intro h; exact (h (mem_univ _)).elim
            rw [this]
            have hrow : ∀ a : Fin N,
                (∑ b ∈ univ.erase a, f₁ k a * f₂ l b) = -(f₁ k a * f₂ l a) := by
              intro a
              rw [← mul_sum]
              have : ∑ b ∈ univ.erase a, f₂ l b = -f₂ l a := by
                have := add_sum_erase univ (f₂ l) (mem_univ a)
                rw [h2a l] at this; linarith
              rw [this]; ring
            rw [sum_congr rfl fun a _ => by rw [← mul_sum, hrow a]]
            simp_rw [mul_neg, sum_neg_distrib, ← mul_sum]; ring
        have : ∑ k : Fin N, ∑ l : Fin N, ∑ π : Equiv.Perm (Fin N), f₁ k (π k) * f₂ l (π l) =
            ∑ k : Fin N, ∑ l : Fin N,
              (if k = l then (Nat.factorial m : ℝ) * ∑ a, f₁ k a * f₂ k a
               else -(Nat.factorial (m - 1) : ℝ) * ∑ a, f₁ k a * f₂ l a) :=
          sum_congr rfl fun k _ => sum_congr rfl fun l _ => hpair k l
        conv_lhs => arg 2; ext k; rw [sum_comm]
        rw [this]
        have hfac : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
          exact_mod_cast (by cases m with | zero => omega | succ k => simp [Nat.factorial_succ])
        have hcross : ∑ k : Fin N, ∑ l : Fin N, ∑ a : Fin N, f₁ k a * f₂ l a = 0 := by
          conv_lhs => arg 2; ext k; rw [sum_comm]
          rw [sum_comm]
          refine sum_eq_zero fun a _ => ?_
          simp_rw [← mul_sum, h2k a, mul_zero, sum_const_zero]
        have hsplit : ∀ k l : Fin N,
            (if k = l then (Nat.factorial m : ℝ) * ∑ a, f₁ k a * f₂ k a
             else -(Nat.factorial (m - 1) : ℝ) * ∑ a, f₁ k a * f₂ l a) =
            (if k = l then ((m : ℝ) + 1) * (Nat.factorial (m - 1) : ℝ) * ∑ a, f₁ k a * f₂ k a else 0) -
            (Nat.factorial (m - 1) : ℝ) * ∑ a, f₁ k a * f₂ l a := by
          intro k l
          by_cases h : k = l
          · subst h; simp [hfac]; ring
          · simp [h]
        simp_rw [hsplit, sum_sub_distrib, ← mul_sum]
        rw [hcross, mul_zero, sub_zero]
        simp only [sum_ite_eq, mem_univ, ↓reduceIte]
        have hNeq : (N : ℝ) = (m : ℝ) + 1 := by push_cast [N]; rfl
        rw [← hNeq, ← mul_sum]
      have hFp_marg : ∀ k a : Fin N,
          ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), Fp π = 0 := by
        intro k a
        let e_ka : Fin N → ℝ := fun b => if b = a then 1 - 1 / (N : ℝ) else -1 / (N : ℝ)
        have he_sum : ∑ b : Fin N, e_ka b = 0 := by
          simp only [e_ka]
          have : ∑ b : Fin N, (if b = a then (1 : ℝ) - 1 / (N : ℝ) else -1 / (N : ℝ)) =
              (∑ b : Fin N, if b = a then (1 : ℝ) else 0) - ∑ _b : Fin N, (1 / (N : ℝ)) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [this]; simp [hNpos.ne']
        let f2 (l b : Fin N) : ℝ := (if l = k then (m : ℝ) / (N : ℝ) else -1 / (N : ℝ)) * e_ka b
        have hf2a : ∀ l, ∑ b, f2 l b = 0 := fun l => by dsimp [f2]; rw [← mul_sum, he_sum, mul_zero]
        have hf2k : ∀ b, ∑ l, f2 l b = 0 := fun b => by
          dsimp [f2]; rw [← sum_mul]
          have : ∑ l : Fin N, (if l = k then (m : ℝ) / (N : ℝ) else -1 / (N : ℝ)) = 0 := by
            have : ∑ l : Fin N, (if l = k then (m : ℝ) / (N : ℝ) else -1 / (N : ℝ)) =
                (∑ l : Fin N, if l = k then (1 : ℝ) else 0) - ∑ _l : Fin N, (1 / (N : ℝ)) := by
              rw [← sum_sub_distrib]; refine sum_congr rfl fun l _ => ?_
              split_ifs
              · have hNeq : (N : ℝ) = (m : ℝ) + 1 := by push_cast [N]; rfl
                field_simp [hNpos.ne']; rw [hNeq]; ring
              · ring
            rw [this]; simp [hNpos.ne']
          rw [this, zero_mul]
        have hF1_eq : pIP F1 (fun π => ∑ l, f2 l (π l)) = pIP F (fun π => ∑ l, f2 l (π l)) := by
          unfold pIP
          have hL : (∑ π, F1 π * ∑ l, f2 l (π l)) =
              c1 * ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
              ∑ l, ∑ b, g l b * f2 l b := by
            simp_rw [F1, mul_assoc, ← mul_sum]
            rw [hcorr g f2 hg_sum_a hf2a hg_sum_k hf2k]; ring
          have hR : (∑ π, F π * ∑ l, f2 l (π l)) =
              (Nat.factorial m : ℝ) * ∑ l, ∑ b, g l b * f2 l b := by
            simp_rw [mul_sum]; rw [sum_comm]
            have : ∀ l, ∑ π, F π * f2 l (π l) = (Nat.factorial m : ℝ) * ∑ b, g l b * f2 l b := by
              intro l
              rw [show ∑ π : Equiv.Perm (Fin N), F π * f2 l (π l) =
                  ∑ b : Fin N, ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π l = b),
                    F π * f2 l b by
                simp_rw [sum_filter]; rw [sum_comm]
                exact sum_congr rfl fun π _ => by simp]
              rw [mul_sum]
              exact sum_congr rfl fun b _ => by rw [← sum_mul]; dsimp [g]; field_simp [hfact.ne']
            rw [sum_congr rfl fun l _ => this l]
            exact sum_congr rfl fun _ _ => by rw [mul_sum]
          rw [hL, hR]
          have hfac : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
            exact_mod_cast (by cases m with | zero => omega | succ k => simp [Nat.factorial_succ])
          have hc1 : c1 * ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) = (Nat.factorial m : ℝ) := by
            dsimp [c1]; rw [hfac]; field_simp [hNpos.ne']
          rw [hc1]
        have hproj : ∀ π : Equiv.Perm (Fin N), ∑ l, f2 l (π l) = e_ka (π k) := by
          intro π; dsimp [f2]
          have : ∑ l : Fin N, (if l = k then (m : ℝ) / (N : ℝ) else -1 / (N : ℝ)) * e_ka (π l) =
              e_ka (π k) - (1 / (N : ℝ)) * ∑ l : Fin N, e_ka (π l) := by
            have h1 : ∀ l : Fin N,
                (if l = k then (m : ℝ) / (N : ℝ) else -1 / (N : ℝ)) * e_ka (π l) =
                (if l = k then e_ka (π l) else 0) - (1 / (N : ℝ)) * e_ka (π l) := by
              intro l; split_ifs
              · have hNeq : (N : ℝ) = (m : ℝ) + 1 := by push_cast [N]; rfl
                field_simp [hNpos.ne']; rw [hNeq]; ring
              · ring
            rw [sum_congr rfl fun l _ => h1 l, sum_sub_distrib, ← mul_sum]
            simp [sum_ite_eq']
          rw [this, show ∑ l, e_ka (π l) = ∑ b, e_ka b from Equiv.sum_comp π e_ka, he_sum,
            mul_zero, sub_zero]
        have hFp_ip : pIP Fp (fun π => e_ka (π k)) = 0 := by
          change pIP (F - F1) (fun π => e_ka (π k)) = 0
          rw [pIP_sub_left]; simp_rw [← hproj]; rw [hF1_eq, sub_self]
        have hFp_sum : ∑ π, Fp π = 0 := by
          have hF1_sum : ∑ π, F1 π = 0 := by
            simp only [F1, ← mul_sum]; rw [sum_comm]
            refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ?_)
            have : ∑ π : Equiv.Perm (Fin N), g k (π k) =
                (Nat.factorial m : ℝ) * ∑ a, g k a := by
              rw [show ∑ π : Equiv.Perm (Fin N), g k (π k) =
                  ∑ a : Fin N, ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), g k a by
                simp_rw [sum_filter]; rw [sum_comm]; simp]
              simp_rw [sum_const, nsmul_eq_mul, hcard_fix k, ← mul_sum]
            rw [this, hg_sum_a k, mul_zero]
          change ∑ π, (F π - F1 π) = 0
          rw [sum_sub_distrib, show (∑ π, F π) = 0 from (sum_congr rfl fun _ _ => rfl).trans hFsum,
            hF1_sum, sub_self]
        have : pIP Fp (fun π => e_ka (π k)) =
            ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), Fp π := by
          unfold pIP
          have he : ∀ π : Equiv.Perm (Fin N),
              Fp π * e_ka (π k) = (if π k = a then Fp π else 0) - (1 / (N : ℝ)) * Fp π := by
            intro π; dsimp [e_ka]; split_ifs <;> ring
          simp_rw [he, sum_sub_distrib, ← mul_sum, hFp_sum, mul_zero, sub_zero, sum_filter]
        rw [← this, hFp_ip]
      have hFp_orth_F1 : pIP F1 Fp = 0 := by
        unfold pIP
        simp_rw [F1, mul_assoc, ← mul_sum]
        refine mul_eq_zero_of_right _ ?_
        simp_rw [sum_mul]; rw [sum_comm]
        refine sum_eq_zero fun k _ => ?_
        rw [show ∑ π : Equiv.Perm (Fin N), g k (π k) * Fp π =
            ∑ a : Fin N, g k a * ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), Fp π by
          simp_rw [mul_sum, sum_filter]; rw [sum_comm]; simp]
        simp_rw [hFp_marg k, mul_zero, sum_const_zero]
      -- Cross term of energy vanishes because `pAct (swap i j)` preserves `W1`
      have hE_split : pTotalEnergy w F = pTotalEnergy w F1 + pTotalEnergy w Fp := by
        have he_term : ∀ i j : Fin N, pSwapEnergy i j F = pSwapEnergy i j F1 + pSwapEnergy i j Fp := by
          intro i j
          rw [show F = F1 + Fp by simp [Fp]]
          simp only [pSwapEnergy_eq_ip, pIP_add_left, pIP_add_right, map_add]
          have hsym : pIP Fp (pLinAct (Equiv.swap i j) F1) =
              pIP F1 (pLinAct (Equiv.swap i j) Fp) := by
            rw [pIP_comm, pAdj_swap i j F1 Fp, pIP_comm]
          have hcross : pIP (pLinAct (Equiv.swap i j) F1) Fp = 0 := by
            unfold pIP
            have hact : ∀ π, pLinAct (Equiv.swap i j) F1 π =
                c1 * ∑ k : Fin N, (g k ∘ Equiv.swap i j) (π k) := fun π => by
              simp [pLinAct, F1]
            simp_rw [hact, mul_assoc, ← mul_sum]
            refine mul_eq_zero_of_right _ ?_
            simp_rw [sum_mul]; rw [sum_comm]
            refine sum_eq_zero fun k _ => ?_
            rw [show ∑ π : Equiv.Perm (Fin N), (g k ∘ Equiv.swap i j) (π k) * Fp π =
                ∑ a : Fin N, (g k ∘ Equiv.swap i j) a *
                  ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π k = a), Fp π by
              simp_rw [mul_sum, sum_filter]; rw [sum_comm]; simp]
            simp_rw [hFp_marg k, mul_zero, sum_const_zero]
          have hcross' : pIP F1 (pLinAct (Equiv.swap i j) Fp) = 0 := by
            rw [← pAdj_swap i j F1 Fp]; exact hcross
          rw [hFp_orth_F1, pIP_comm Fp F1, hFp_orth_F1, hsym, hcross']; ring
        unfold pTotalEnergy
        simp_rw [he_term, mul_add, sum_add_distrib]
      have hN_split : pIP F F = pIP F1 F1 + pIP Fp Fp := by
        rw [show F = F1 + Fp by simp [Fp], pIP_add_left, pIP_add_right, pIP_add_right,
            pIP_comm Fp F1, hFp_orth_F1]
        ring
      -- Bound `F1` energy by `stdGap N w * ‖F1‖^2`
      have hE_F1 : stdGap N w * pIP F1 F1 ≤ pTotalEnergy w F1 := by
        have hN1 : pIP F1 F1 = c1 ^ 2 * ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            ∑ k : Fin N, ∑ a : Fin N, (g k a) ^ 2 := by
          unfold pIP; simp_rw [F1, show ∀ a b : ℝ, c1 * a * (c1 * b) = c1 ^ 2 * (a * b) from
            fun _ _ => by ring, ← mul_sum]
          rw [hcorr g g hg_sum_a hg_sum_a hg_sum_k hg_sum_k]
          simp_rw [sq]; ring
        have hE1 : pTotalEnergy w F1 = c1 ^ 2 * ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            ∑ k : Fin N, graphEnergy w (g k) := by
          have he_ij : ∀ i j : Fin N, pSwapEnergy i j F1 =
              c1 ^ 2 * ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
              ∑ k : Fin N, (g k i - g k j) ^ 2 := by
            intro i j
            have hdiff : ∀ π : Equiv.Perm (Fin N),
                F1 π - F1 (Equiv.swap i j * π) =
                c1 * ∑ k : Fin N, (g k (π k) - g k (Equiv.swap i j (π k))) := fun π => by
              simp only [F1, ← mul_sub, ← sum_sub_distrib, Equiv.Perm.mul_apply]
            have hsq_eq : pSwapEnergy i j F1 =
                (1 / 2 : ℝ) * ∑ π, (F1 π - F1 (Equiv.swap i j * π)) ^ 2 := by
              have hsw : ∑ π, F1 (Equiv.swap i j * π) * (F1 (Equiv.swap i j * π) - F1 π) =
                  pSwapEnergy i j F1 := by
                unfold pSwapEnergy
                refine (sum_congr rfl fun π _ => ?_).trans
                  (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
                    (fun π => F1 π * (F1 π - F1 (Equiv.swap i j * π))))
                simp [← mul_assoc]
              have hsum : ∑ π, (F1 π - F1 (Equiv.swap i j * π)) ^ 2 =
                  pSwapEnergy i j F1 + ∑ π, F1 (Equiv.swap i j * π) * (F1 (Equiv.swap i j * π) - F1 π) := by
                unfold pSwapEnergy; rw [← sum_add_distrib]
                exact sum_congr rfl fun _ _ => by ring
              linarith
            let d (k a : Fin N) : ℝ := g k a - g k (Equiv.swap i j a)
            have hda : ∀ k, ∑ a, d k a = 0 := fun k => by
              dsimp [d]; rw [sum_sub_distrib, Equiv.sum_comp (Equiv.swap i j) (g k), sub_self]
            have hdk : ∀ a, ∑ k, d k a = 0 := fun a => by
              dsimp [d]; rw [sum_sub_distrib, hg_sum_k a, hg_sum_k (Equiv.swap i j a), sub_self]
            rw [hsq_eq]
            simp_rw [hdiff, mul_pow, ← mul_sum, sq]
            rw [hcorr d d hda hda hdk hdk]
            have hsum_d : ∀ k, ∑ a : Fin N, d k a * d k a =
                if i = j then 0 else 2 * (g k i - g k j) ^ 2 := by
              intro k
              by_cases hij : i = j
              · subst hij; simp [d]
              · rw [if_neg hij]
                have hsupp : ∀ a : Fin N, a ≠ i → a ≠ j → d k a = 0 := fun a h1 h2 => by
                  simp [d, Equiv.swap_apply_of_ne_of_ne h1 h2]
                rw [show ∑ a : Fin N, d k a * d k a = d k i * d k i + d k j * d k j by
                  rw [← add_sum_erase univ _ (mem_univ i),
                      ← add_sum_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
                  have hz : ∑ a ∈ (univ.erase i).erase j, d k a * d k a = 0 :=
                    sum_eq_zero fun a ha => by
                      rw [hsupp a (mem_erase.mp (mem_of_mem_erase ha)).1 (mem_erase.mp ha).1]; ring
                  rw [hz, add_zero]]
                simp [d, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
            by_cases hij : i = j
            · subst hij; simp [hsum_d]
            · simp_rw [hsum_d, if_neg hij, ← mul_sum]; ring
          unfold pTotalEnergy graphEnergy
          have hpull : ∀ i j : Fin N, w i j * pSwapEnergy i j F1 =
              c1 ^ 2 * ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
              (w i j * ∑ k : Fin N, (g k i - g k j) ^ 2) := fun i j => by rw [he_ij]; ring
          simp_rw [hpull, ← mul_sum]
          congr 1
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun k _ => by rw [sum_comm]
        rw [hN1, hE1]
        have hpref_nn : 0 ≤ c1 ^ 2 * ((N : ℝ) * (Nat.factorial (m - 1) : ℝ)) := by positivity
        have hsum_le : stdGap N w * ∑ k, ∑ a, (g k a) ^ 2 ≤ ∑ k, graphEnergy w (g k) := by
          rw [mul_sum]
          exact sum_le_sum fun k _ => stdGap_mul_norm_le w hw (hg_sum_a k)
        nlinarith
      -- Bound `Fp` energy via `weighted_octopus` + Kron reduction + IH on `m`!
      have hE_Fp : stdGap N w * pIP Fp Fp ≤ pTotalEnergy w Fp := by
        let v : Fin N := Fin.last m
        let x : Fin N → ℝ := fun u => if h : u = v then 0 else w u v
        have hxv : x v = 0 := by simp [x]
        have hx_nn : ∀ u, 0 ≤ x u := fun u => by
          dsimp [x]; split_ifs with h
          · exact le_rfl
          · exact hw u v (lt_of_le_of_ne (Fin.le_last u) h)
        let D : ℝ := ∑ u : Fin m, w u.castSucc v
        let w' : Fin m → Fin m → ℝ :=
          fun i j => w i.castSucc j.castSucc + if D = 0 then 0 else w i.castSucc v * w j.castSucc v / D
        have hw'_nn : ∀ i j, i < j → 0 ≤ w' i j := fun i j hij => by
          refine add_nonneg (hw _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)) ?_
          split_ifs with hD
          · exact le_rfl
          · exact div_nonneg
              (mul_nonneg (hw _ _ (Fin.castSucc_lt_last i)) (hw _ _ (Fin.castSucc_lt_last j)))
              (sum_nonneg fun u _ => hw _ _ (Fin.castSucc_lt_last u))
        have hoct : pTotalEnergy w' (fun _ => 0) = 0 := by unfold pTotalEnergy pSwapEnergy; simp
        -- Apply `weighted_octopus` to split off vertex `v`
        have hkron : (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
            w' i j * pSwapEnergy i.castSucc j.castSucc Fp) ≤ pTotalEnergy w Fp := by
          have hsplit_w : pTotalEnergy w Fp =
              (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                w i.castSucc j.castSucc * pSwapEnergy i.castSucc j.castSucc Fp) +
              ∑ u : Fin N, x u * pSwapEnergy v u Fp := by
            unfold pTotalEnergy
            rw [Fin.sum_univ_castSucc]
            have hlast : ∑ j ∈ univ.filter (fun j : Fin N => Fin.last m < j),
                w (Fin.last m) j * pSwapEnergy (Fin.last m) j Fp = 0 :=
              sum_eq_zero fun j hj => ((not_lt_of_ge (Fin.le_last j)) (mem_filter.mp hj).2).elim
            rw [hlast, add_zero]
            have hsp : ∀ i : Fin m,
                ∑ j ∈ univ.filter (fun j : Fin N => i.castSucc < j),
                  w i.castSucc j * pSwapEnergy i.castSucc j Fp =
                (∑ j ∈ univ.filter (fun j : Fin m => i < j),
                  w i.castSucc j.castSucc * pSwapEnergy i.castSucc j.castSucc Fp) +
                w i.castSucc v * pSwapEnergy v i.castSucc Fp := fun i => by
              rw [sum_filter, Fin.sum_univ_castSucc, if_pos (Fin.castSucc_lt_last i),
                pSwapEnergy_symm i.castSucc v]
              simp only [Fin.castSucc_lt_castSucc_iff, sum_filter, v]
            rw [sum_congr rfl fun i _ => hsp i, sum_add_distrib]
            congr 1
            rw [Fin.sum_univ_castSucc, show x (Fin.last m) = 0 by simp [x, v], zero_mul, add_zero]
            exact sum_congr rfl fun u _ => by simp [x, v, (Fin.castSucc_lt_last u).ne]
          rw [hsplit_w]
          have hD_eq : ∑ u : Fin N, x u = D := by
            rw [Fin.sum_univ_castSucc, show x (Fin.last m) = 0 by simp [x, v], add_zero]
            exact sum_congr rfl fun u _ => by simp [x, v, (Fin.castSucc_lt_last u).ne]
          have hstar_ge : (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
              (if D = 0 then 0 else w i.castSucc v * w j.castSucc v / D) *
                pSwapEnergy i.castSucc j.castSucc Fp) ≤
              ∑ u : Fin N, x u * pSwapEnergy v u Fp := by
            by_cases hD0 : D = 0
            · simp only [hD0, ↓reduceIte, zero_mul, sum_const_zero]
              exact sum_nonneg fun u _ => mul_nonneg (hx_nn u) (pSwapEnergy_nonneg v u Fp)
            · have hDpos : 0 < D := lt_of_le_of_ne (sum_nonneg fun u _ => hw _ _ (Fin.castSucc_lt_last u))
                (Ne.symm hD0)
              have hwo := weighted_octopus v x hxv hx_nn Fp
              rw [hD_eq] at hwo
              have hpair_eq : (1 / 2 : ℝ) * ∑ u₁ : Fin N, ∑ u₂ : Fin N,
                  (x u₁ * x u₂) * pSwapEnergy u₁ u₂ Fp =
                  ∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                    (w i.castSucc v * w j.castSucc v) * pSwapEnergy i.castSucc j.castSucc Fp := by
                rw [Fin.sum_univ_castSucc, show x (Fin.last m) = 0 by simp [x, v]]
                simp only [zero_mul, sum_const_zero, add_zero]
                have hinner : ∀ i : Fin m,
                    (∑ u₂ : Fin N, (x i.castSucc * x u₂) * pSwapEnergy i.castSucc u₂ Fp) =
                    ∑ j : Fin m, (w i.castSucc v * w j.castSucc v) *
                      pSwapEnergy i.castSucc j.castSucc Fp := fun i => by
                  rw [Fin.sum_univ_castSucc, show x (Fin.last m) = 0 by simp [x, v],
                    mul_zero, zero_mul, add_zero]
                  exact sum_congr rfl fun j _ => by
                    simp [x, v, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last j).ne]
                rw [sum_congr rfl fun i _ => hinner i]
                have htri : ∀ i j : Fin m,
                    (w i.castSucc v * w j.castSucc v) * pSwapEnergy i.castSucc j.castSucc Fp =
                    (if i < j then (w i.castSucc v * w j.castSucc v) * pSwapEnergy i.castSucc j.castSucc Fp else 0) +
                    (if j < i then (w i.castSucc v * w j.castSucc v) * pSwapEnergy i.castSucc j.castSucc Fp else 0) := by
                  intro i j; rcases lt_trichotomy i j with h | rfl | h
                  · simp [h, lt_asymm h]
                  · simp [pSwapEnergy_self]
                  · simp [h, lt_asymm h]
                rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => htri i j]
                simp_rw [sum_add_distrib]
                have hsym : (∑ i : Fin m, ∑ j : Fin m,
                      if j < i then (w i.castSucc v * w j.castSucc v) *
                        pSwapEnergy i.castSucc j.castSucc Fp else 0) =
                    ∑ i : Fin m, ∑ j : Fin m,
                      if i < j then (w i.castSucc v * w j.castSucc v) *
                        pSwapEnergy i.castSucc j.castSucc Fp else 0 := by
                  rw [sum_comm]
                  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
                    by_cases h : i < j
                    · simp [h, pSwapEnergy_symm j.castSucc i.castSucc, mul_comm]
                    · simp [h]
                simp_rw [sum_filter] at *; linarith
              rw [hpair_eq] at hwo
              have hdiv : (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                  (w i.castSucc v * w j.castSucc v / D) * pSwapEnergy i.castSucc j.castSucc Fp) =
                  (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                    (w i.castSucc v * w j.castSucc v) * pSwapEnergy i.castSucc j.castSucc Fp) / D := by
                simp_rw [div_mul_eq_mul_div, sum_div]
              simp only [hD0, ↓reduceIte, hdiv]
              exact (div_le_iff₀' hDpos).mpr hwo
          have hadd : (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
              w' i j * pSwapEnergy i.castSucc j.castSucc Fp) =
              (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                w i.castSucc j.castSucc * pSwapEnergy i.castSucc j.castSucc Fp) +
              (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                (if D = 0 then 0 else w i.castSucc v * w j.castSucc v / D) *
                  pSwapEnergy i.castSucc j.castSucc Fp) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun i _ => by
              rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by dsimp [w']; ring
          linarith
        -- Split `Fp` by `c = π.symm v` (which card sits at vertex `v`)!
        let liftPerm (c : Fin N) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin N) :=
          { toFun := fun x => if hx : x = c then v
              else (σ (Fin.exists_succAbove_eq hx).choose).castSucc
            invFun := fun y => if hy : y = v then c
              else Fin.succAbove c (σ.symm (Fin.exists_succAbove_eq hy).choose)
            left_inv := fun x => by
              by_cases hx : x = c
              · subst hx; simp
              · simp only [hx, ↓reduceDIte]
                have hne : (σ (Fin.exists_succAbove_eq hx).choose).castSucc ≠ v :=
                  (Fin.castSucc_lt_last _).ne
                simp only [hne, ↓reduceDIte]
                rw [show (Fin.exists_succAbove_eq hne).choose = σ (Fin.exists_succAbove_eq hx).choose from
                  Fin.succAbove_right_injective (p := v) (by
                    rw [(Fin.exists_succAbove_eq hne).choose_spec]; exact (congrFun Fin.succAbove_last _).symm)]
                rw [Equiv.symm_apply_apply]
                exact (Fin.exists_succAbove_eq hx).choose_spec
            right_inv := fun y => by
              by_cases hy : y = v
              · subst hy; simp
              · simp only [hy, ↓reduceDIte]
                have hne : c.succAbove (σ.symm (Fin.exists_succAbove_eq hy).choose) ≠ c :=
                  Fin.succAbove_ne c _
                simp only [hne, ↓reduceDIte]
                have hs := Fin.succAbove_right_injective (p := c)
                  (Fin.exists_succAbove_eq hne).choose_spec
                rw [hs, Equiv.apply_symm_apply, ← Fin.succAbove_last]
                exact (Fin.exists_succAbove_eq hy).choose_spec }
        have hlift_v : ∀ c σ, liftPerm c σ c = v := fun _ _ => by simp [liftPerm]
        have hlift_swap : ∀ (c : Fin N) (i j : Fin m) (σ : Equiv.Perm (Fin m)),
            Equiv.swap i.castSucc j.castSucc * liftPerm c σ =
            liftPerm c (Equiv.swap i j * σ) := by
          intro c i j σ; apply Equiv.ext; intro x
          by_cases hx : x = c
          · subst x
            change (Equiv.swap i.castSucc j.castSucc) ((liftPerm c σ) c) = (liftPerm c (Equiv.swap i j * σ)) c
            rw [hlift_v, hlift_v, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne.symm
              (Fin.castSucc_lt_last j).ne.symm]
          · change (Equiv.swap i.castSucc j.castSucc)
                (if h : x = c then v else (σ (Fin.exists_succAbove_eq h).choose).castSucc) =
              if h : x = c then v else ((Equiv.swap i j * σ) (Fin.exists_succAbove_eq h).choose).castSucc
            simp only [hx, ↓reduceDIte, Equiv.Perm.mul_apply]
            by_cases hi : σ (Fin.exists_succAbove_eq hx).choose = i
            · rw [hi, Equiv.swap_apply_left, Equiv.swap_apply_left]
            · by_cases hj : σ (Fin.exists_succAbove_eq hx).choose = j
              · rw [hj, Equiv.swap_apply_right, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne (mt Fin.castSucc_inj.mp hi) (mt Fin.castSucc_inj.mp hj),
                    Equiv.swap_apply_of_ne_of_ne hi hj]
        have hsum_split : ∀ (H : Equiv.Perm (Fin N) → ℝ),
            ∑ π : Equiv.Perm (Fin N), H π =
            ∑ c : Fin N, ∑ σ : Equiv.Perm (Fin m), H (liftPerm c σ) := by
          intro H
          rw [show (∑ c : Fin N, ∑ σ : Equiv.Perm (Fin m), H (liftPerm c σ)) =
              ∑ p : Fin N × Equiv.Perm (Fin m), H (liftPerm p.1 p.2) by
            convert (Fintype.sum_prod_type (fun p : Fin N × Equiv.Perm (Fin m) => H (liftPerm p.1 p.2))).symm]
          let e : Fin N × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin N) :=
            { toFun := fun ⟨c, σ⟩ => liftPerm c σ
              invFun := fun π => ⟨π.symm v,
                have hne1 : ∀ u : Fin m, π ((π.symm v).succAbove u) ≠ v := fun u h =>
                  Fin.succAbove_ne (π.symm v) u (π.injective (by simp [h]))
                have hne2 : ∀ u : Fin m, π.symm (u.castSucc) ≠ π.symm v := fun u h =>
                  (Fin.castSucc_lt_last u).ne (π.symm.injective h)
                { toFun := fun u => (Fin.exists_succAbove_eq (hne1 u)).choose
                  invFun := fun u => (Fin.exists_succAbove_eq (hne2 u)).choose
                  left_inv := fun u => Fin.succAbove_right_injective (p := π.symm v) (by
                    rw [(Fin.exists_succAbove_eq (hne2 _)).choose_spec,
                        ← congrFun Fin.succAbove_last _, (Fin.exists_succAbove_eq (hne1 u)).choose_spec,
                        Equiv.symm_apply_apply])
                  right_inv := fun u => Fin.succAbove_right_injective (p := v) (by
                    rw [(Fin.exists_succAbove_eq (hne1 _)).choose_spec,
                        (Fin.exists_succAbove_eq (hne2 u)).choose_spec, Equiv.apply_symm_apply]
                    exact (congrFun Fin.succAbove_last _).symm) }⟩
              left_inv := fun ⟨c, σ⟩ => by
                apply Prod.ext
                · have := hlift_v c σ
                  exact (Equiv.symm_apply_eq _).mpr this.symm
                · apply Equiv.ext; intro u
                  have hc : (liftPerm c σ).symm v = c := (Equiv.symm_apply_eq _).mpr (hlift_v c σ).symm
                  apply Fin.succAbove_right_injective (p := v)
                  dsimp only
                  have hne1' : (liftPerm c σ) (((liftPerm c σ).symm v).succAbove u) ≠ v := fun h =>
                    Fin.succAbove_ne ((liftPerm c σ).symm v) u ((liftPerm c σ).injective (by simp [h]))
                  change v.succAbove (Fin.exists_succAbove_eq hne1').choose = v.succAbove (σ u)
                  rw [(Fin.exists_succAbove_eq hne1').choose_spec]
                  have harg : ((liftPerm c σ).symm v).succAbove u = c.succAbove u :=
                    congrArg (fun p => p.succAbove u) hc
                  rw [harg]
                  change (if h : c.succAbove u = c then v else
                    (σ (Fin.exists_succAbove_eq h).choose).castSucc) = v.succAbove (σ u)
                  have hne : c.succAbove u ≠ c := Fin.succAbove_ne c u
                  rw [dif_neg hne,
                      Fin.succAbove_right_injective (p := c) (Fin.exists_succAbove_eq hne).choose_spec,
                      ← congrFun Fin.succAbove_last _]
              right_inv := fun π => by
                apply Equiv.ext; intro x
                by_cases hx : x = π.symm v
                · subst x; change (liftPerm (π.symm v) _) (π.symm v) = π (π.symm v)
                  rw [hlift_v, Equiv.apply_symm_apply]
                · have hne_v : ∀ u : Fin m, π ((π.symm v).succAbove u) ≠ v := fun u h =>
                    Fin.succAbove_ne (π.symm v) u (π.injective (by simp [h]))
                  change (if h : x = π.symm v then v else
                    ((Fin.exists_succAbove_eq (hne_v (Fin.exists_succAbove_eq h).choose)).choose).castSucc) = π x
                  rw [dif_neg hx, ← congrFun Fin.succAbove_last _,
                      (Fin.exists_succAbove_eq (hne_v _)).choose_spec,
                      (Fin.exists_succAbove_eq hx).choose_spec] }
          exact (Equiv.sum_comp e H).symm
        let Fc (c : Fin N) : PVec m := fun σ => Fp (liftPerm c σ)
        have hFc_sum : ∀ c : Fin N, ∑ σ : Equiv.Perm (Fin m), Fc c σ = 0 := by
          intro c
          rw [← hFp_marg c v]
          refine sum_bij (fun σ _ => liftPerm c σ)
            (fun σ _ => mem_filter.mpr ⟨mem_univ _, hlift_v c σ⟩)
            (fun σ₁ _ σ₂ _ h => by
              apply Equiv.ext; intro u
              have := congrArg (fun p : Equiv.Perm (Fin N) => p (c.succAbove u)) h
              have hne : c.succAbove u ≠ c := Fin.succAbove_ne c u
              simp only [liftPerm, Equiv.coe_fn_mk, hne, ↓reduceDIte] at this
              have hs := Fin.succAbove_right_injective (p := c)
                (Fin.exists_succAbove_eq hne).choose_spec
              rw [hs] at this
              exact Fin.castSucc_inj.mp this)
            (fun π hπ => by
              have hπv := (mem_filter.mp hπ).2
              have hne1 : ∀ u : Fin m, π (c.succAbove u) ≠ v := fun u h =>
                Fin.succAbove_ne c u (π.injective (h.trans hπv.symm))
              have hne2 : ∀ u : Fin m, π.symm u.castSucc ≠ c := fun u h =>
                (Fin.castSucc_lt_last u).ne (by
                  have h' := congrArg π h; rw [Equiv.apply_symm_apply, hπv] at h'; exact h')
              let σ : Equiv.Perm (Fin m) :=
                { toFun := fun u => (Fin.exists_succAbove_eq (hne1 u)).choose
                  invFun := fun u => (Fin.exists_succAbove_eq (hne2 u)).choose
                  left_inv := fun u => Fin.succAbove_right_injective (p := c) (by
                    rw [(Fin.exists_succAbove_eq (hne2 _)).choose_spec]
                    rw [← congrFun Fin.succAbove_last _, (Fin.exists_succAbove_eq (hne1 u)).choose_spec,
                        Equiv.symm_apply_apply])
                  right_inv := fun u => Fin.succAbove_right_injective (p := v) (by
                    rw [(Fin.exists_succAbove_eq (hne1 _)).choose_spec,
                        (Fin.exists_succAbove_eq (hne2 u)).choose_spec, Equiv.apply_symm_apply]
                    exact (congrFun Fin.succAbove_last _).symm) }
              refine ⟨σ, mem_univ _, ?_⟩
              apply Equiv.ext; intro x
              by_cases hx : x = c
              · subst x; change (liftPerm c σ) c = π c; rw [hlift_v, hπv]
              · change (if h : x = c then v else (σ (Fin.exists_succAbove_eq h).choose).castSucc) = π x
                simp only [hx, ↓reduceDIte]
                rw [← congrFun Fin.succAbove_last _]
                change v.succAbove (Fin.exists_succAbove_eq (hne1 (Fin.exists_succAbove_eq hx).choose)).choose = π x
                rw [(Fin.exists_succAbove_eq (hne1 _)).choose_spec,
                    (Fin.exists_succAbove_eq hx).choose_spec])
            (fun _ _ => rfl)
        have hnorm_Fp : pIP Fp Fp = ∑ c : Fin N, pIP (Fc c) (Fc c) := hsum_split (fun π => Fp π * Fp π)
        have hE_Fp_split : (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
            w' i j * pSwapEnergy i.castSucc j.castSucc Fp) =
            ∑ c : Fin N, pTotalEnergy w' (Fc c) := by
          unfold pTotalEnergy pSwapEnergy
          dsimp only [Fc]
          calc (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                  w' i j * ∑ π : Equiv.Perm (Fin (m + 1)),
                    Fp π * (Fp π - Fp (Equiv.swap i.castSucc j.castSucc * π)))
              = ∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                  ∑ c : Fin N, w' i j * ∑ σ : Equiv.Perm (Fin m),
                    Fp (liftPerm c σ) * (Fp (liftPerm c σ) - Fp (liftPerm c (Equiv.swap i j * σ))) := by
                refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
                have hsp := hsum_split (fun π => Fp π * (Fp π - Fp (Equiv.swap i.castSucc j.castSucc * π)))
                rw [show (∑ π : Equiv.Perm (Fin (m + 1)),
                    Fp π * (Fp π - Fp (Equiv.swap i.castSucc j.castSucc * π))) =
                    ∑ c : Fin N, ∑ σ : Equiv.Perm (Fin m),
                      Fp (liftPerm c σ) * (Fp (liftPerm c σ) - Fp (Equiv.swap i.castSucc j.castSucc * liftPerm c σ))
                  from hsp, mul_sum]
                refine sum_congr rfl fun c _ => ?_; congr 1
                refine sum_congr rfl fun σ _ => ?_; rw [hlift_swap]
            _ = ∑ c : Fin N, ∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
                  w' i j * ∑ σ : Equiv.Perm (Fin m),
                    Fp (liftPerm c σ) * (Fp (liftPerm c σ) - Fp (liftPerm c (Equiv.swap i j * σ))) := by
                refine (sum_congr rfl fun _ _ => sum_comm).trans ?_; rw [sum_comm]
        have hIH : stdGap m w' * pIP Fp Fp ≤
            ∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
              w' i j * pSwapEnergy i.castSucc j.castSucc Fp := by
          rw [hnorm_Fp, hE_Fp_split, mul_sum]
          exact sum_le_sum fun c _ => ih hm w' hw'_nn (Fc c) (hFc_sum c)
        have hhe : stdGap N w ≤ stdGap m w' := harmonic_ext hm w hw
        exact (mul_le_mul_of_nonneg_right hhe (pIP_self_nonneg Fp)).trans (hIH.trans hkron)
      rw [hN_split, hE_split, mul_add]
      exact add_le_add hE_F1 hE_Fp

-- Embedding `specht τ` into `PVec n` preserving energy and showing zero sum for `τ ≠ (n)`
private lemma aldous_case {n : ℕ} {σ τ : Rows n} (hσ : isPartition σ) (hτ : isPartition τ)
    (hσ_std : ∃ i : Fin n, i.val = 0 ∧ σ i = n - 1)
    (hσ_nt : ∃ i : Fin n, 0 < i.val ∧ 0 < σ i)
    (hτ_nt : ∃ i : Fin n, 0 < i.val ∧ 0 < τ i)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j) :
    minEigenvalue σ w ≤ minEigenvalue τ w := by
  have hn : 2 ≤ n := by
    obtain ⟨i, hi, _⟩ := hσ_nt; omega
  have hσ0 : σ ⟨0, by omega⟩ = n - 1 := by
    obtain ⟨i, hi, h⟩ := hσ_std
    rw [show (⟨0, by omega⟩ : Fin n) = i from Fin.ext hi.symm, h]
  have hσ1 : σ ⟨1, by omega⟩ = 1 := by
    have hrest : ∑ i ∈ univ.erase ⟨0, by omega⟩, σ i = 1 := by
      have := add_sum_erase univ σ (mem_univ ⟨0, by omega⟩)
      rw [hσ.2, hσ0] at this; omega
    have hle1 : σ ⟨1, by omega⟩ ≤ 1 := by
      calc σ ⟨1, by omega⟩
          ≤ ∑ i ∈ univ.erase ⟨0, by omega⟩, σ i :=
            single_le_sum (fun _ _ => Nat.zero_le _)
              (mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, mem_univ _⟩)
        _ = 1 := hrest
    obtain ⟨i, hi, hpos⟩ := hσ_nt
    have hge1 : 1 ≤ σ ⟨1, by omega⟩ := le_trans hpos (hσ.1 (show (⟨1, by omega⟩ : Fin n) ≤ i by
      exact Fin.le_def.mpr hi))
    omega
  have hσ_ge2 : ∀ i : Fin n, 2 ≤ i.val → σ i = 0 := by
    intro i hi
    have hrest : σ ⟨1, by omega⟩ + ∑ j ∈ (univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, σ j = 1 := by
      have h1 := add_sum_erase univ σ (mem_univ ⟨0, by omega⟩)
      have h2 := add_sum_erase (univ.erase ⟨0, by omega⟩) σ
        (mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; exact absurd this (by simp), mem_univ (⟨1, by omega⟩ : Fin n)⟩)
      rw [hσ.2, hσ0] at h1; rw [hσ1] at h2; omega
    have h0 : ∑ j ∈ (univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, σ j = 0 := by omega
    have hmem : i ∈ (univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ :=
      mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, mem_univ _⟩⟩
    exact le_antisymm (h0 ▸ single_le_sum (fun _ _ => Nat.zero_le _) hmem) (Nat.zero_le _)
  -- Step 1: `minEigenvalue σ w ≤ stdGap n w` (exact equality holds; we only need `≤`!)
  have hσ_le : minEigenvalue σ w ≤ stdGap n w := by
    refine le_csInf (stdSet_nonempty hn w) ?_
    rintro _ ⟨g, hgsum, hgne, rfl⟩
    let tabOf (a : Fin n) : Tabloid n := fun i => if i = a then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let x : Tabloid n → ℝ := fun tab =>
      ∑ a : Fin n, if tab = tabOf a then g a else 0
    have htab_inj : Function.Injective tabOf := by
      intro a b hab
      have := congrFun hab a
      simp only [tabOf, ↓reduceIte] at this
      by_contra hne
      rw [if_neg hne] at this
      exact absurd (congrArg Fin.val this) (by simp)
    have hx_eval : ∀ a : Fin n, x (tabOf a) = g a := fun a => by
      dsimp [x]
      rw [sum_eq_single a]
      · simp
      · intro b _ hne; rw [if_neg]; exact fun h => hne (htab_inj h.symm)
      · intro h; exact (h (mem_univ _)).elim
    have hx_ne : x ≠ 0 := fun hz => hgne (funext fun a => by rw [← hx_eval a, hz]; rfl)
    have hx_mem : x ∈ specht σ := by
      -- Build tableau `T_ab` with `a` at `(1, 0)` and `b` at `(0, 0)`: `polytabloid T_ab = δ_{tabOf a} - δ_{tabOf b}`!
      have hdiff_mem : ∀ a b : Fin n, a ≠ b →
          (fun tab : Tabloid n => (if tab = tabOf a then (1 : ℝ) else 0) -
            (if tab = tabOf b then 1 else 0)) ∈ specht σ := by
        intro a b hab
        have hbox0 : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ {p : Fin n × Fin n | p.2.val < σ p.1} := by
          change 0 < σ ⟨0, by omega⟩; omega
        have hbox1 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ {p : Fin n × Fin n | p.2.val < σ p.1} := by
          change 0 < σ ⟨1, by omega⟩; omega
        let b0 : Boxes σ := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), hbox0⟩
        let b1 : Boxes σ := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), hbox1⟩
        have hb01 : b0 ≠ b1 := fun h => by
          have := congrArg (fun z : Boxes σ => z.val.1.val) h; dsimp [b0, b1] at this; omega
        have bound (i : Fin n) : σ i ≤ n := hσ.2 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        let e0 : Boxes σ ≃ (Σ i : Fin n, Fin (σ i)) :=
          { toFun := fun z => ⟨z.val.1, ⟨z.val.2.val, z.property⟩⟩
            invFun := fun z => ⟨(z.1, ⟨z.2.val, lt_of_lt_of_le z.2.isLt (bound _)⟩), z.2.isLt⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let T0 : Boxes σ ≃ Fin n := e0.trans (Fintype.equivFinOfCardEq
          (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hσ.2))
        let p1 := Equiv.swap (T0 b0) b
        let p2 := Equiv.swap (p1 (T0 b1)) a
        let T : Boxes σ ≃ Fin n := (T0.trans p1).trans p2
        have hTb : T b0 = b := by
          change p2 (p1 (T0 b0)) = b
          have hba : b ≠ p1 (T0 b1) := fun h => hb01 (T0.injective (p1.injective (by simpa [p1] using h)))
          simp [p2, p1, Equiv.swap_apply_of_ne_of_ne hba hab.symm]
        have hTa : T b1 = a := by simp [T, p2]
        have hcol0 : ∀ i : Fin n, (T.symm i).val.2 = ⟨0, by omega⟩ ↔ i = a ∨ i = b := by
          intro i
          constructor
          · intro hc
            have hr : (T.symm i).val.1.val ≤ 1 := by
              by_contra hgt; push Not at hgt
              have hlt := (T.symm i).property
              rw [hσ_ge2 _ (by omega)] at hlt; omega
            have hval : T.symm i = b0 ∨ T.symm i = b1 := by
              by_cases h0 : (T.symm i).val.1.val = 0
              · left; apply Subtype.ext; apply Prod.ext (Fin.ext h0) hc
              · right; apply Subtype.ext; apply Prod.ext (Fin.ext (show (T.symm i).val.1.val = 1 by omega)) hc
            rcases hval with h | h
            · right; rw [← hTb, ← h, Equiv.apply_symm_apply]
            · left; rw [← hTa, ← h, Equiv.apply_symm_apply]
          · rintro (rfl | rfl)
            · rw [← hTa, Equiv.symm_apply_apply]
            · rw [← hTb, Equiv.symm_apply_apply]
        have hC_eq : (univ.filter fun g : Equiv.Perm (Fin n) =>
            ∀ i, (T.symm (g i)).val.2 = (T.symm i).val.2) = {1, Equiv.swap a b} := by
          ext g; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · intro hg
            have hfix : ∀ i, i ≠ a → i ≠ b → g i = i := by
              intro i hia hib
              have hcn : (T.symm i).val.2 ≠ ⟨0, by omega⟩ := fun hc =>
                (hcol0 i).mp hc |>.elim hia hib
              have hcg : (T.symm (g i)).val.2 = (T.symm i).val.2 := hg i
              have hr : (T.symm (g i)).val.1 = (T.symm i).val.1 := by
                have hlt1 := (T.symm (g i)).property
                have hlt2 := (T.symm i).property
                have hcpos : 1 ≤ (T.symm i).val.2.val :=
                  Nat.pos_of_ne_zero (fun h => hcn (Fin.ext h))
                have hr1 : (T.symm (g i)).val.1.val = 0 := by
                  by_contra h0
                  by_cases h1 : (T.symm (g i)).val.1.val = 1
                  · have : σ (T.symm (g i)).val.1 = 1 := by
                      rw [show (T.symm (g i)).val.1 = ⟨1, by omega⟩ from Fin.ext h1, hσ1]
                    rw [this, hcg] at hlt1; omega
                  · rw [hσ_ge2 _ (by omega)] at hlt1; omega
                have hr2 : (T.symm i).val.1.val = 0 := by
                  by_contra h0
                  by_cases h1 : (T.symm i).val.1.val = 1
                  · have : σ (T.symm i).val.1 = 1 := by
                      rw [show (T.symm i).val.1 = ⟨1, by omega⟩ from Fin.ext h1, hσ1]
                    rw [this] at hlt2; omega
                  · rw [hσ_ge2 _ (by omega)] at hlt2; omega
                exact Fin.ext (hr1.trans hr2.symm)
              exact T.symm.injective (Subtype.ext (Prod.ext hr hcg))
            have hga : g a = a ∨ g a = b := (hcol0 (g a)).mp ((hg a).trans ((hcol0 a).mpr (Or.inl rfl)))
            rcases hga with h | h
            · left; ext x
              by_cases hxa : x = a
              · subst hxa; simp [h]
              · by_cases hxb : x = b
                · rw [hxb]
                  have hgb : g b = a ∨ g b = b :=
                    (hcol0 (g b)).mp ((hg b).trans ((hcol0 b).mpr (Or.inr rfl)))
                  rcases hgb with h2 | h2
                  · exact (hab (g.injective (h.trans h2.symm))).elim
                  · simp [h2]
                · simp [hfix x hxa hxb]
            · right; ext x
              by_cases hxa : x = a
              · subst hxa; simp [h]
              · by_cases hxb : x = b
                · rw [hxb]
                  have hgb : g b = a ∨ g b = b :=
                    (hcol0 (g b)).mp ((hg b).trans ((hcol0 b).mpr (Or.inr rfl)))
                  rcases hgb with h2 | h2
                  · simp [h2]
                  · exact (hab (g.injective (h.trans h2.symm))).elim
                · simp [hfix x hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          · rintro (rfl | rfl) i
            · rfl
            · by_cases hia : i = a
              · rw [hia]; simp [Equiv.swap_apply_left, (hcol0 a).mpr (Or.inl rfl), (hcol0 b).mpr (Or.inr rfl)]
              · by_cases hib : i = b
                · rw [hib]; simp [Equiv.swap_apply_right, (hcol0 a).mpr (Or.inl rfl), (hcol0 b).mpr (Or.inr rfl)]
                · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
        have hrow_eq : (fun i : Fin n => (T.symm i).val.1) = tabOf a := by
          funext i
          by_cases hia : i = a
          · subst hia; simp [tabOf, ← hTa, Equiv.symm_apply_apply]; rfl
          · simp only [tabOf, if_neg hia]
            by_contra h0
            have h0' : (T.symm i).val.1.val ≠ 0 := fun h => h0 (Fin.ext h)
            have h1 : (T.symm i).val.1.val = 1 := by
              by_contra h1'
              have := (T.symm i).property
              rw [hσ_ge2 _ (by omega)] at this; omega
            have hcol : (T.symm i).val.2.val = 0 := by
              have hlt := (T.symm i).property
              rw [show (T.symm i).val.1 = ⟨1, by omega⟩ from Fin.ext h1, hσ1] at hlt; omega
            have heq : T.symm i = b1 := Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext hcol))
            exact hia (by rw [← hTa, ← heq, Equiv.apply_symm_apply])
        have hpoly : polytabloid T = fun tab : Tabloid n =>
            (if tab = tabOf a then (1 : ℝ) else 0) - (if tab = tabOf b then 1 else 0) := by
          funext tab
          change (∑ g ∈ univ.filter (fun g : Equiv.Perm (Fin n) =>
              ∀ i, (T.symm (g i)).val.2 = (T.symm i).val.2),
            if tab = (fun i => (T.symm (g.symm i)).val.1)
            then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0) = _
          rw [hC_eq, sum_pair (by intro h; have := congrArg (fun p : Equiv.Perm (Fin n) => p a) h; simp [hab] at this)]
          simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
            Equiv.Perm.sign_swap hab, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
            Equiv.symm_swap]
          have hrow_a : (fun i => (T.symm i).val.1) = tabOf a := hrow_eq
          have hrow_b : (fun i => (T.symm (Equiv.swap a b i)).val.1) = tabOf b := by
            funext i
            rw [congrFun hrow_a (Equiv.swap a b i)]
            by_cases hia : i = a
            · subst hia; simp [tabOf, hab, hab.symm]
            · by_cases hib : i = b
              · subst hib; simp [tabOf]
              · simp [tabOf, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
          rw [show (fun i => (T.symm ((1 : Equiv.Perm (Fin n)).symm i)).val.1) = tabOf a from hrow_a,
              hrow_b]
          split_ifs <;> ring
        have hmem : polytabloid T ∈ specht σ := Submodule.subset_span ⟨T, rfl⟩
        rw [hpoly] at hmem
        exact hmem
      have hx_eq : x = ∑ a ∈ univ.erase ⟨0, by omega⟩, g a •
          (fun tab : Tabloid n => (if tab = tabOf a then (1 : ℝ) else 0) -
            (if tab = tabOf ⟨0, by omega⟩ then 1 else 0)) := by
        funext tab
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
          mul_ite, mul_one, mul_zero]
        dsimp [x]
        rw [← add_sum_erase univ _ (mem_univ ⟨0, by omega⟩)]
        have h0 : g ⟨0, by omega⟩ = -∑ a ∈ univ.erase ⟨0, by omega⟩, g a := by
          have := add_sum_erase univ g (mem_univ ⟨0, by omega⟩)
          linarith
        rw [h0]; by_cases ht : tab = tabOf ⟨0, by omega⟩ <;> simp [ht]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
        (hdiff_mem a ⟨0, by omega⟩ (mem_erase.mp ha).1)
    have hnorm : ∑ tab : Tabloid n, (x tab) ^ 2 = ∑ a : Fin n, (g a) ^ 2 := by
      have hsupp : ∀ tab : Tabloid n, (¬ ∃ a, tab = tabOf a) → x tab = 0 := fun tab h =>
        sum_eq_zero fun a _ => if_neg fun he => h ⟨a, he⟩
      rw [← sum_subset (subset_univ (univ.image tabOf))]
      · rw [sum_image fun a _ b _ h => htab_inj h]
        exact sum_congr rfl fun a _ => by rw [hx_eval]
      · intro tab _ hnot
        rw [hsupp tab (fun ⟨a, ha⟩ => hnot (mem_image.mpr ⟨a, mem_univ a, ha.symm⟩))]; ring
    have hener : energy w x = graphEnergy w g := by
      unfold energy graphEnergy
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      congr 1
      rw [tab_swap_energy_eq]
      have hsupp : ∀ tab : Tabloid n, (¬ ∃ a, tab = tabOf a) →
          x tab - x (tab ∘ Equiv.swap i j) = 0 := fun tab h => by
        have h1 : x tab = 0 := sum_eq_zero fun a _ => if_neg fun he => h ⟨a, he⟩
        have h2 : x (tab ∘ Equiv.swap i j) = 0 := sum_eq_zero fun a _ =>
          if_neg fun he => h ⟨Equiv.swap i j a, by
            funext k; have := congrFun he (Equiv.swap i j k)
            simpa [tabOf, Equiv.swap_apply_eq_iff] using this⟩
        rw [h1, h2, sub_self]
      rw [← sum_subset (subset_univ (univ.image tabOf))]
      · rw [sum_image fun a _ b _ h => htab_inj h]
        have hsw_tab : ∀ a : Fin n, tabOf a ∘ Equiv.swap i j = tabOf (Equiv.swap i j a) := by
          intro a; funext k; simp only [Function.comp_apply, tabOf]
          by_cases hk : Equiv.swap i j k = a
          · rw [if_pos hk, if_pos (by rw [← hk]; simp)]
          · rw [if_neg hk, if_neg (by intro h; exact hk (by rw [h]; simp))]
        simp_rw [hsw_tab, hx_eval]
        by_cases hij : i = j
        · subst hij; simp
        · rw [← add_sum_erase univ _ (mem_univ i),
              ← add_sum_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
          have hz : ∑ a ∈ (univ.erase i).erase j, (g a - g (Equiv.swap i j a)) ^ 2 = 0 :=
            sum_eq_zero fun a ha => by
              rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_of_mem_erase ha)).1
                (mem_erase.mp ha).1, sub_self]; ring
          rw [hz, add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
      · intro tab _ hnot
        rw [hsupp tab (fun ⟨a, ha⟩ => hnot (mem_image.mpr ⟨a, mem_univ a, ha.symm⟩))]; ring
    calc minEigenvalue σ w
        ≤ energy w x / ∑ tab, (x tab) ^ 2 := minEigenvalue_le_of_mem w hw hx_mem hx_ne
      _ = graphEnergy w g / ∑ a, (g a) ^ 2 := by rw [hener, hnorm]
  -- Step 2: `stdGap n w ≤ minEigenvalue τ w` via `clr_theorem` and `Tabloid → Perm` embedding
  have hτ_ge : stdGap n w ≤ minEigenvalue τ w := by
    refine le_minEigenvalue_of_forall hτ w _ fun x hx => ?_
    have bound (i : Fin n) : τ i ≤ n := hτ.2 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    let b0 : Boxes τ ≃ (Σ i : Fin n, Fin (τ i)) :=
      { toFun := fun z => ⟨z.val.1, ⟨z.val.2.val, z.property⟩⟩
        invFun := fun z => ⟨(z.1, ⟨z.2.val, lt_of_lt_of_le z.2.isLt (bound _)⟩), z.2.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let T0 : Boxes τ ≃ Fin n := b0.trans (Fintype.equivFinOfCardEq
      (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hτ.2))
    let row0 : Tabloid n := fun k => (T0.symm k).val.1
    let F : PVec n := fun π => x (fun k => row0 (π.symm k))
    -- For every polytabloid `T`, `∑_tab polytabloid T tab = 0` since column 0 has ≥ 2 elements!
    have hx_sum : ∑ tab : Tabloid n, x tab = 0 := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨T, rfl⟩ := hy
        obtain ⟨i0, hi0, hpos⟩ := hτ_nt
        have h0 : 0 < τ ⟨0, by omega⟩ := lt_of_lt_of_le hpos (hτ.1 (Fin.le_def.mpr (Nat.zero_le _)))
        let a := T ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), h0⟩
        let b := T ⟨(i0, ⟨0, by omega⟩), hpos⟩
        have hab : a ≠ b := fun h => by
          have := congrArg (fun z : Boxes τ => z.val.1.val) (T.injective h)
          dsimp at this; omega
        let C := univ.filter fun g : Equiv.Perm (Fin n) =>
          ∀ k, (T.symm (g k)).val.2 = (T.symm k).val.2
        have hswap_C : Equiv.swap a b ∈ C := mem_filter.mpr ⟨mem_univ _, fun k => by
          by_cases hka : k = a
          · subst hka; simp [a, b]
          · by_cases hkb : k = b
            · subst hkb; simp [a, b]
            · simp [Equiv.swap_apply_of_ne_of_ne hka hkb]⟩
        have hsum_poly : ∑ tab : Tabloid n, polytabloid T tab =
            ∑ g ∈ C, (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) := by
          unfold polytabloid; rw [sum_comm]
          exact sum_congr rfl fun g _ => by simp
        rw [hsum_poly]
        have hneg : ∑ g ∈ C, (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) =
            -(∑ g ∈ C, (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)) := by
          rw [← sum_neg_distrib]
          refine sum_bij (fun g _ => Equiv.swap a b * g) ?_ ?_ ?_ ?_
          · intro g hg
            exact mem_filter.mpr ⟨mem_univ _, fun k =>
              ((mem_filter.mp hswap_C).2 (g k)).trans ((mem_filter.mp hg).2 k)⟩
          · intro _ _ _ _ h; exact mul_left_cancel h
          · intro g hg
            refine ⟨Equiv.swap a b * g, mem_filter.mpr ⟨mem_univ _, fun k =>
              ((mem_filter.mp hswap_C).2 (g k)).trans ((mem_filter.mp hg).2 k)⟩,
              by simp [← mul_assoc]⟩
          · intro g _
            simp [map_mul, Equiv.Perm.sign_swap hab]
        linarith
      | zero => simp
      | add y z _ _ hy hz => simp [sum_add_distrib, hy, hz]
      | smul c y _ hy => simp [← mul_sum, hy]
    have hsupp : ∀ tab : Tabloid n,
        (¬ ∀ r : Fin n, (univ.filter fun k => tab k = r).card = τ r) → x tab = 0 := by
      clear hx_sum
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨T, rfl⟩ := hy
        intro tab hbad
        unfold polytabloid
        refine sum_eq_zero fun g _ => if_neg fun he => hbad fun r => ?_
        rw [he]
        have hcard_row : (univ.filter fun k : Fin n => (T.symm k).val.1 = r).card = τ r := by
          let e : {k : Fin n // (T.symm k).val.1 = r} ≃ Fin (τ r) :=
            { toFun := fun ⟨k, hk⟩ => ⟨(T.symm k).val.2.val, hk ▸ (T.symm k).property⟩
              invFun := fun c => ⟨T ⟨(r, ⟨c.val, lt_of_lt_of_le c.isLt
                (hτ.2 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r))⟩), c.isLt⟩,
                by simp⟩
              left_inv := fun ⟨k, hk⟩ => Subtype.ext (by
                apply T.symm.injective; apply Subtype.ext; dsimp only
                simp only [Equiv.symm_apply_apply]; exact Prod.ext hk.symm rfl)
              right_inv := fun c => by ext; simp }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
        rw [← hcard_row]
        refine card_bij (fun k _ => g.symm k)
          (fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h => g.symm.injective h)
          (fun k hk => ⟨g k, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩, by simp⟩)
      | zero => intro _ _; rfl
      | add y z _ _ hy hz => intro tab h; simp [hy tab h, hz tab h]
      | smul c y _ hy => intro tab h; simp [hy tab h]
    let R0 := univ.filter fun ρ : Equiv.Perm (Fin n) => ∀ k, row0 (ρ k) = row0 k
    have hR0_pos : (0 : ℝ) < (R0.card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
    have hfib : ∀ tab : Tabloid n, (∀ r, (univ.filter fun k => tab k = r).card = τ r) →
        (univ.filter fun π : Equiv.Perm (Fin n) => (fun k => row0 (π.symm k)) = tab).card = R0.card := by
      intro tab htab
      have hrow0 : ∀ r : Fin n, (univ.filter fun k => row0 k = r).card = τ r := fun r => by
        let e : {k : Fin n // row0 k = r} ≃ Fin (τ r) :=
          { toFun := fun ⟨k, hk⟩ => ⟨(T0.symm k).val.2.val, hk ▸ (T0.symm k).property⟩
            invFun := fun c => ⟨T0 ⟨(r, ⟨c.val, lt_of_lt_of_le c.isLt
              (hτ.2 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r))⟩), c.isLt⟩,
              by simp [row0]⟩
            left_inv := fun ⟨k, hk⟩ => Subtype.ext (by
              apply T0.symm.injective; apply Subtype.ext; dsimp only
              simp only [Equiv.symm_apply_apply]; exact Prod.ext hk.symm rfl)
            right_inv := fun c => by ext; simp }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
      let e1 : (Σ r : Fin n, {k : Fin n // row0 k = r}) ≃ Fin n :=
        { toFun := fun p => p.2.1
          invFun := fun k => ⟨row0 k, ⟨k, rfl⟩⟩
          left_inv := fun ⟨r, ⟨k, hk⟩⟩ => by subst hk; rfl
          right_inv := fun _ => rfl }
      let e2 : (Σ r : Fin n, {k : Fin n // tab k = r}) ≃ Fin n :=
        { toFun := fun p => p.2.1
          invFun := fun k => ⟨tab k, ⟨k, rfl⟩⟩
          left_inv := fun ⟨r, ⟨k, hk⟩⟩ => by subst hk; rfl
          right_inv := fun _ => rfl }
      let er : ∀ r : Fin n, {k : Fin n // row0 k = r} ≃ {k : Fin n // tab k = r} := fun r =>
        Fintype.equivOfCardEq (by simp only [Fintype.card_subtype, hrow0 r, htab r])
      let π0 : Equiv.Perm (Fin n) := (e1.symm.trans (Equiv.sigmaCongrRight er)).trans e2
      have hπ0_eq : (fun k => row0 (π0.symm k)) = tab := by
        funext k
        have : π0.symm k = (er (tab k)).symm ⟨k, rfl⟩ := rfl
        rw [this]
        exact ((er (tab k)).symm ⟨k, rfl⟩).property
      refine card_bij (fun π _ => π.symm * π0) ?_ ?_ ?_
      · intro π hπ
        refine mem_filter.mpr ⟨mem_univ _, fun k => ?_⟩
        have h1 := congrFun (mem_filter.mp hπ).2 (π0 k)
        have h2 := congrFun hπ0_eq (π0 k)
        simp only [Equiv.Perm.mul_apply]
        rw [h1, ← h2, Equiv.symm_apply_apply]
      · intro π₁ _ π₂ _ heq
        exact Equiv.symm_bijective.injective (mul_right_cancel heq)
      · intro ρ hρ
        refine ⟨π0 * ρ.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.ext fun k => by
          change (π0 * ρ.symm).symm (π0 k) = ρ k
          rw [show (π0 * ρ.symm).symm = ρ * π0.symm from
            Equiv.ext fun x => (Equiv.symm_apply_eq _).mpr (by simp)]
          simp⟩
        funext k
        change row0 (ρ (π0.symm k)) = tab k
        rw [(mem_filter.mp hρ).2, congrFun hπ0_eq k]
    have hscale : ∀ (φ : Tabloid n → ℝ),
        (∀ tab, (¬ ∀ r, (univ.filter fun k => tab k = r).card = τ r) → φ tab = 0) →
        ∑ π : Equiv.Perm (Fin n), φ (fun k => row0 (π.symm k)) =
        (R0.card : ℝ) * ∑ tab : Tabloid n, φ tab := by
      intro φ hφ
      have hgroup : ∑ π : Equiv.Perm (Fin n), φ (fun k => row0 (π.symm k)) =
          ∑ tab : Tabloid n,
            ((univ.filter fun π : Equiv.Perm (Fin n) => (fun k => row0 (π.symm k)) = tab).card : ℝ) *
            φ tab := by
        rw [show ∑ tab : Tabloid n, _ = ∑ tab : Tabloid n,
            ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => (fun k => row0 (π.symm k)) = tab),
              φ (fun k => row0 (π.symm k)) by
          refine sum_congr rfl fun tab _ => ?_
          rw [sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2]]; simp]
        simp_rw [sum_filter]; rw [sum_comm]; simp
      rw [hgroup, mul_sum]
      refine sum_congr rfl fun tab _ => ?_
      by_cases hshape : ∀ r, (univ.filter fun k => tab k = r).card = τ r
      · rw [hfib tab hshape]
      · rw [hφ tab hshape, mul_zero, mul_zero]
    have hF_sum : ∑ π : Equiv.Perm (Fin n), F π = 0 := by
      rw [hscale x hsupp, hx_sum, mul_zero]
    have hF_norm : pIP F F = (R0.card : ℝ) * ∑ tab : Tabloid n, (x tab) ^ 2 := by
      unfold pIP
      have := hscale (fun tab => (x tab) ^ 2) fun tab h => by rw [hsupp tab h]; ring
      simpa [F, sq] using this
    have hF_ener : pTotalEnergy w F = (R0.card : ℝ) * energy w x := by
      unfold pTotalEnergy energy pSwapEnergy
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hzero : ∀ tab : Tabloid n,
          (¬ ∀ r, (univ.filter fun k => tab k = r).card = τ r) →
          x tab * (x tab - x (tab ∘ Equiv.swap i j)) = 0 := fun tab h => by
        rw [hsupp tab h, zero_mul]
      have hsc := hscale (fun tab => x tab * (x tab - x (tab ∘ Equiv.swap i j))) hzero
      have heq_s : (∑ π : Equiv.Perm (Fin n), F π * (F π - F (Equiv.swap i j * π))) =
          (R0.card : ℝ) * ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j)) := by
        rw [← hsc]
        refine sum_congr rfl fun π _ => ?_
        dsimp [F]
        exact congrArg (fun v => x (fun k => row0 (π.symm k)) * (x (fun k => row0 (π.symm k)) - x v))
          (funext fun k => by
            change row0 (((Equiv.swap i j * π)⁻¹ : Equiv.Perm (Fin n)) k) = row0 (π.symm (Equiv.swap i j k))
            rw [mul_inv_rev]; simp)
      rw [heq_s]; ring
    have hclr := clr_theorem n hn w hw F hF_sum
    rw [hF_norm, hF_ener] at hclr
    nlinarith
  exact hσ_le.trans hτ_ge

/-! Section 4: `K_4`-peeling (`Lemma 3.3`: `K_4` is `(2/3)`-reducing when `σ_2 = 0, τ_0 = 3`) -/

private noncomputable def k4W {n : ℕ} (a b c d : Fin n) (i j : Fin n) : ℝ :=
  if i ∈ ({a, b, c, d} : Finset (Fin n)) ∧ j ∈ ({a, b, c, d} : Finset (Fin n)) ∧ i < j
  then 1 else 0

private lemma k4W_nonneg {n : ℕ} (a b c d : Fin n) (i j : Fin n) (_ : i < j) :
    0 ≤ k4W a b c d i j := by unfold k4W; split_ifs <;> norm_num

-- Upper bound: `energy (k4W a b c d) x ≤ 6 * ∑ (x tab)^2` for every 2-row `σ`
private lemma k4_le_six_on_two_row {n : ℕ} {σ : Rows n} (_hσ : isPartition σ)
    (h2row : ∀ i : Fin n, 2 ≤ i.val → σ i = 0)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {x : Tabloid n → ℝ} (hx : x ∈ specht σ) :
    energy (k4W a b c d) x ≤ 6 * ∑ tab : Tabloid n, (x tab) ^ 2 := by
  have hn4 : 4 ≤ n := by have := d.isLt; have := c.isLt; have := b.isLt; have := a.isLt; omega
  have hsupp : ∀ tab : Tabloid n, (∃ k : Fin n, 2 ≤ (tab k).val) → x tab = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T, rfl⟩ := hy
      rintro tab ⟨k, hk⟩
      unfold polytabloid
      refine sum_eq_zero fun g _ => if_neg fun he => ?_
      have h1 := congrFun he k
      have hlt := (T.symm (g.symm k)).property
      dsimp only at h1
      rw [← h1] at hlt
      rw [h2row (tab k) hk] at hlt; omega
    | zero => intro _ _; rfl
    | add y z _ _ hy hz => intro tab h; simp [hy tab h, hz tab h]
    | smul c y _ hy => intro tab h; simp [hy tab h]
  let Q : Finset (Fin n) := {a, b, c, d}
  let v4 : Fin 4 → Fin n := ![a, b, c, d]
  have hv4_inj : Function.Injective v4 := by
    intro i j hij
    have : ∀ x y : Fin 4, v4 x = v4 y → x = y := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        (try rfl) <;>
        (have hv := congrArg Fin.val hxy
         dsimp [v4] at hv
         have h1 : a.val < b.val := hab
         have h2 : b.val < c.val := hbc
         have h3 : c.val < d.val := hcd
         omega)
    exact this i j hij
  -- For any fixed values outside `Q`, the 16 binary assignments to `Q` split by `k = |{i ∈ Q | tab i = 0}| ∈ {0..4}`
  -- and on each `k`, `6 ‖f‖^2 - ⟨f, L_{K_4} f⟩` is an explicit sum of squares!
  have hk4_orbit : ∀ (tab0 : Tabloid n),
      let orbit := univ.filter (fun tab : Tabloid n =>
        (∀ i : Fin n, i ∉ Q → tab i = tab0 i) ∧
        (∀ i ∈ Q, tab i = ⟨0, by omega⟩ ∨ tab i = ⟨1, by omega⟩) ∧
        (univ.filter (fun j : Fin 4 => tab (v4 j) = ⟨0, by omega⟩)).card =
        (univ.filter (fun j : Fin 4 => tab0 (v4 j) = ⟨0, by omega⟩)).card)
      (∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
        ∑ tab ∈ orbit, x tab * (x tab - x (tab ∘ Equiv.swap (v4 i) (v4 j)))) ≤
      6 * ∑ tab ∈ orbit, (x tab) ^ 2 := by
    intro tab0 orbit
    let mkTab (S : Finset (Fin 4)) : Tabloid n := fun i =>
      if h : ∃ j : Fin 4, v4 j = i then
        if h.choose ∈ S then ⟨0, by omega⟩ else ⟨1, by omega⟩
      else tab0 i
    let f (S : Finset (Fin 4)) : ℝ := x (mkTab S)
    let k := (univ.filter (fun j : Fin 4 => tab0 (v4 j) = ⟨0, by omega⟩)).card
    let subs := (univ : Finset (Fin 4)).powersetCard k
    have hsw : ∀ (S : Finset (Fin 4)) (i j : Fin 4),
        mkTab S ∘ Equiv.swap (v4 i) (v4 j) = mkTab (S.image (Equiv.swap i j)) := by
      intro S i j; funext u
      simp only [Function.comp_apply, mkTab]
      by_cases hu : ∃ r : Fin 4, v4 r = u
      · obtain ⟨r, rfl⟩ := hu
        have hch : (⟨r, rfl⟩ : ∃ q : Fin 4, v4 q = v4 r).choose = r :=
          hv4_inj (Exists.choose_spec (p := fun q => v4 q = v4 r) ⟨r, rfl⟩)
        have hsw_v : Equiv.swap (v4 i) (v4 j) (v4 r) = v4 (Equiv.swap i j r) := by
          by_cases hri : r = i
          · subst hri; simp
          · by_cases hrj : r = j
            · subst hrj; simp
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hri (hv4_inj h)) (fun h => hrj (hv4_inj h)),
                  Equiv.swap_apply_of_ne_of_ne hri hrj]
        have he1 : ∃ q : Fin 4, v4 q = Equiv.swap (v4 i) (v4 j) (v4 r) := ⟨Equiv.swap i j r, hsw_v.symm⟩
        have hch1 : he1.choose = Equiv.swap i j r := hv4_inj (he1.choose_spec.trans hsw_v)
        have hre : ∃ q : Fin 4, v4 q = v4 r := ⟨r, rfl⟩
        simp only [dif_pos he1, dif_pos hre, hch1, hch]
        have hmem : Equiv.swap i j r ∈ S ↔ r ∈ S.image (Equiv.swap i j) := by
          simp only [mem_image]
          exact ⟨fun h => ⟨Equiv.swap i j r, h, by simp⟩,
            fun ⟨q, hq, he⟩ => by rw [← he]; simpa using hq⟩
        have hif : (if Equiv.swap i j r ∈ S then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) =
            (if r ∈ S.image (Equiv.swap i j) then ⟨0, by omega⟩ else ⟨1, by omega⟩) := by
          by_cases hm : r ∈ S.image (Equiv.swap i j)
          · rw [if_pos (hmem.mpr hm), if_pos hm]
          · rw [if_neg (mt hmem.mp hm), if_neg hm]
        exact hif
      · have hnot : Equiv.swap (v4 i) (v4 j) u = u := by
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
          · intro h; exact hu ⟨i, h.symm⟩
          · intro h; exact hu ⟨j, h.symm⟩
        rw [hnot, dif_neg hu, dif_neg hu]
    -- Translate orbit sum to `subs` sum and apply the exact SOS identity for `k = 0,1,2,3,4`!
    have hL_eq : (∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
        ∑ S ∈ subs, f S * (f S - f (S.image (Equiv.swap i j)))) ≤
        6 * ∑ S ∈ subs, (f S) ^ 2 := by
      have hsum6 : ∀ g : Fin 4 → Fin 4 → ℝ,
          (∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j), g i j) =
          g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := fun g => by
        rw [Fin.sum_univ_four]
        have f0 : univ.filter (fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
        have f1 : univ.filter (fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
        have f2 : univ.filter (fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
        have f3 : univ.filter (fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
        rw [f0, f1, f2, f3]
        simp only [sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          sum_singleton, sum_empty]
        ring
      have hk_le : k ≤ 4 := by
        calc k ≤ (univ : Finset (Fin 4)).card := card_filter_le _ _
          _ = 4 := by decide
      have hs0 : (univ : Finset (Fin 4)).powersetCard 0 = {∅} := by decide
      have hs1 : (univ : Finset (Fin 4)).powersetCard 1 = {{0}, {1}, {2}, {3}} := by decide
      have hs2 : (univ : Finset (Fin 4)).powersetCard 2 = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
      have hs3 : (univ : Finset (Fin 4)).powersetCard 3 = {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} := by decide
      have hs4 : (univ : Finset (Fin 4)).powersetCard 4 = {{0,1,2,3}} := by decide
      rw [hsum6]
      interval_cases hkv : k
      · have hs : subs = {∅} := by dsimp [subs]; rw [hkv]; exact hs0
        rw [hs]; simp only [sum_singleton, Finset.image_empty]; nlinarith [sq_nonneg (f ∅)]
      · have hs : subs = {{0}, {1}, {2}, {3}} := by dsimp [subs]; rw [hkv]; exact hs1
        rw [hs]
        simp only [
          sum_insert (by decide : ({0} : Finset (Fin 4)) ∉ ({{1}, {2}, {3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({1} : Finset (Fin 4)) ∉ ({{2}, {3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({2} : Finset (Fin 4)) ∉ ({{3}} : Finset (Finset (Fin 4)))),
          sum_singleton, Finset.image_singleton]
        have e01 : Equiv.swap (0 : Fin 4) 1 0 = 1 ∧ Equiv.swap (0 : Fin 4) 1 1 = 0 ∧
            Equiv.swap (0 : Fin 4) 1 2 = 2 ∧ Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
        have e02 : Equiv.swap (0 : Fin 4) 2 0 = 2 ∧ Equiv.swap (0 : Fin 4) 2 1 = 1 ∧
            Equiv.swap (0 : Fin 4) 2 2 = 0 ∧ Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
        have e03 : Equiv.swap (0 : Fin 4) 3 0 = 3 ∧ Equiv.swap (0 : Fin 4) 3 1 = 1 ∧
            Equiv.swap (0 : Fin 4) 3 2 = 2 ∧ Equiv.swap (0 : Fin 4) 3 3 = 0 := by decide
        have e12 : Equiv.swap (1 : Fin 4) 2 0 = 0 ∧ Equiv.swap (1 : Fin 4) 2 1 = 2 ∧
            Equiv.swap (1 : Fin 4) 2 2 = 1 ∧ Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
        have e13 : Equiv.swap (1 : Fin 4) 3 0 = 0 ∧ Equiv.swap (1 : Fin 4) 3 1 = 3 ∧
            Equiv.swap (1 : Fin 4) 3 2 = 2 ∧ Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
        have e23 : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
            Equiv.swap (2 : Fin 4) 3 2 = 3 ∧ Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
        simp only [e01, e02, e03, e12, e13, e23]
        nlinarith [sq_nonneg (f {0} + f {1} + f {2} + f {3}),
          sq_nonneg (f {0}), sq_nonneg (f {1}), sq_nonneg (f {2}), sq_nonneg (f {3})]
      · have hs : subs = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by dsimp [subs]; rw [hkv]; exact hs2
        rw [hs]
        simp only [
          sum_insert (by decide : ({0,1} : Finset (Fin 4)) ∉ ({{0,2},{0,3},{1,2},{1,3},{2,3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({0,2} : Finset (Fin 4)) ∉ ({{0,3},{1,2},{1,3},{2,3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({0,3} : Finset (Fin 4)) ∉ ({{1,2},{1,3},{2,3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({1,2} : Finset (Fin 4)) ∉ ({{1,3},{2,3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({1,3} : Finset (Fin 4)) ∉ ({{2,3}} : Finset (Finset (Fin 4)))),
          sum_singleton, Finset.image_insert, Finset.image_singleton]
        have himg : ∀ (i j a b : Fin 4), i < j → a < b →
            ({Equiv.swap i j a, Equiv.swap i j b} : Finset (Fin 4)) =
            if Equiv.swap i j a < Equiv.swap i j b then {Equiv.swap i j a, Equiv.swap i j b}
            else {Equiv.swap i j b, Equiv.swap i j a} := by
          intro i j a b _ _; split_ifs
          · rfl
          · exact Finset.pair_comm _ _
        simp only [
          show ({Equiv.swap (0:Fin 4) 1 0, Equiv.swap 0 1 1} : Finset (Fin 4)) = {0,1} by decide,
          show ({Equiv.swap (0:Fin 4) 1 0, Equiv.swap 0 1 2} : Finset (Fin 4)) = {1,2} by decide,
          show ({Equiv.swap (0:Fin 4) 1 0, Equiv.swap 0 1 3} : Finset (Fin 4)) = {1,3} by decide,
          show ({Equiv.swap (0:Fin 4) 1 1, Equiv.swap 0 1 2} : Finset (Fin 4)) = {0,2} by decide,
          show ({Equiv.swap (0:Fin 4) 1 1, Equiv.swap 0 1 3} : Finset (Fin 4)) = {0,3} by decide,
          show ({Equiv.swap (0:Fin 4) 1 2, Equiv.swap 0 1 3} : Finset (Fin 4)) = {2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 2 0, Equiv.swap 0 2 1} : Finset (Fin 4)) = {1,2} by decide,
          show ({Equiv.swap (0:Fin 4) 2 0, Equiv.swap 0 2 2} : Finset (Fin 4)) = {0,2} by decide,
          show ({Equiv.swap (0:Fin 4) 2 0, Equiv.swap 0 2 3} : Finset (Fin 4)) = {2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 2 1, Equiv.swap 0 2 2} : Finset (Fin 4)) = {0,1} by decide,
          show ({Equiv.swap (0:Fin 4) 2 1, Equiv.swap 0 2 3} : Finset (Fin 4)) = {1,3} by decide,
          show ({Equiv.swap (0:Fin 4) 2 2, Equiv.swap 0 2 3} : Finset (Fin 4)) = {0,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 0, Equiv.swap 0 3 1} : Finset (Fin 4)) = {1,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 0, Equiv.swap 0 3 2} : Finset (Fin 4)) = {2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 0, Equiv.swap 0 3 3} : Finset (Fin 4)) = {0,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 1, Equiv.swap 0 3 2} : Finset (Fin 4)) = {1,2} by decide,
          show ({Equiv.swap (0:Fin 4) 3 1, Equiv.swap 0 3 3} : Finset (Fin 4)) = {0,1} by decide,
          show ({Equiv.swap (0:Fin 4) 3 2, Equiv.swap 0 3 3} : Finset (Fin 4)) = {0,2} by decide,
          show ({Equiv.swap (1:Fin 4) 2 0, Equiv.swap 1 2 1} : Finset (Fin 4)) = {0,2} by decide,
          show ({Equiv.swap (1:Fin 4) 2 0, Equiv.swap 1 2 2} : Finset (Fin 4)) = {0,1} by decide,
          show ({Equiv.swap (1:Fin 4) 2 0, Equiv.swap 1 2 3} : Finset (Fin 4)) = {0,3} by decide,
          show ({Equiv.swap (1:Fin 4) 2 1, Equiv.swap 1 2 2} : Finset (Fin 4)) = {1,2} by decide,
          show ({Equiv.swap (1:Fin 4) 2 1, Equiv.swap 1 2 3} : Finset (Fin 4)) = {2,3} by decide,
          show ({Equiv.swap (1:Fin 4) 2 2, Equiv.swap 1 2 3} : Finset (Fin 4)) = {1,3} by decide,
          show ({Equiv.swap (1:Fin 4) 3 0, Equiv.swap 1 3 1} : Finset (Fin 4)) = {0,3} by decide,
          show ({Equiv.swap (1:Fin 4) 3 0, Equiv.swap 1 3 2} : Finset (Fin 4)) = {0,2} by decide,
          show ({Equiv.swap (1:Fin 4) 3 0, Equiv.swap 1 3 3} : Finset (Fin 4)) = {0,1} by decide,
          show ({Equiv.swap (1:Fin 4) 3 1, Equiv.swap 1 3 2} : Finset (Fin 4)) = {2,3} by decide,
          show ({Equiv.swap (1:Fin 4) 3 1, Equiv.swap 1 3 3} : Finset (Fin 4)) = {1,3} by decide,
          show ({Equiv.swap (1:Fin 4) 3 2, Equiv.swap 1 3 3} : Finset (Fin 4)) = {1,2} by decide,
          show ({Equiv.swap (2:Fin 4) 3 0, Equiv.swap 2 3 1} : Finset (Fin 4)) = {0,1} by decide,
          show ({Equiv.swap (2:Fin 4) 3 0, Equiv.swap 2 3 2} : Finset (Fin 4)) = {0,3} by decide,
          show ({Equiv.swap (2:Fin 4) 3 0, Equiv.swap 2 3 3} : Finset (Fin 4)) = {0,2} by decide,
          show ({Equiv.swap (2:Fin 4) 3 1, Equiv.swap 2 3 2} : Finset (Fin 4)) = {1,3} by decide,
          show ({Equiv.swap (2:Fin 4) 3 1, Equiv.swap 2 3 3} : Finset (Fin 4)) = {1,2} by decide,
          show ({Equiv.swap (2:Fin 4) 3 2, Equiv.swap 2 3 3} : Finset (Fin 4)) = {2,3} by decide]
        nlinarith [sq_nonneg (f {0,1} + f {0,2} + f {0,3} + f {1,2} + f {1,3} + f {2,3}),
          sq_nonneg (f {0,1} - f {2,3}), sq_nonneg (f {0,2} - f {1,3}),
          sq_nonneg (f {0,3} - f {1,2})]
      · have hs : subs = {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} := by dsimp [subs]; rw [hkv]; exact hs3
        rw [hs]
        simp only [
          sum_insert (by decide : ({0,1,2} : Finset (Fin 4)) ∉ ({{0,1,3},{0,2,3},{1,2,3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({0,1,3} : Finset (Fin 4)) ∉ ({{0,2,3},{1,2,3}} : Finset (Finset (Fin 4)))),
          sum_insert (by decide : ({0,2,3} : Finset (Fin 4)) ∉ ({{1,2,3}} : Finset (Finset (Fin 4)))),
          sum_singleton, Finset.image_insert, Finset.image_singleton]
        simp only [
          show ({Equiv.swap (0:Fin 4) 1 0, Equiv.swap 0 1 1, Equiv.swap 0 1 2} : Finset (Fin 4)) = {0,1,2} by decide,
          show ({Equiv.swap (0:Fin 4) 1 0, Equiv.swap 0 1 1, Equiv.swap 0 1 3} : Finset (Fin 4)) = {0,1,3} by decide,
          show ({Equiv.swap (0:Fin 4) 1 0, Equiv.swap 0 1 2, Equiv.swap 0 1 3} : Finset (Fin 4)) = {1,2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 1 1, Equiv.swap 0 1 2, Equiv.swap 0 1 3} : Finset (Fin 4)) = {0,2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 2 0, Equiv.swap 0 2 1, Equiv.swap 0 2 2} : Finset (Fin 4)) = {0,1,2} by decide,
          show ({Equiv.swap (0:Fin 4) 2 0, Equiv.swap 0 2 1, Equiv.swap 0 2 3} : Finset (Fin 4)) = {1,2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 2 0, Equiv.swap 0 2 2, Equiv.swap 0 2 3} : Finset (Fin 4)) = {0,2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 2 1, Equiv.swap 0 2 2, Equiv.swap 0 2 3} : Finset (Fin 4)) = {0,1,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 0, Equiv.swap 0 3 1, Equiv.swap 0 3 2} : Finset (Fin 4)) = {1,2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 0, Equiv.swap 0 3 1, Equiv.swap 0 3 3} : Finset (Fin 4)) = {0,1,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 0, Equiv.swap 0 3 2, Equiv.swap 0 3 3} : Finset (Fin 4)) = {0,2,3} by decide,
          show ({Equiv.swap (0:Fin 4) 3 1, Equiv.swap 0 3 2, Equiv.swap 0 3 3} : Finset (Fin 4)) = {0,1,2} by decide,
          show ({Equiv.swap (1:Fin 4) 2 0, Equiv.swap 1 2 1, Equiv.swap 1 2 2} : Finset (Fin 4)) = {0,1,2} by decide,
          show ({Equiv.swap (1:Fin 4) 2 0, Equiv.swap 1 2 1, Equiv.swap 1 2 3} : Finset (Fin 4)) = {0,2,3} by decide,
          show ({Equiv.swap (1:Fin 4) 2 0, Equiv.swap 1 2 2, Equiv.swap 1 2 3} : Finset (Fin 4)) = {0,1,3} by decide,
          show ({Equiv.swap (1:Fin 4) 2 1, Equiv.swap 1 2 2, Equiv.swap 1 2 3} : Finset (Fin 4)) = {1,2,3} by decide,
          show ({Equiv.swap (1:Fin 4) 3 0, Equiv.swap 1 3 1, Equiv.swap 1 3 2} : Finset (Fin 4)) = {0,2,3} by decide,
          show ({Equiv.swap (1:Fin 4) 3 0, Equiv.swap 1 3 1, Equiv.swap 1 3 3} : Finset (Fin 4)) = {0,1,3} by decide,
          show ({Equiv.swap (1:Fin 4) 3 0, Equiv.swap 1 3 2, Equiv.swap 1 3 3} : Finset (Fin 4)) = {0,1,2} by decide,
          show ({Equiv.swap (1:Fin 4) 3 1, Equiv.swap 1 3 2, Equiv.swap 1 3 3} : Finset (Fin 4)) = {1,2,3} by decide,
          show ({Equiv.swap (2:Fin 4) 3 0, Equiv.swap 2 3 1, Equiv.swap 2 3 2} : Finset (Fin 4)) = {0,1,3} by decide,
          show ({Equiv.swap (2:Fin 4) 3 0, Equiv.swap 2 3 1, Equiv.swap 2 3 3} : Finset (Fin 4)) = {0,1,2} by decide,
          show ({Equiv.swap (2:Fin 4) 3 0, Equiv.swap 2 3 2, Equiv.swap 2 3 3} : Finset (Fin 4)) = {0,2,3} by decide,
          show ({Equiv.swap (2:Fin 4) 3 1, Equiv.swap 2 3 2, Equiv.swap 2 3 3} : Finset (Fin 4)) = {1,2,3} by decide]
        nlinarith [sq_nonneg (f {0,1,2} + f {0,1,3} + f {0,2,3} + f {1,2,3}),
          sq_nonneg (f {0,1,2}), sq_nonneg (f {0,1,3}), sq_nonneg (f {0,2,3}), sq_nonneg (f {1,2,3})]
      · have hs : subs = {{0,1,2,3}} := by dsimp [subs]; rw [hkv]; exact hs4
        rw [hs]
        have hu : ({0,1,2,3} : Finset (Fin 4)) = univ := by decide
        have him : ∀ i j : Fin 4, (univ : Finset (Fin 4)).image (Equiv.swap i j) = univ :=
          fun i j => by ext x; simp
        simp only [sum_singleton, hu, him]; nlinarith [sq_nonneg (f univ)]
    have hbij : (∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
        ∑ tab ∈ orbit, x tab * (x tab - x (tab ∘ Equiv.swap (v4 i) (v4 j)))) =
        ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
          ∑ S ∈ subs, f S * (f S - f (S.image (Equiv.swap i j))) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      refine (sum_bij (fun S _ => mkTab S) ?_ ?_ ?_ ?_).symm
      · intro S hS
        have hSc : S.card = k := (mem_powersetCard.mp hS).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
        · intro u hu
          have hno : ¬ ∃ r : Fin 4, v4 r = u := fun ⟨r, hr⟩ => hu (by
            subst hr; fin_cases r <;> simp [Q, v4])
          simp [mkTab, hno]
        · intro u hu
          have hex : ∃ r : Fin 4, v4 r = u := by
            simp only [Q, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          simp only [mkTab, dif_pos hex]
          split_ifs <;> simp
        · change (univ.filter fun r : Fin 4 => mkTab S (v4 r) = ⟨0, by omega⟩).card = k
          rw [show (univ.filter fun r : Fin 4 => mkTab S (v4 r) = ⟨0, by omega⟩) = S by
            ext r
            have hch : (⟨r, rfl⟩ : ∃ q : Fin 4, v4 q = v4 r).choose = r :=
              hv4_inj (Exists.choose_spec (p := fun q => v4 q = v4 r) ⟨r, rfl⟩)
            have hre : ∃ q : Fin 4, v4 q = v4 r := ⟨r, rfl⟩
            simp only [mem_filter, mem_univ, true_and, mkTab, dif_pos hre, hch]
            by_cases hr : r ∈ S <;> simp [hr]]
          exact hSc
      · intro S₁ _ S₂ _ heq
        ext r
        have h := congrFun heq (v4 r)
        have hch : (⟨r, rfl⟩ : ∃ q : Fin 4, v4 q = v4 r).choose = r :=
          hv4_inj (Exists.choose_spec (p := fun q => v4 q = v4 r) ⟨r, rfl⟩)
        have hre : ∃ q : Fin 4, v4 q = v4 r := ⟨r, rfl⟩
        simp only [mkTab, dif_pos hre, hch] at h
        by_cases h1 : r ∈ S₁ <;> by_cases h2 : r ∈ S₂ <;> simp [h1, h2] at h ⊢
      · intro tab htab
        obtain ⟨_, hout, hin, hcard⟩ := mem_filter.mp htab
        let S := univ.filter fun r : Fin 4 => tab (v4 r) = ⟨0, by omega⟩
        refine ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
        funext u
        by_cases hu : ∃ r : Fin 4, v4 r = u
        · obtain ⟨r, rfl⟩ := hu
          have hch : (⟨r, rfl⟩ : ∃ q : Fin 4, v4 q = v4 r).choose = r :=
            hv4_inj (Exists.choose_spec (p := fun q => v4 q = v4 r) ⟨r, rfl⟩)
          have hmQ : v4 r ∈ Q := by fin_cases r <;> simp [Q, v4]
          have hre : ∃ q : Fin 4, v4 q = v4 r := ⟨r, rfl⟩
          simp only [mkTab, dif_pos hre, hch, S, mem_filter, mem_univ, true_and]
          rcases hin (v4 r) hmQ with h0 | h1
          · simp [h0]
          · simp [h1]
        · have hnotQ : u ∉ Q := fun hm => hu (by
            simp only [Q, mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩)
          simp [mkTab, hu, hout u hnotQ]
      · intro S _; simp [f, hsw]
    have hnorm_bij : (∑ tab ∈ orbit, (x tab) ^ 2) = ∑ S ∈ subs, (f S) ^ 2 := by
      refine (sum_bij (fun S _ => mkTab S) ?_ ?_ ?_ ?_).symm
      · intro S hS
        have hSc : S.card = k := (mem_powersetCard.mp hS).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
        · intro u hu
          have hno : ¬ ∃ r : Fin 4, v4 r = u := fun ⟨r, hr⟩ => hu (by
            subst hr; fin_cases r <;> simp [Q, v4])
          simp [mkTab, hno]
        · intro u hu
          have hex : ∃ r : Fin 4, v4 r = u := by
            simp only [Q, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          simp only [mkTab, dif_pos hex]; split_ifs <;> simp
        · change (univ.filter fun r : Fin 4 => mkTab S (v4 r) = ⟨0, by omega⟩).card = k
          rw [show (univ.filter fun r : Fin 4 => mkTab S (v4 r) = ⟨0, by omega⟩) = S by
            ext r
            have hch : (⟨r, rfl⟩ : ∃ q : Fin 4, v4 q = v4 r).choose = r :=
              hv4_inj (Exists.choose_spec (p := fun q => v4 q = v4 r) ⟨r, rfl⟩)
            have hre : ∃ q : Fin 4, v4 q = v4 r := ⟨r, rfl⟩
            simp only [mem_filter, mem_univ, true_and, mkTab, dif_pos hre, hch]
            by_cases hr : r ∈ S <;> simp [hr]]
          exact hSc
      · intro S₁ _ S₂ _ heq
        ext r
        have h := congrFun heq (v4 r)
        have hch : (⟨r, rfl⟩ : ∃ q : Fin 4, v4 q = v4 r).choose = r :=
          hv4_inj (Exists.choose_spec (p := fun q => v4 q = v4 r) ⟨r, rfl⟩)
        have hre : ∃ q : Fin 4, v4 q = v4 r := ⟨r, rfl⟩
        simp only [mkTab, dif_pos hre, hch] at h
        by_cases h1 : r ∈ S₁ <;> by_cases h2 : r ∈ S₂ <;> simp [h1, h2] at h ⊢
      · intro tab htab
        obtain ⟨_, hout, hin, hcard⟩ := mem_filter.mp htab
        refine ⟨univ.filter fun r : Fin 4 => tab (v4 r) = ⟨0, by omega⟩,
          mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
        funext u
        by_cases hu : ∃ r : Fin 4, v4 r = u
        · obtain ⟨r, rfl⟩ := hu
          have hch : (⟨r, rfl⟩ : ∃ q : Fin 4, v4 q = v4 r).choose = r :=
            hv4_inj (Exists.choose_spec (p := fun q => v4 q = v4 r) ⟨r, rfl⟩)
          have hmQ : v4 r ∈ Q := by fin_cases r <;> simp [Q, v4]
          have hre : ∃ q : Fin 4, v4 q = v4 r := ⟨r, rfl⟩
          simp only [mkTab, dif_pos hre, hch, mem_filter, mem_univ, true_and]
          rcases hin (v4 r) hmQ with h0 | h1
          · simp [h0]
          · simp [h1]
        · have hnotQ : u ∉ Q := fun hm => hu (by
            simp only [Q, mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩)
          simp [mkTab, hu, hout u hnotQ]
      · intro _ _; rfl
    rw [hbij, hnorm_bij]; exact hL_eq
  -- Sum `hk4_orbit` over all `(outside assignment, k ∈ 0..4)`!
  let binTabs : Finset (Tabloid n) :=
    univ.filter fun tab : Tabloid n => ∀ i ∈ Q, tab i = ⟨0, by omega⟩ ∨ tab i = ⟨1, by omega⟩
  have hzero_out : ∀ tab : Tabloid n, tab ∉ binTabs → x tab = 0 := fun tab ht => by
    simp only [binTabs, mem_filter, mem_univ, true_and, not_forall, not_or] at ht
    obtain ⟨i, _, h0, h1⟩ := ht
    exact hsupp tab ⟨i, by
      have hv0 : (tab i).val ≠ 0 := fun h => h0 (Fin.ext h)
      have hv1 : (tab i).val ≠ 1 := fun h => h1 (Fin.ext h)
      omega⟩
  have he_k4 : energy (k4W a b c d) x =
      ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
        ∑ tab ∈ binTabs, x tab * (x tab - x (tab ∘ Equiv.swap (v4 i) (v4 j))) := by
    have hcard_f : ∀ u : Fin n, u ∈ Q ↔ ∃ i : Fin 4, v4 i = u := by
      intro u; simp only [Q, mem_insert, mem_singleton, v4]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    have hmono : ∀ i j : Fin 4, v4 i < v4 j ↔ i < j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [v4, hab, hbc, hcd,
        hab.trans hbc, hbc.trans hcd, (hab.trans hbc).trans hcd,
        lt_asymm hab, lt_asymm hbc, lt_asymm hcd,
        lt_asymm (hab.trans hbc), lt_asymm (hbc.trans hcd), lt_asymm ((hab.trans hbc).trans hcd)]
    unfold energy k4W
    simp_rw [ite_mul, one_mul, zero_mul, sum_filter]
    rw [← sum_subset (subset_univ Q)]
    · rw [show Q = univ.image v4 by ext u; simp [hcard_f], sum_image fun i _ j _ h => hv4_inj h]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_subset (subset_univ (univ.image v4))]
      · rw [sum_image fun i' _ j' _ h => hv4_inj h]
        refine sum_congr rfl fun j _ => ?_
        have hcond : (v4 i ∈ Q ∧ v4 j ∈ Q ∧ v4 i < v4 j) ↔ i < j := by
          simp [hcard_f, hmono]
        by_cases hij : i < j
        · rw [if_pos hij, if_pos (show v4 i ∈ ({a, b, c, d} : Finset (Fin n)) ∧
              v4 j ∈ ({a, b, c, d} : Finset (Fin n)) ∧ v4 i < v4 j from
            ⟨(hcard_f (v4 i)).mpr ⟨i, rfl⟩, (hcard_f (v4 j)).mpr ⟨j, rfl⟩, (hmono i j).mpr hij⟩),
            if_pos ((hmono i j).mpr hij)]
          exact (Finset.sum_subset (subset_univ binTabs)
            (f := fun tab => x tab * (x tab - x (tab ∘ Equiv.swap (v4 i) (v4 j))))
            fun tab _ ht => by rw [hzero_out tab ht, zero_mul]).symm
        · rw [if_neg hij, if_neg (fun h : v4 i ∈ ({a, b, c, d} : Finset (Fin n)) ∧
              v4 j ∈ ({a, b, c, d} : Finset (Fin n)) ∧ v4 i < v4 j => hij ((hmono i j).mp h.2.2)),
            ite_self]
      · intro u _ hu
        have : u ∉ Q := fun hm => hu (by rw [show univ.image v4 = Q by ext z; simp [hcard_f]]; exact hm)
        split_ifs with h1 h2
        · exact (this h2.2.1).elim
        · rfl
        · rfl
    · intro u _ hu
      exact sum_eq_zero fun _ _ => by
        split_ifs with h1 h2
        · exact (hu h2.1).elim
        · rfl
        · rfl
  have hnorm_bin : ∑ tab : Tabloid n, (x tab) ^ 2 = ∑ tab ∈ binTabs, (x tab) ^ 2 :=
    (sum_subset (subset_univ binTabs) fun tab _ ht => by rw [hzero_out tab ht]; ring).symm
  rw [he_k4, hnorm_bin]
  -- Partition `binTabs` by equivalence classes `(tab on Qᶜ, k)`
  let outKey (tab : Tabloid n) : (Fin n → Fin n) × ℕ :=
    (fun i => if i ∈ Q then ⟨0, by omega⟩ else tab i,
     (univ.filter (fun j : Fin 4 => tab (v4 j) = ⟨0, by omega⟩)).card)
  let keys := binTabs.image outKey
  have hfib_eq : ∀ tab0 ∈ binTabs,
      binTabs.filter (fun tab => outKey tab = outKey tab0) =
      univ.filter (fun tab : Tabloid n =>
        (∀ i : Fin n, i ∉ Q → tab i = tab0 i) ∧
        (∀ i ∈ Q, tab i = ⟨0, by omega⟩ ∨ tab i = ⟨1, by omega⟩) ∧
        (univ.filter (fun j : Fin 4 => tab (v4 j) = ⟨0, by omega⟩)).card =
        (univ.filter (fun j : Fin 4 => tab0 (v4 j) = ⟨0, by omega⟩)).card) := by
    intro tab0 _
    ext tab; simp only [mem_filter, mem_univ, true_and, binTabs, outKey, Prod.mk.injEq]
    constructor
    · rintro ⟨hbin, hout, hcard⟩
      refine ⟨fun i hi => by have := congrFun hout i; simp [hi] at this; exact this, hbin, hcard⟩
    · rintro ⟨hout, hbin, hcard⟩
      exact ⟨hbin, funext fun i => by
        by_cases hi : i ∈ Q
        · simp [hi]
        · simp [hi, hout i hi], hcard⟩
  have hpart : ∀ (φ : Tabloid n → ℝ),
      ∑ tab ∈ binTabs, φ tab =
      ∑ key ∈ keys, ∑ tab ∈ binTabs.filter (fun tab => outKey tab = key), φ tab := fun φ => by
    have hdisj : (keys : Set _).PairwiseDisjoint (fun key => binTabs.filter fun tab => outKey tab = key) := by
      intro k1 _ k2 _ hne
      exact Finset.disjoint_left.mpr fun tab h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← sum_biUnion hdisj]
    congr 1; ext tab; simp only [keys, mem_biUnion, mem_image, mem_filter]
    exact ⟨fun ht => ⟨outKey tab, ⟨tab, ht, rfl⟩, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
  have hswap_key : ∀ i j : Fin 4, ∀ tab, outKey (tab ∘ Equiv.swap (v4 i) (v4 j)) = outKey tab := by
    intro i j tab
    apply Prod.ext
    · funext u
      by_cases hu : u ∈ Q
      · simp [outKey, hu]
      · have hne1 : u ≠ v4 i := fun h => hu (h ▸ by fin_cases i <;> simp [Q, v4])
        have hne2 : u ≠ v4 j := fun h => hu (h ▸ by fin_cases j <;> simp [Q, v4])
        simp [outKey, hu, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · dsimp [outKey]
      refine card_bij (fun r _ => Equiv.swap i j r) ?_ (fun _ _ _ _ h => (Equiv.swap i j).injective h) ?_
      · intro r hr
        have hval := (mem_filter.mp hr).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hsw_v : Equiv.swap (v4 i) (v4 j) (v4 r) = v4 (Equiv.swap i j r) := by
          by_cases hri : r = i
          · subst hri; simp
          · by_cases hrj : r = j
            · subst hrj; simp
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hri (hv4_inj h)) (fun h => hrj (hv4_inj h)),
                  Equiv.swap_apply_of_ne_of_ne hri hrj]
        simpa [Function.comp_apply, hsw_v] using hval
      · intro r hr
        refine ⟨Equiv.swap i j r, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        have hval := (mem_filter.mp hr).2
        have hsw_v : Equiv.swap (v4 i) (v4 j) (v4 (Equiv.swap i j r)) = v4 r := by
          by_cases hri : r = i
          · subst hri; simp
          · by_cases hrj : r = j
            · subst hrj; simp
            · rw [Equiv.swap_apply_of_ne_of_ne hri hrj,
                  Equiv.swap_apply_of_ne_of_ne (fun h => hri (hv4_inj h)) (fun h => hrj (hv4_inj h))]
        simpa [Function.comp_apply, hsw_v] using hval
  rw [hpart (fun tab => (x tab) ^ 2), mul_sum]
  calc (∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
          ∑ tab ∈ binTabs, x tab * (x tab - x (tab ∘ Equiv.swap (v4 i) (v4 j))))
      = ∑ key ∈ keys, ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
          ∑ tab ∈ binTabs.filter (fun tab => outKey tab = key),
            x tab * (x tab - x (tab ∘ Equiv.swap (v4 i) (v4 j))) := by
        simp_rw [hpart (fun tab => x tab * (x tab - x (tab ∘ Equiv.swap (v4 _ ) (v4 _))))]
        conv_lhs => arg 2; ext i; rw [sum_comm]
        rw [sum_comm]
    _ ≤ ∑ key ∈ keys, 6 * ∑ tab ∈ binTabs.filter (fun tab => outKey tab = key), (x tab) ^ 2 := by
        refine sum_le_sum fun key hkey => ?_
        obtain ⟨tab0, htab0, rfl⟩ := mem_image.mp hkey
        rw [hfib_eq tab0 htab0]
        exact hk4_orbit tab0

-- Lower bound: `4 * ∑ (x tab)^2 ≤ energy (k4W a b c d) x` for every `τ` with `τ 0 ≤ 3`

private lemma k4_ge_four_on_tau {n : ℕ} {τ : Rows n} (_hτ : isPartition τ)
    (hτ0 : ∀ i : Fin n, τ i ≤ 3)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {x : Tabloid n → ℝ} (hx : x ∈ specht τ) :
    4 * ∑ tab : Tabloid n, (x tab) ^ 2 ≤ energy (k4W a b c d) x := by
  let f : Fin 4 ↪ Fin n :=
    ⟨![a, b, c, d], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hbc.ne, hcd.ne,
        (hab.trans hbc).ne, (hbc.trans hcd).ne, ((hab.trans hbc).trans hcd).ne,
        hab.ne.symm, hbc.ne.symm, hcd.ne.symm,
        (hab.trans hbc).ne.symm, (hbc.trans hcd).ne.symm, ((hab.trans hbc).trans hcd).ne.symm]⟩
  -- Pigeonhole: every tableau `T` of shape `τ` (`τ_0 ≤ 3`) has 2 of `{a,b,c,d}` in the same column,
  -- so `∑_{g ∈ S_4} g • x = 0` for all `x ∈ specht τ`!
  have havg_zero : ∀ tab : Tabloid n,
      ∑ g : Equiv.Perm (Fin 4), x (tab ∘ embPerm f g) = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T, rfl⟩ := hy
      intro tab
      have hcard_col : ∀ u : Fin 4, (T.symm (f u)).val.2.val < 3 := fun u =>
        lt_of_lt_of_le (T.symm (f u)).property (hτ0 _)
      let col4 : Fin 4 → Fin 3 := fun u => ⟨(T.symm (f u)).val.2.val, hcard_col u⟩
      obtain ⟨u, v, huv, hcol_uv⟩ := Fintype.exists_ne_map_eq_of_card_lt col4 (by decide)
      let sw : Equiv.Perm (Fin n) := Equiv.swap (f u) (f v)
      have hsw_f : embPerm f (Equiv.swap u v) = sw := embPerm_swap f u v
      have hsign : ∀ t : Tabloid n, polytabloid T (t ∘ sw) = -polytabloid T t := by
        intro t
        unfold polytabloid
        rw [← sum_neg_distrib]
        have hfuv : f u ≠ f v := f.injective.ne huv
        have hcol_eq : (T.symm (f u)).val.2 = (T.symm (f v)).val.2 :=
          Fin.ext (show (T.symm (f u)).val.2.val = (T.symm (f v)).val.2.val from
            congrArg (fun z : Fin 3 => z.val) hcol_uv)
        refine sum_bij (fun g _ => sw * g)
          (fun g hg => mem_filter.mpr ⟨mem_univ _, fun k => by
            have hk : (T.symm (g k)).val.2 = (T.symm k).val.2 := (mem_filter.mp hg).2 k
            rw [Equiv.Perm.mul_apply]
            have hsw_c : ∀ x, (T.symm (sw x)).val.2 = (T.symm x).val.2 := fun x => by
              by_cases hxu : x = f u
              · subst hxu; simp [sw, hcol_eq]
              · by_cases hxv : x = f v
                · subst hxv; simp [sw, hcol_eq]
                · simp [sw, Equiv.swap_apply_of_ne_of_ne hxu hxv]
            exact (hsw_c (g k)).trans hk⟩)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun g hg => ⟨sw * g, mem_filter.mpr ⟨mem_univ _, fun k => by
            have hk : (T.symm (g k)).val.2 = (T.symm k).val.2 := (mem_filter.mp hg).2 k
            rw [Equiv.Perm.mul_apply]
            have hsw_c : ∀ x, (T.symm (sw x)).val.2 = (T.symm x).val.2 := fun x => by
              by_cases hxu : x = f u
              · subst hxu; simp [sw, hcol_eq]
              · by_cases hxv : x = f v
                · subst hxv; simp [sw, hcol_eq]
                · simp [sw, Equiv.swap_apply_of_ne_of_ne hxu hxv]
            exact (hsw_c (g k)).trans hk⟩, by simp [sw, ← mul_assoc]⟩)
          (fun g _ => by
            have htab : (t ∘ sw = fun i => (T.symm (g.symm i)).val.1) ↔
                (t = fun i => (T.symm ((sw * g).symm i)).val.1) := by
              have hinv : ∀ i, (sw * g).symm i = g.symm (sw i) := fun i => by
                change ((sw * g)⁻¹ : Equiv.Perm (Fin n)) i = g⁻¹ (sw i)
                rw [mul_inv_rev]; simp [sw]
              constructor
              · intro h; funext i; have := congrFun h (sw i)
                simp only [Function.comp_apply, sw, Equiv.swap_apply_self] at this
                rw [hinv]; exact this
              · intro h; funext i; have := congrFun h (sw i)
                rw [hinv] at this
                simpa [Function.comp_apply, sw] using this
            by_cases hh : t ∘ sw = fun i => (T.symm (g.symm i)).val.1
            · rw [if_pos hh, if_pos (htab.mp hh), map_mul, Equiv.Perm.sign_swap hfuv]; push_cast; ring
            · rw [if_neg hh, if_neg (mt htab.mpr hh), neg_zero])
      have hneg : ∑ g : Equiv.Perm (Fin 4), polytabloid T (tab ∘ embPerm f g) =
          -(∑ g : Equiv.Perm (Fin 4), polytabloid T (tab ∘ embPerm f g)) := by
        rw [← sum_neg_distrib]
        refine (Equiv.sum_comp (Equiv.mulRight (Equiv.swap u v)) _).symm.trans ?_
        refine sum_congr rfl fun g _ => ?_
        dsimp only [Equiv.coe_mulRight]
        have hcomp : tab ∘ embPerm f (g * Equiv.swap u v) = (tab ∘ embPerm f g) ∘ sw := by
          rw [embPerm_mul, hsw_f]; funext k
          simp [Function.comp_apply, sw]
        rw [hcomp, hsign]
      linarith
    | zero => intro _; simp
    | add y z _ _ hy hz => intro tab; simp [sum_add_distrib, hy tab, hz tab]
    | smul c y _ hy => intro tab; simp [← mul_sum, hy tab]
  -- Apply `24 * (2 - C_4) + 4 = 4 P_{22} + 6 P_{211} + 8 SGN` directly on `Tabloid n → ℝ`!
  let actT (g : Equiv.Perm (Fin 4)) (y : Tabloid n → ℝ) : Tabloid n → ℝ :=
    fun tab => y (tab ∘ embPerm f g)
  let tIP (y z : Tabloid n → ℝ) : ℝ := ∑ tab : Tabloid n, y tab * z tab
  let tLift (α : Equiv.Perm (Fin 4) → ℤ) (y : Tabloid n → ℝ) : Tabloid n → ℝ :=
    fun tab => ∑ g : Equiv.Perm (Fin 4), (α g : ℝ) * actT g y tab
  have htLift_nn : ∀ (α : Equiv.Perm (Fin 4) → ℤ) (c : ℤ), 0 < c →
      (∀ g, α g⁻¹ = α g) → (∀ r, gMul α α r = c * α r) →
      0 ≤ tIP x (tLift α x) := by
    intro α c hc hsym hsq
    have hadj : ∀ (y z : Tabloid n → ℝ), tIP (tLift α y) z = tIP y (tLift α z) := by
      intro y z; unfold tIP tLift
      simp_rw [sum_mul, mul_sum]; rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 4)))
        (fun g => ∑ tab : Tabloid n, (α g : ℝ) * actT g y tab * z tab)).symm.trans ?_
      refine sum_congr rfl fun g _ => ?_
      simp only [Equiv.inv_apply, hsym g]
      let e : Tabloid n ≃ Tabloid n := Equiv.arrowCongr (embPerm f g⁻¹) (Equiv.refl _)
      refine (Equiv.sum_comp e (fun tab => (α g : ℝ) * actT g⁻¹ y tab * z tab)).symm.trans ?_
      refine sum_congr rfl fun tab _ => ?_
      dsimp [actT, e]
      have he_app : (Equiv.arrowCongr (embPerm f g⁻¹) (Equiv.refl (Fin n))) tab = tab ∘ embPerm f g := by
        funext k; change tab ((embPerm f g⁻¹)⁻¹ k) = tab (embPerm f g k); rw [embPerm_inv, inv_inv]
      rw [he_app]
      have hcomp_inv : (tab ∘ embPerm f g) ∘ embPerm f g⁻¹ = tab := by
        funext k; simp [embPerm_inv]
      rw [hcomp_inv]; ring
    have hcomp : tLift α (tLift α x) = fun tab => (c : ℝ) * tLift α x tab := by
      funext tab; unfold tLift actT
      simp_rw [mul_sum]
      conv_lhs =>
        arg 2; ext g; arg 2; ext h
        rw [show x ((tab ∘ embPerm f g) ∘ embPerm f h) = x (tab ∘ embPerm f (g * h)) by
          congr 1; funext k; simp [embPerm_mul]]
      calc ∑ g, ∑ h, (α g : ℝ) * ((α h : ℝ) * x (tab ∘ embPerm f (g * h)))
          = ∑ g, ∑ r, (α g : ℝ) * ((α (g⁻¹ * r) : ℝ) * x (tab ∘ embPerm f r)) := by
            refine sum_congr rfl fun g _ => ?_
            exact (sum_congr rfl fun h _ => by simp).trans
              (Equiv.sum_comp (Equiv.mulLeft g) (fun r => (α g : ℝ) * ((α (g⁻¹ * r) : ℝ) * x (tab ∘ embPerm f r))))
        _ = ∑ r, ((gMul α α r : ℤ) : ℝ) * x (tab ∘ embPerm f r) := by
            rw [sum_comm]
            exact sum_congr rfl fun r _ => by simp [gMul, sum_mul, mul_assoc]
        _ = ∑ r, (c : ℝ) * ((α r : ℝ) * x (tab ∘ embPerm f r)) :=
            sum_congr rfl fun r _ => by rw [hsq, Int.cast_mul, mul_assoc]
    have hsq_eq : (c : ℝ) * tIP x (tLift α x) = tIP (tLift α x) (tLift α x) := by
      rw [hadj]; unfold tIP; rw [hcomp, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    nlinarith [sum_nonneg fun tab (_ : tab ∈ univ) => mul_self_nonneg (tLift α x tab)]
  have h1 := htLift_nn gP22 12 (by norm_num) gP22_sym gP22_sq
  have h2 := htLift_nn gP211 16 (by norm_num) gP211_sym gP211_sq
  have h3 := htLift_nn gSgn4 24 (by norm_num) gSgn4_sym gSgn4_sq
  have hcomb : tIP x (fun tab => 24 * tLift (fun g => 2 * gOne g - gC4 g) x tab +
      4 * ∑ g : Equiv.Perm (Fin 4), actT g x tab) =
      4 * tIP x (tLift gP22 x) + 6 * tIP x (tLift gP211 x) + 8 * tIP x (tLift gSgn4 x) := by
    unfold tIP tLift
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun tab _ => ?_
    refine sum_congr rfl fun g _ => ?_
    have hk := congrArg (fun z : ℤ => (z : ℝ)) (gK4_sos24 g)
    push_cast at hk
    have hmul := congrArg (fun t : ℝ => t * (x tab * actT g x tab)) hk
    push_cast; linarith
  have hnn : 0 ≤ tIP x (fun tab => 24 * tLift (fun g => 2 * gOne g - gC4 g) x tab) := by
    have hadd : tIP x (fun tab => 24 * tLift (fun g => 2 * gOne g - gC4 g) x tab +
        4 * ∑ g : Equiv.Perm (Fin 4), actT g x tab) =
        tIP x (fun tab => 24 * tLift (fun g => 2 * gOne g - gC4 g) x tab) := by
      unfold tIP; refine sum_congr rfl fun tab _ => ?_
      have hz : (∑ g : Equiv.Perm (Fin 4), actT g x tab) = 0 := havg_zero tab
      dsimp only; rw [hz, mul_zero, add_zero]
    rw [hadd] at hcomb
    linarith
  have he_eq : energy (k4W a b c d) x =
      6 * (∑ tab : Tabloid n, (x tab) ^ 2) - tIP x (tLift gC4 x) := by
    have he_k4 : energy (k4W a b c d) x =
        ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
          ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap (f i) (f j))) := by
      unfold energy k4W
      have hcard_f : ∀ u : Fin n, u ∈ ({a, b, c, d} : Finset (Fin n)) ↔ ∃ i : Fin 4, f i = u := by
        intro u; simp only [mem_insert, mem_singleton, f]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      have hmono : ∀ i j : Fin 4, f i < f j ↔ i < j := by
        intro i j
        have hf0 : ∀ k : Fin 4, k.val = 0 → f k = a := fun k hk => by rw [show k = 0 from Fin.ext hk]; rfl
        have hf1 : ∀ k : Fin 4, k.val = 1 → f k = b := fun k hk => by rw [show k = 1 from Fin.ext hk]; rfl
        have hf2 : ∀ k : Fin 4, k.val = 2 → f k = c := fun k hk => by rw [show k = 2 from Fin.ext hk]; rfl
        have hf3 : ∀ k : Fin 4, k.val = 3 → f k = d := fun k hk => by rw [show k = 3 from Fin.ext hk]; rfl
        have hlt_a : ∀ k : Fin 4,
            k.val = 0 ∧ f k = a ∨ k.val = 1 ∧ f k = b ∨ k.val = 2 ∧ f k = c ∨ k.val = 3 ∧ f k = d := by
          intro k; have := k.isLt; interval_cases h : k.val
          · exact Or.inl ⟨rfl, hf0 k h⟩
          · exact Or.inr (Or.inl ⟨rfl, hf1 k h⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hf2 k h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, hf3 k h⟩))
        have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc; have h3 : c.val < d.val := hcd
        rcases hlt_a i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ <;>
        rcases hlt_a j with ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ <;>
        simp only [hfi, hfj, Fin.lt_def, hi, hj] <;> omega
      simp_rw [ite_mul, one_mul, zero_mul, sum_filter]
      rw [← sum_subset (subset_univ ({a, b, c, d} : Finset (Fin n)))]
      · rw [show ({a, b, c, d} : Finset (Fin n)) = univ.image f by
          ext u; simp [hcard_f]]
        rw [sum_image fun i _ j _ h => f.injective h]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_subset (subset_univ (univ.image f))]
        · rw [sum_image fun i' _ j' _ h => f.injective h]
          exact sum_congr rfl fun j _ => by
            by_cases hij : i < j
            · rw [if_pos hij, if_pos (show f i ∈ univ.image f ∧ f j ∈ univ.image f ∧ f i < f j from
                ⟨mem_image_of_mem f (mem_univ i), mem_image_of_mem f (mem_univ j), (hmono i j).mpr hij⟩),
                if_pos ((hmono i j).mpr hij)]
            · rw [if_neg hij, if_neg (fun h : f i ∈ univ.image f ∧ f j ∈ univ.image f ∧ f i < f j =>
                hij ((hmono i j).mp h.2.2)), ite_self]
        · intro v _ hv
          split_ifs with h1 h2
          · exact (hv h2.2.1).elim
          · rfl
          · rfl
      · intro u _ hu
        exact sum_eq_zero fun v _ => by
          split_ifs with h1 h2
          · exact (hu h2.1).elim
          · rfl
          · rfl
    rw [he_k4]
    have h6 : (∑ i : Fin 4, ∑ _j ∈ univ.filter (fun j : Fin 4 => i < j),
        ∑ tab : Tabloid n, (x tab) ^ 2) = 6 * ∑ tab : Tabloid n, (x tab) ^ 2 := by
      have : (∑ i : Fin 4, (univ.filter (fun j : Fin 4 => i < j)).card) = 6 := by decide
      simp_rw [sum_const, nsmul_eq_mul, ← sum_mul]
      norm_cast
    have hC4 : tIP x (tLift gC4 x) =
        ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
          ∑ tab : Tabloid n, x tab * x (tab ∘ Equiv.swap (f i) (f j)) := by
      unfold tIP tLift gC4 actT
      simp_rw [Int.cast_sum, mul_sum]
      calc ∑ tab : Tabloid n, ∑ g : Equiv.Perm (Fin 4),
              x tab * ((∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j), (gSw i j g : ℝ)) *
                x (tab ∘ embPerm f g))
          = ∑ g : Equiv.Perm (Fin 4), ∑ tab : Tabloid n,
              ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
                x tab * ((gSw i j g : ℝ) * x (tab ∘ embPerm f g)) := by
            rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
            simp_rw [sum_mul, mul_sum]
        _ = ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
              ∑ tab : Tabloid n, ∑ g : Equiv.Perm (Fin 4),
                x tab * ((gSw i j g : ℝ) * x (tab ∘ embPerm f g)) := by
            trans ∑ g : Equiv.Perm (Fin 4), ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
                ∑ tab : Tabloid n, x tab * ((gSw i j g : ℝ) * x (tab ∘ embPerm f g))
            · refine sum_congr rfl fun _ _ => ?_
              rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
            rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
        _ = ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
              ∑ tab : Tabloid n, x tab * x (tab ∘ Equiv.swap (f i) (f j)) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun tab _ => ?_
            rw [sum_eq_single (Equiv.swap i j)]
            · simp [gSw, embPerm_swap]
            · intro g _ hne; simp [gSw, hne]
            · intro h; exact (h (mem_univ _)).elim
    simp_rw [mul_sub, sum_sub_distrib, ← sq]
    rw [h6, hC4]
  have hdiff : tIP x (fun tab => tLift (fun g => 2 * gOne g - gC4 g) x tab) =
      2 * (∑ tab : Tabloid n, (x tab) ^ 2) - tIP x (tLift gC4 x) := by
    unfold tIP tLift; simp_rw [Int.cast_sub, Int.cast_mul, sub_mul, sum_sub_distrib,
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun tab _ => ?_
    have h1 : ∑ g : Equiv.Perm (Fin 4), (2 * (gOne g : ℝ)) * actT g x tab = 2 * x tab := by
      rw [sum_eq_single 1]
      · simp [gOne, actT, embPerm_one]
      · intro g _ hne; simp [gOne, hne]
      · intro h; exact (h (mem_univ _)).elim
    push_cast; rw [sum_sub_distrib, h1, mul_sub, mul_sum]; ring
  have hnn' : 0 ≤ 2 * (∑ tab : Tabloid n, (x tab) ^ 2) - tIP x (tLift gC4 x) := by
    have : tIP x (fun tab => 24 * tLift (fun g => 2 * gOne g - gC4 g) x tab) =
        24 * tIP x (fun tab => tLift (fun g => 2 * gOne g - gC4 g) x tab) := by
      unfold tIP; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, hdiff] at hnn; linarith
  linarith

private lemma energy_add {n : ℕ} (w₁ w₂ : Fin n → Fin n → ℝ) (x : Tabloid n → ℝ) :
    energy (fun i j => w₁ i j + w₂ i j) x = energy w₁ x + energy w₂ x := by
  unfold energy
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

private lemma peel_k4 {n : ℕ} {σ τ : Rows n} (hσ : isPartition σ) (hτ : isPartition τ)
    (h2row : ∀ i : Fin n, 2 ≤ i.val → σ i = 0)
    (hτ0 : ∀ i : Fin n, τ i ≤ 3)
    (w : Fin n → Fin n → ℕ)
    (base : ∀ w' : Fin n → Fin n → ℕ,
      (∀ a b c d : Fin n, a < b → b < c → c < d →
        w' a b = 0 ∨ w' a c = 0 ∨ w' a d = 0 ∨ w' b c = 0 ∨ w' b d = 0 ∨ w' c d = 0) →
      (2 / 3 : ℝ) * minEigenvalue σ (fun i j => (w' i j : ℝ)) ≤
        minEigenvalue τ (fun i j => (w' i j : ℝ))) :
    (2 / 3 : ℝ) * minEigenvalue σ (fun i j => (w i j : ℝ)) ≤
      minEigenvalue τ (fun i j => (w i j : ℝ)) := by
  suffices h : ∀ (k : ℕ) (w : Fin n → Fin n → ℕ),
      ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ 0 < w p.1 p.2)).card = k →
      (2 / 3 : ℝ) * minEigenvalue σ (fun i j => (w i j : ℝ)) ≤
        minEigenvalue τ (fun i j => (w i j : ℝ)) by
    exact h _ w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hk
    by_cases hk4 : ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        0 < w a b ∧ 0 < w a c ∧ 0 < w a d ∧ 0 < w b c ∧ 0 < w b d ∧ 0 < w c d
    · obtain ⟨a, b, c, d, hab, hbc, hcd, w1, w2, w3, w4, w5, w6⟩ := hk4
      let ε : ℕ := min (min (min (w a b) (w a c)) (min (w a d) (w b c))) (min (w b d) (w c d))
      have hε_pos : 0 < ε := by
        simp only [ε, lt_min_iff]; exact ⟨⟨⟨w1, w2⟩, ⟨w3, w4⟩⟩, ⟨w5, w6⟩⟩
      let Q : Finset (Fin n) := {a, b, c, d}
      let w' (i j : Fin n) : ℕ :=
        if i ∈ Q ∧ j ∈ Q ∧ i < j then w i j - ε else w i j
      have hle_ε : ∀ i j : Fin n, i ∈ Q → j ∈ Q → i < j → ε ≤ w i j := by
        intro i j hi hj hij
        simp only [Q, mem_insert, mem_singleton] at hi hj
        simp only [ε, min_le_iff]
        have h1 : a.val < b.val := hab
        have h2 : b.val < c.val := hbc
        have h3 : c.val < d.val := hcd
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          (try (exfalso; have := hij; simp only [Fin.lt_def] at this; omega)) <;>
          tauto
      have hsplit : ∀ i j : Fin n, (w i j : ℝ) = (w' i j : ℝ) + (ε : ℝ) * k4W a b c d i j := by
        intro i j; unfold w' k4W
        by_cases h : i ∈ Q ∧ j ∈ Q ∧ i < j
        · rw [if_pos h, if_pos h, mul_one]
          have := hle_ε i j h.1 h.2.1 h.2.2
          exact_mod_cast (Nat.sub_add_cancel this).symm
        · rw [if_neg h, if_neg h, mul_zero, add_zero]
      have hzero_edge : ∃ p : Fin n × Fin n, p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 < p.2 ∧ w' p.1 p.2 = 0 := by
        simp only [ε] at hε_pos
        by_cases h1 : ε = w a b
        · exact ⟨(a, b), by simp [Q], by simp [Q], hab, by simp [w', Q, hab, h1]⟩
        by_cases h2 : ε = w a c
        · exact ⟨(a, c), by simp [Q], by simp [Q], hab.trans hbc, by simp [w', Q, hab.trans hbc, h2]⟩
        by_cases h3 : ε = w a d
        · exact ⟨(a, d), by simp [Q], by simp [Q], (hab.trans hbc).trans hcd,
            by simp [w', Q, (hab.trans hbc).trans hcd, h3]⟩
        by_cases h4 : ε = w b c
        · exact ⟨(b, c), by simp [Q], by simp [Q], hbc, by simp [w', Q, hbc, h4]⟩
        by_cases h5 : ε = w b d
        · exact ⟨(b, d), by simp [Q], by simp [Q], hbc.trans hcd, by simp [w', Q, hbc.trans hcd, h5]⟩
        · have h6 : ε = w c d := by
            dsimp only [ε] at h1 h2 h3 h4 h5 ⊢; omega
          exact ⟨(c, d), by simp [Q], by simp [Q], hcd, by simp [w', Q, hcd, h6]⟩
      have hlt_card : ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ 0 < w' p.1 p.2)).card < k := by
        rw [← hk]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro p hp
          obtain ⟨_, hlt, hpos⟩ := mem_filter.mp hp
          refine mem_filter.mpr ⟨mem_univ _, hlt, ?_⟩
          dsimp [w'] at hpos
          split_ifs at hpos <;> omega
        · obtain ⟨p, hp1, hp2, hlt, hz⟩ := hzero_edge
          intro heq
          have hmem : p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ 0 < w p.1 p.2) := by
            refine mem_filter.mpr ⟨mem_univ _, hlt, lt_of_lt_of_le hε_pos (hle_ε p.1 p.2 hp1 hp2 hlt)⟩
          rw [← heq] at hmem
          have := (mem_filter.mp hmem).2.2
          omega
      have hih := ih _ hlt_card w' rfl
      refine le_minEigenvalue_of_forall hτ _ _ fun x hx => ?_
      have he_eq : energy (fun i j => (w i j : ℝ)) x =
          energy (fun i j => (w' i j : ℝ)) x + (ε : ℝ) * energy (k4W a b c d) x := by
        have := energy_add (fun i j => (w' i j : ℝ)) (fun i j => (ε : ℝ) * k4W a b c d i j) x
        have hsm : energy (fun i j => (ε : ℝ) * k4W a b c d i j) x =
            (ε : ℝ) * energy (k4W a b c d) x := by
          unfold energy; rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [← hsm, ← this]
        congr 1; funext i j; exact hsplit i j
      have hτ_k4 : 4 * (∑ tab : Tabloid n, (x tab) ^ 2) ≤ energy (k4W a b c d) x :=
        k4_ge_four_on_tau hτ hτ0 hab hbc hcd hx
      have hτ_w' : minEigenvalue τ (fun i j => (w' i j : ℝ)) * (∑ tab : Tabloid n, (x tab) ^ 2) ≤
          energy (fun i j => (w' i j : ℝ)) x :=
        minEigenvalue_mul_norm_le _ (fun _ _ _ => Nat.cast_nonneg _) hx
      have hσ_ub : minEigenvalue σ (fun i j => (w i j : ℝ)) ≤
          minEigenvalue σ (fun i j => (w' i j : ℝ)) + 6 * (ε : ℝ) := by
        unfold minEigenvalue
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨r, ⟨y, hy, hyn, rfl⟩, hr⟩ :=
          exists_lt_of_csInf_lt (rayleigh_set_nonempty hσ (fun i j => (w' i j : ℝ)))
            (lt_add_of_pos_right _ hδ)
        have hpy := norm_sq_pos_of_ne_zero hyn
        have h1 : sInf {r | ∃ x ∈ specht σ, x ≠ 0 ∧
              r = energy (fun i j => (w i j : ℝ)) x / ∑ tab, (x tab) ^ 2} ≤
            energy (fun i j => (w i j : ℝ)) y / ∑ tab, (y tab) ^ 2 :=
          csInf_le (rayleigh_set_bddBelow σ _ (fun _ _ _ => Nat.cast_nonneg _)) ⟨y, hy, hyn, rfl⟩
        have h2 : energy (fun i j => (w i j : ℝ)) y =
            energy (fun i j => (w' i j : ℝ)) y + (ε : ℝ) * energy (k4W a b c d) y := by
          have := energy_add (fun i j => (w' i j : ℝ)) (fun i j => (ε : ℝ) * k4W a b c d i j) y
          have hsm : energy (fun i j => (ε : ℝ) * k4W a b c d i j) y =
              (ε : ℝ) * energy (k4W a b c d) y := by
            unfold energy; rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [← hsm, ← this]; congr 1; funext i j; exact hsplit i j
        have h3 := k4_le_six_on_two_row hσ h2row hab hbc hcd hy
        have h4 : energy (fun i j => (w i j : ℝ)) y / ∑ tab, (y tab) ^ 2 ≤
            energy (fun i j => (w' i j : ℝ)) y / ∑ tab, (y tab) ^ 2 + 6 * (ε : ℝ) := by
          rw [h2, div_le_iff₀ hpy]
          have : (energy (fun i j => (w' i j : ℝ)) y / ∑ tab, (y tab) ^ 2 + 6 * (ε : ℝ)) *
              ∑ tab, (y tab) ^ 2 =
              energy (fun i j => (w' i j : ℝ)) y + 6 * (ε : ℝ) * ∑ tab, (y tab) ^ 2 := by
            field_simp [hpy.ne']
          rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) ε]
        linarith
      rw [he_eq]
      nlinarith [sum_nonneg fun tab (_ : tab ∈ univ) => sq_nonneg (x tab),
        Nat.cast_nonneg (α := ℝ) ε]
    · push Not at hk4
      exact base w fun a b c d hab hbc hcd => by
        by_contra hc; push Not at hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
        exact absurd (hk4 a b c d hab hbc hcd (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2)
          (Nat.pos_of_ne_zero h3) (Nat.pos_of_ne_zero h4) (Nat.pos_of_ne_zero h5)) (by omega)

/-! Section 5: Remaining hypotheses and `theorem main` -/

/-- Remaining 2-row `σ`, `τ_0 = 3` cases, reduced to `K_4`-free `ℕ`-weighted graphs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (σ τ : Rows n), 5 ≤ n → isPartition σ → isPartition τ →
    (∀ i : Fin n, 2 ≤ i.val → σ i = 0) →
    (∀ i : Fin n, i.val = 0 → σ i ≤ n - 2) →
    (∀ i : Fin n, i.val = 0 → τ i = 3) →
    σ ≠ τ → dominates σ τ →
    ∀ w : Fin n → Fin n → ℕ,
      (∀ a b c d : Fin n, a < b → b < c → c < d →
        w a b = 0 ∨ w a c = 0 ∨ w a d = 0 ∨ w b c = 0 ∨ w b d = 0 ∨ w c d = 0) →
      (2 / 3 : ℝ) * minEigenvalue σ (fun i j => (w i j : ℝ)) ≤
        minEigenvalue τ (fun i j => (w i j : ℝ))

/-- Remaining 2-row `σ`, `4 ≤ τ_0 ≤ n - 2` cases, reduced to positive `ℕ`-weighted complete graphs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (σ τ : Rows n), 6 ≤ n → isPartition σ → isPartition τ →
    (∀ i : Fin n, 2 ≤ i.val → σ i = 0) →
    (∀ i : Fin n, i.val = 0 → σ i ≤ n - 2) →
    (∀ i : Fin n, i.val = 0 → 4 ≤ τ i ∧ τ i ≤ n - 2) →
    σ ≠ τ → dominates σ τ →
    ∀ w : Fin n → Fin n → ℕ, (∀ i j, i < j → 0 < w i j) →
      (2 / 3 : ℝ) * minEigenvalue σ (fun i j => (w i j : ℝ)) ≤
        minEigenvalue τ (fun i j => (w i j : ℝ))

/-- Remaining `≥ 3`-row `σ`, `3 ≤ τ_0 ≤ n - 2` cases, reduced to positive `ℕ`-weighted complete graphs. -/
def H3 : Prop :=
  ∀ (n : ℕ) (σ τ : Rows n), 6 ≤ n → isPartition σ → isPartition τ →
    (∃ i : Fin n, 2 ≤ i.val ∧ 0 < σ i) →
    (∀ i : Fin n, i.val = 0 → σ i ≤ n - 2) →
    (∀ i : Fin n, i.val = 0 → 3 ≤ τ i ∧ τ i ≤ n - 2) →
    σ ≠ τ → dominates σ τ →
    ∀ w : Fin n → Fin n → ℕ, (∀ i j, i < j → 0 < w i j) →
      (2 / 3 : ℝ) * minEigenvalue σ (fun i j => (w i j : ℝ)) ≤
        minEigenvalue τ (fun i j => (w i j : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2610_22151_R3.H3 := by
  intro h1 h2 h3 n σ τ hσ hτ hσ_nt dom hτ3 w hw
  by_cases hdiag : σ = τ
  · subst hdiag
    have hnn : 0 ≤ minEigenvalue σ w :=
      le_minEigenvalue_of_forall hσ w 0 fun x _ => by simpa using energy_nonneg w hw x
    linarith
  have hn2 : 2 ≤ n := by obtain ⟨i, hi, _⟩ := hσ_nt; omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hτ0_ge3 : 3 ≤ τ i0 := by
    obtain ⟨j, hj⟩ := hτ3
    exact le_trans hj (hτ.1 (Fin.le_def.mpr (Nat.zero_le _)))
  have hσ0_le : σ i0 ≤ n - 1 := by
    obtain ⟨j, hj, hjp⟩ := hσ_nt
    have hsub := add_sum_erase univ σ (mem_univ i0)
    have hle : σ j ≤ ∑ i ∈ univ.erase i0, σ i :=
      single_le_sum (f := σ) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, mem_univ j⟩)
    rw [hσ.2] at hsub; omega
  have hdom0 : τ i0 ≤ σ i0 := by
    have := dom 1
    have hf : univ.filter (fun i : Fin n => i.val < 1) = {i0} := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, i0, Fin.ext_iff]; omega
    rw [hf, sum_singleton, sum_singleton] at this; exact this
  have hσ0_ge3 : 3 ≤ σ i0 := le_trans hτ0_ge3 hdom0
  have hn4 : 4 ≤ n := by omega
  have hτ_nt : ∃ i : Fin n, 0 < i.val ∧ 0 < τ i := by
    by_contra hc; push Not at hc
    have hτ0_eq : τ i0 = n := by
      have hsub := add_sum_erase univ τ (mem_univ i0)
      have hz : ∑ i ∈ univ.erase i0, τ i = 0 :=
        sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hc i (by
          have hne := (mem_erase.mp hi).1
          exact Nat.pos_of_ne_zero fun h => hne (Fin.ext h)))
      rw [hτ.2, hz, add_zero] at hsub; exact hsub
    omega
  -- Aldous' spectral gap conjecture handles `σ 0 = n - 1` unconditionally with constant 1!
  by_cases hstd : σ i0 = n - 1
  · have hal := aldous_case hσ hτ ⟨i0, rfl, hstd⟩ hσ_nt hτ_nt w hw
    have hnn : 0 ≤ minEigenvalue σ w :=
      le_minEigenvalue_of_forall hσ w 0 fun x _ => by simpa using energy_nonneg w hw x
    linarith
  have hσ0_le2 : σ i0 ≤ n - 2 := by omega
  have hτ0_le2 : τ i0 ≤ n - 2 := le_trans hdom0 hσ0_le2
  have hn5 : 5 ≤ n := by omega
  have hσ0_arg : ∀ i : Fin n, i.val = 0 → σ i ≤ n - 2 := fun i hi => by
    rw [show i = i0 from Fin.ext hi]; exact hσ0_le2
  by_cases h3row : ∃ i : Fin n, 2 ≤ i.val ∧ 0 < σ i
  · have hn6 : 6 ≤ n := by
      by_contra hc
      have hn5' : n = 5 := by omega
      obtain ⟨j, hj, hjp⟩ := h3row
      have hσ0_eq : σ i0 = 3 := by omega
      have hσ_1 : σ i1 = 1 := by
        have h1 := add_sum_erase univ σ (mem_univ i0)
        have h2 := add_sum_erase (univ.erase i0) σ
          (mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega, mem_univ i1⟩)
        have hle : σ j ≤ ∑ x ∈ (univ.erase i0).erase i1, σ x :=
          single_le_sum (f := σ) (fun _ _ => Nat.zero_le _)
            (mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega,
              mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, mem_univ j⟩⟩)
        have hge : σ i1 ≥ 1 := le_trans hjp (hσ.1 (show i1 ≤ j from Fin.le_def.mpr (by dsimp [i1]; omega)))
        rw [hσ.2, hσ0_eq] at h1; omega
      have hdom1 : τ i0 + τ i1 ≤ σ i0 + σ i1 := by
        have := dom 2
        have hf : univ.filter (fun i : Fin n => i.val < 2) = {i0, i1} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
            i0, i1, Fin.ext_iff]; omega
        rw [hf, sum_pair (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega),
            sum_pair (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)] at this
        exact this
      have hτ0_eq : τ i0 = 3 := by omega
      have hτ1_eq : τ i1 = 1 := by
        obtain ⟨k, hk, hkp⟩ := hτ_nt
        have hge : 1 ≤ τ i1 := le_trans hkp (hτ.1 (show i1 ≤ k from Fin.le_def.mpr (by dsimp [i1]; omega)))
        omega
      apply hdiag; funext k
      have hk01 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by
        have := k.isLt; omega
      have hsum_s : ∀ f : Rows n, isPartition f → f i0 = 3 → f i1 = 1 →
          ∀ i : Fin n, 2 ≤ i.val → (i.val = 2 ∧ f i = 1 ∨ i.val ≥ 3 ∧ f i = 0) := by
        intro f hf hf0 hf1
        let i2 : Fin n := ⟨2, by omega⟩
        have hrest : ∑ x ∈ (univ.erase i0).erase i1, f x = 1 := by
          have ha := add_sum_erase univ f (mem_univ i0)
          have hb := add_sum_erase (univ.erase i0) f
            (mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega, mem_univ i1⟩)
          rw [hf.2, hf0] at ha; rw [hf1] at hb; omega
        have hi2_le : f i2 ≤ 1 := hrest ▸ single_le_sum (fun _ _ => Nat.zero_le _)
          (mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega,
            mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega, mem_univ i2⟩⟩)
        have hpos_ge2 : ∃ x : Fin n, 2 ≤ x.val ∧ 0 < f x := by
          by_contra hz; push Not at hz
          have : ∑ x ∈ (univ.erase i0).erase i1, f x = 0 := sum_eq_zero fun x hx =>
            Nat.eq_zero_of_le_zero (hz x (by
              have hne1 := (mem_erase.mp hx).1
              have hne0 := (mem_erase.mp (mem_erase.mp hx).2).1
              by_contra hlt
              have hx0 : x = i0 ∨ x = i1 := by
                have : x.val = 0 ∨ x.val = 1 := by omega
                rcases this with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext h)
              exact hx0.elim hne0 hne1))
          omega
        have hi2_eq : f i2 = 1 := by
          obtain ⟨x, hx, hxp⟩ := hpos_ge2
          have := le_trans hxp (hf.1 (show i2 ≤ x from Fin.le_def.mpr (by dsimp [i2]; omega))); omega
        intro i hi2
        by_cases h2 : i.val = 2
        · left; exact ⟨h2, by rw [show i = i2 from Fin.ext h2]; exact hi2_eq⟩
        · have hge3 : 3 ≤ i.val := by omega
          have hmem : i ∈ ((univ.erase i0).erase i1).erase i2 :=
            mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i2] at this; omega,
              mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega,
                mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, mem_univ _⟩⟩⟩
          have h0 : ∑ x ∈ ((univ.erase i0).erase i1).erase i2, f x = 0 := by
            have hc := add_sum_erase ((univ.erase i0).erase i1) f
              (mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega,
                mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega, mem_univ i2⟩⟩)
            omega
          right
          exact ⟨hge3, Nat.eq_zero_of_le_zero (h0 ▸ single_le_sum (fun _ _ => Nat.zero_le _) hmem)⟩
      have hss := hsum_s σ hσ hσ0_eq hσ_1
      have hst := hsum_s τ hτ hτ0_eq hτ1_eq
      rcases hk01 with h | h | h | h | h
      · rw [show k = i0 from Fin.ext h, hσ0_eq, hτ0_eq]
      · rw [show k = i1 from Fin.ext h, hσ_1, hτ1_eq]
      · rcases hss k (by omega) with ⟨_, hs⟩ | ⟨hg, _⟩ <;> rcases hst k (by omega) with ⟨_, ht⟩ | ⟨hg', _⟩ <;>
          first | rw [hs, ht] | omega
      · rcases hss k (by omega) with ⟨he, _⟩ | ⟨_, hs⟩ <;> rcases hst k (by omega) with ⟨he', _⟩ | ⟨_, ht⟩ <;>
          first | rw [hs, ht] | omega
      · rcases hss k (by omega) with ⟨he, _⟩ | ⟨_, hs⟩ <;> rcases hst k (by omega) with ⟨he', _⟩ | ⟨_, ht⟩ <;>
          first | rw [hs, ht] | omega
    exact integer_rates_gen hσ hτ w hw false fun a ha =>
      h3 n σ τ hn6 hσ hτ h3row hσ0_arg
        (fun i hi => ⟨by rw [show i = i0 from Fin.ext hi]; exact hτ0_ge3,
          by rw [show i = i0 from Fin.ext hi]; exact hτ0_le2⟩) hdiag dom a ha
  · push Not at h3row
    have h2row : ∀ i : Fin n, 2 ≤ i.val → σ i = 0 := fun i hi =>
      Nat.eq_zero_of_le_zero (h3row i hi)
    by_cases hτ3_eq : τ i0 = 3
    · refine integer_rates_gen hσ hτ w hw true fun a ha => ?_
      refine peel_k4 hσ hτ h2row (fun i => le_trans (hτ.1 (Fin.le_def.mpr (Nat.zero_le _))) hτ3_eq.le) a ?_
      intro w' hk4
      exact h1 n σ τ hn5 hσ hτ h2row hσ0_arg
        (fun i hi => by rw [show i = i0 from Fin.ext hi]; exact hτ3_eq)
        hdiag dom w' hk4
    · have hτ0_ge4 : 4 ≤ τ i0 := by omega
      have hn6 : 6 ≤ n := by omega
      exact integer_rates_gen hσ hτ w hw false fun a ha =>
        h2 n σ τ hn6 hσ hτ h2row hσ0_arg
          (fun i hi => ⟨by rw [show i = i0 from Fin.ext hi]; exact hτ0_ge4,
            by rw [show i = i0 from Fin.ext hi]; exact hτ0_le2⟩)
          hdiag dom a ha

end OMA.R_arxiv_2610_22151_R3_H3_R1
