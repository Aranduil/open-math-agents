import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- A direct cut-packing proof of the three-terminal projection bound.

open Finset

private theorem layers {n d : ℕ} (x : Fin n → Fin n → ℕ)
    (cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        d ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v)
    (g : Fin n → ℕ) (a b : Fin n) (zero : g b = 0) :
    d * g a ≤ ∑ u, ∑ v, (g u - g v) * x u v := by
  classical
  let L (k : ℕ) := Finset.univ.filter (fun v => k < g v)
  let charge (u v : Fin n) (k : ℕ) := if g v ≤ k ∧ k < g u then x u v else 0
  have level (k : ℕ) (hk : k ∈ Finset.range (g a)) :
      d ≤ ∑ u, ∑ v, charge u v k := by
    have ha : a ∈ L k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩
    have hb : b ∉ L k := by simp [L, zero]
    have prop : L k ≠ Finset.univ := by intro h; rw [h] at hb; exact hb (mem_univ _)
    apply le_trans (cut (L k) ⟨a,ha⟩ prop)
    apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ (L k)) (f := fun u => ∑ v, charge u v k))
    · apply Finset.sum_le_sum
      intro i hi
      simp only [L, mem_filter] at hi
      simp only [charge, hi.2, and_true]
      rw [← Finset.sum_filter]
      have h : Finset.univ \ L k = Finset.univ.filter (fun v => g v ≤ k) := by
        ext v
        simp [L]
      rw [h]
  calc
    d * g a = ∑ _k ∈ Finset.range (g a), d := by simp [Nat.mul_comm]
    _ ≤ ∑ k ∈ Finset.range (g a), ∑ u, ∑ v, charge u v k := Finset.sum_le_sum level
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro v _
      simp only [charge, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      rw [← Nat.card_Ico]
      apply Finset.card_le_card
      intro k hk
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2

private theorem balance {n d : ℕ} (x c w : Fin n → Fin n → ℕ)
    (out : ∀ u, (∑ v, x u v) = d) (inc : ∀ v, (∑ u, x u v) = d)
    (P : Fin n → ℤ) (hw : ∀ u v, (w u v : ℤ) ≤ c u v + P v - P u) :
    (∑ u, ∑ v, w u v * x u v) ≤ ∑ u, ∑ v, c u v * x u v := by
  have eq : (∑ u, ∑ v, P v * (x u v : ℤ)) = ∑ u, ∑ v, P u * (x u v : ℤ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, out, inc]
  have h : (∑ u, ∑ v, (w u v : ℤ) * x u v) ≤ ∑ u, ∑ v, (c u v : ℤ) * x u v := by
    calc
      _ ≤ ∑ u, ∑ v, ((c u v : ℤ) + P v - P u) * (x u v : ℤ) := by
        exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (hw u v) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [eq, add_sub_cancel_right]
  exact_mod_cast h

private theorem drop_le {r s t w : ℤ} (hw : 0 ≤ w) (h : t ≤ s + w) :
    (((r-s).toNat - (r-t).toNat : ℕ) : ℤ) ≤ w := by omega

private theorem pack {n d : ℕ} (x c : Fin n → Fin n → ℕ)
    (out : ∀ u, (∑ v, x u v) = d) (inc : ∀ v, (∑ u, x u v) = d)
    (cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        d ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v)
    (a b z : Fin n) (P : Fin n → ℤ) (A B Z : Fin n → ℕ)
    (ab : A b = 0) (bz : B z = 0) (za : Z a = 0)
    (disj : ∀ i, (B i = 0 ∧ Z i = 0) ∨ (A i = 0 ∧ Z i = 0) ∨ (A i = 0 ∧ B i = 0))
    (hA : ∀ i j, ((A i - A j : ℕ) : ℤ) ≤ c i j + P j - P i)
    (hB : ∀ i j, ((B i - B j : ℕ) : ℤ) ≤ c i j + P j - P i)
    (hZ : ∀ i j, ((Z i - Z j : ℕ) : ℤ) ≤ c i j + P j - P i) :
    d * (A a + B b + Z z) ≤ ∑ u, ∑ v, c u v * x u v := by
  let w (i j : Fin n) := (A i - A j) + (B i - B j) + (Z i - Z j)
  have hw (i j : Fin n) : (w i j : ℤ) ≤ c i j + P j - P i := by
    rcases disj i with ⟨hb,hz⟩ | ⟨ha,hz⟩ | ⟨ha,hb⟩
    · simpa [w,hb,hz] using hA i j
    · simpa [w,ha,hz] using hB i j
    · simpa [w,ha,hb] using hZ i j
  apply le_trans _ (balance x c w out inc P hw)
  simp only [w, add_mul, Finset.sum_add_distrib, mul_add]
  exact add_le_add (add_le_add (layers x cut A a b ab) (layers x cut B b z bz))
    (layers x cut Z z a za)

-- Pick the cheaper orientation. P is a lower envelope of three distance functions.
set_option maxHeartbeats 1300000 in
private theorem oriented {n d : ℕ} (x c : Fin n → Fin n → ℕ)
    (out : ∀ u, (∑ v, x u v) = d) (inc : ∀ v, (∑ u, x u v) = d)
    (cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        d ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v)
    (diag : ∀ u, c u u = 0) (tri : ∀ u v w, c u w ≤ c u v + c v w)
    (a b z : Fin n) (cheap : c a b + c b z + c z a ≤ c a z + c z b + c b a) :
    d * (c a b + c b z + c z a) ≤ ∑ u, ∑ v, c u v * x u v := by
  let pz := (c b a : ℤ) - c b z
  let pb := (c a z : ℤ) - c a b + pz
  let P (v : Fin n) := min (c v a : ℤ) (min (c v b + pb) (c v z + pz))
  have ta := tri b a z
  have tb := tri a b z
  have tz := tri b z a
  have pa : P a = 0 := by
    dsimp [P, pb, pz]
    rw [diag a]
    omega
  have pbb : P b = pb := by
    dsimp [P, pb, pz]
    rw [diag b]
    omega
  have pzz : P z = pz := by
    dsimp [P, pb, pz]
    rw [diag z]
    omega
  have lips (i j : Fin n) : 0 ≤ (c i j : ℤ) + P j - P i := by
    have := tri i j a
    have := tri i j b
    have := tri i j z
    dsimp [P]
    omega
  let G (k : ℤ) (p i : Fin n) := (k - ((c p i : ℤ) + P i)).toNat
  have decrease (k : ℤ) (p i j : Fin n) :
      ((G k p i - G k p j : ℕ) : ℤ) ≤ c i j + P j - P i := by
    apply drop_le (lips i j)
    have := tri p i j
    omega
  let A := G (c a b + pb) a
  let B := G (c b z + pz) b
  let Z := G (c z a) z
  have ab : A b = 0 := by simp [A, G, pbb]
  have bz : B z = 0 := by simp [B, G, pzz]
  have za : Z a = 0 := by simp [Z, G, pa]
  have disj (i : Fin n) :
      (B i = 0 ∧ Z i = 0) ∨ (A i = 0 ∧ Z i = 0) ∨ (A i = 0 ∧ B i = 0) := by
    rcases min_choice (c i a : ℤ) (min (c i b + pb) (c i z + pz)) with h|h
    · left
      have := tri b i a
      have := tri z i a
      change P i = _ at h
      dsimp [B,Z,G]
      rw [h]
      dsimp [pz]
      omega
    · change P i = _ at h
      rcases min_choice ((c i b : ℤ) + pb) (c i z + pz) with h'|h'
      · right; left
        have := tri a i b
        have := tri z i b
        dsimp [A,Z,G]
        rw [h,h']
        dsimp [pb,pz]
        omega
      · right; right
        have := tri a i z
        have := tri b i z
        dsimp [A,B,G]
        rw [h,h']
        dsimp [pb,pz]
        omega
  have total : A a + B b + Z z = c a b + c b z + c z a := by
    dsimp [A,B,Z,G]
    rw [diag a,diag b,diag z,pa,pbb,pzz]
    dsimp [pb,pz]
    omega
  rw [← total]
  exact pack x c out inc cut a b z P A B Z ab bz za disj
    (decrease _ _) (decrease _ _) (decrease _ _)

theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n d x c out inc cut diag tri a b z
  rcases le_total (c a b + c b z + c z a) (c a z + c z b + c b a) with h|h
  · rw [min_eq_left h]
    exact oriented x c out inc cut diag tri a b z h
  · rw [min_eq_right h]
    exact oriented x c out inc cut diag tri a z b h
