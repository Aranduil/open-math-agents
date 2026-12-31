import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R3

/-
Reduction of `CernyConjecture.cerny_conjecture.R3.H2.R3.H1` (small sets `2 ≤ |S| ≤ n / 2`
in the reset-distance one-sided cut formulation of the Černý conjecture for `n ≥ 7`).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. All Černý-satisfying reset-height functions (`h Finset.univ ≤ (n - 1)^2`), where
   `U = Finset.univ` directly satisfies `S.card < U.card` and `B U`.
2. Multi-step admissible pullback expansion from `S`: for any admissible word
   `w : List (Fin n → Fin n)` (`∀ f ∈ w, A f`), `h (w.foldr pre S) ≤ h S + w.length`,
   so whenever `S.card < (w.foldr pre S).card` and
   `w.length ≤ n * ((w.foldr pre S).card - S.card)` (in particular, any word of length `≤ n`
   strictly expanding `S`), `U = w.foldr pre S` unconditionally satisfies `B U`.
3. Multi-step admissible pullback expansion from `T`: whenever `T.card < (w.foldr pre T).card`
   and `h T + w.length ≤ h S + n * ((w.foldr pre T).card - T.card)` (for example, any word
   of length `≤ n + 2` achieving a jump of size `≥ 2` from `T`, or any 3-step expansion when
   `h T ≤ h S + n - 3`), `U = w.foldr pre T` unconditionally satisfies `B U`.

The surviving extremal obstruction is then split cleanly into the pair regime (`S.card = 2`,
where strict contraction forces `|pre f T| ≤ 1`) and the medium-set regime (`3 ≤ S.card`).
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3_H1_R1

open Finset

private lemma pre_image_subset {n : ℕ} (f : Fin n → Fin n) (X : Finset (Fin n)) :
    (univ.filter (fun i => f i ∈ X)).image f ⊆ X := by
  intro y hy
  rcases mem_image.mp hy with ⟨x, hx, rfl⟩
  exact (mem_filter.mp hx).2

private lemma h_pre_le {n : ℕ} (h : Finset (Fin n) → ℕ) (mon : Monotone h)
    (f : Fin n → Fin n) (hf : ∀ T, h T ≤ h (T.image f) + 1) (X : Finset (Fin n)) :
    h (univ.filter (fun i => f i ∈ X)) ≤ h X + 1 :=
  le_trans (hf _) (Nat.add_le_add_right (mon (pre_image_subset f X)) 1)

private lemma h_foldr_pre_le {n : ℕ} (h : Finset (Fin n) → ℕ) (mon : Monotone h)
    (w : List (Fin n → Fin n)) (hw : ∀ f ∈ w, ∀ T, h T ≤ h (T.image f) + 1)
    (X : Finset (Fin n)) :
    h (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) X) ≤ h X + w.length := by
  induction w with
  | nil => simp
  | cons f rest ih =>
    have hf : ∀ T, h T ≤ h (T.image f) + 1 := hw f List.mem_cons_self
    have hrest : ∀ g ∈ rest, ∀ T, h T ≤ h (T.image g) + 1 :=
      fun g hg => hw g (List.mem_cons_of_mem f hg)
    have h1 := h_pre_le h mon f hf (rest.foldr (fun g Y => univ.filter (fun i => g i ∈ Y)) X)
    have h2 := ih hrest
    simp only [List.foldr_cons, List.length_cons]
    omega

private lemma sq_sub_one_add_two_mul (n : ℕ) (hn : 1 ≤ n) :
    (n - 1) ^ 2 + 2 * n = 1 + n * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left, pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private lemma affordable_of_jump {n : ℕ} (h : Finset (Fin n) → ℕ) (S U : Finset (Fin n))
    (hBS : h S + 2 * n ≤ 1 + n * S.card) (hSU : S.card < U.card)
    (hjump : h U ≤ h S + n * (U.card - S.card)) :
    h U + 2 * n ≤ 1 + n * U.card := by
  have hmul : n * S.card + n * (U.card - S.card) = n * U.card := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hSU)]
  omega

/-- Extremal pair case (`|S| = 2`, `(n - 1)^2 < h univ`, and no budget-preserving multi-step
pullback expansion from `S` or `T`). -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    (n-1)^2 < h Finset.univ →
    let A := fun f : Fin n → Fin n => ∀ T, h T ≤ h (T.image f) + 1
    let B := fun S : Finset (Fin n) => h S + 2*n ≤ 1 + n*S.card
    let pre := fun (f : Fin n → Fin n) (T : Finset (Fin n)) => univ.filter (fun i => f i ∈ T)
    ∀ S T : Finset (Fin n), S.card = 2 → B S →
      T.card = 2 → h T ≤ h S + (n-2) →
      (∃ f, A f ∧ (pre f T).card ≤ 1) →
      (∀ f g, A f → A g → (pre g (pre f T)).card ≤ 2) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        w.length ≤ n * ((w.foldr pre S).card - 2) → (w.foldr pre S).card ≤ 2) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        h T + w.length ≤ h S + n * ((w.foldr pre T).card - 2) → (w.foldr pre T).card ≤ 2) →
      ∃ U : Finset (Fin n), 2 < U.card ∧ B U

/-- Extremal medium-set case (`3 ≤ |S| ≤ n / 2`, `(n - 1)^2 < h univ`, and no budget-preserving
multi-step pullback expansion from `S` or `T`). -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    (n-1)^2 < h Finset.univ →
    let A := fun f : Fin n → Fin n => ∀ T, h T ≤ h (T.image f) + 1
    let B := fun S : Finset (Fin n) => h S + 2*n ≤ 1 + n*S.card
    let pre := fun (f : Fin n → Fin n) (T : Finset (Fin n)) => univ.filter (fun i => f i ∈ T)
    ∀ S T : Finset (Fin n), 3 ≤ S.card → 2*S.card ≤ n → B S →
      T.card = S.card → h T ≤ h S + (n-2) →
      (∃ f, A f ∧ (pre f T).card < T.card) →
      (∀ f g, A f → A g → (pre g (pre f T)).card ≤ T.card) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        w.length ≤ n * ((w.foldr pre S).card - S.card) → (w.foldr pre S).card ≤ S.card) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        h T + w.length ≤ h S + n * ((w.foldr pre T).card - T.card) →
        (w.foldr pre T).card ≤ T.card) →
      ∃ U : Finset (Fin n), S.card < U.card ∧ B U

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3.H1 := by
  intro h1 h2 n hn h zero mon bd step rank
  dsimp only
  intro S T hS2 hShalf hBS hTS hTh hshrink hpair
  by_cases hcerny : h Finset.univ ≤ (n - 1) ^ 2
  · refine ⟨Finset.univ, ?_, ?_⟩
    · simp only [Finset.card_univ, Fintype.card_fin]
      omega
    · simp only [Finset.card_univ, Fintype.card_fin]
      have heq := sq_sub_one_add_two_mul n (by omega)
      omega
  have hgt : (n - 1) ^ 2 < h Finset.univ := Nat.lt_of_not_ge hcerny
  by_cases hSexp : ∃ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) ∧
      w.length ≤ n * ((w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) S).card - S.card) ∧
      S.card < (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) S).card
  · rcases hSexp with ⟨w, hw, hlen, hlt⟩
    let U := w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) S
    have hUle : h U ≤ h S + w.length := h_foldr_pre_le h mon w hw S
    exact ⟨U, hlt, affordable_of_jump h S U hBS hlt (le_trans hUle (Nat.add_le_add_left hlen _))⟩
  have hnoS : ∀ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
      w.length ≤ n * ((w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) S).card - S.card) →
      (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) S).card ≤ S.card := by
    intro w hw hlen
    by_contra hlt
    exact hSexp ⟨w, hw, hlen, Nat.lt_of_not_ge hlt⟩
  by_cases hTexp : ∃ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) ∧
      h T + w.length ≤ h S + n * ((w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) T).card - T.card) ∧
      T.card < (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) T).card
  · rcases hTexp with ⟨w, hw, hlen, hlt⟩
    let U := w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) T
    have hUle : h U ≤ h T + w.length := h_foldr_pre_le h mon w hw T
    change T.card < U.card at hlt
    have hSU : S.card < U.card := by omega
    have hjump : h U ≤ h S + n * (U.card - S.card) := by
      have hsub : U.card - T.card = U.card - S.card := by omega
      change h T + w.length ≤ h S + n * (U.card - T.card) at hlen
      rw [hsub] at hlen
      omega
    exact ⟨U, hSU, affordable_of_jump h S U hBS hSU hjump⟩
  have hnoT : ∀ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
      h T + w.length ≤ h S + n * ((w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) T).card - T.card) →
      (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) T).card ≤ T.card := by
    intro w hw hlen
    by_contra hlt
    exact hTexp ⟨w, hw, hlen, Nat.lt_of_not_ge hlt⟩
  by_cases hcard2 : S.card = 2
  · have hT2 : T.card = 2 := by omega
    have hshrink1 : ∃ f : Fin n → Fin n,
        (∀ U, h U ≤ h (U.image f) + 1) ∧ (univ.filter (fun i => f i ∈ T)).card ≤ 1 := by
      rcases hshrink with ⟨f, hf, hlt⟩
      exact ⟨f, hf, by omega⟩
    have hpair2 : ∀ f g : Fin n → Fin n,
        (∀ U, h U ≤ h (U.image f) + 1) → (∀ U, h U ≤ h (U.image g) + 1) →
        (univ.filter (fun i => g i ∈ univ.filter (fun i => f i ∈ T))).card ≤ 2 := by
      intro f g hf hg
      have := hpair f g hf hg
      omega
    have hnoS2 : ∀ w : List (Fin n → Fin n),
        (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
        w.length ≤ n * ((w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) S).card - 2) →
        (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) S).card ≤ 2 := by
      intro w hw hlen
      rw [← hcard2] at hlen ⊢
      exact hnoS w hw hlen
    have hnoT2 : ∀ w : List (Fin n → Fin n),
        (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
        h T + w.length ≤ h S + n * ((w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) T).card - 2) →
        (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) T).card ≤ 2 := by
      intro w hw hlen
      rw [← hT2] at hlen ⊢
      exact hnoT w hw hlen
    obtain ⟨U, hU2, hBU⟩ := h1 n hn h zero mon bd step rank hgt S T hcard2 hBS hT2 hTh
      hshrink1 hpair2 hnoS2 hnoT2
    exact ⟨U, by omega, hBU⟩
  · exact h2 n hn h zero mon bd step rank hgt S T (by omega) hShalf hBS hTS hTh
      hshrink hpair hnoS hnoT

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3_H1_R1
