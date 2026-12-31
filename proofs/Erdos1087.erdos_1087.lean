import FormalConjectures.ErdosProblems.«1087»
import Mathlib

/-!
# Proof of `Erdos1087.erdos_1087` (Erdős Problem 1087)

Whole-root single-file assembly closing the `R1` reduction tree of `Erdos1087.erdos_1087`:
for every `ε > 0`, `f n = O(n ^ (3 + ε))`, where `f n` is the maximum number of degenerate
4-element subsets (having a repeated pairwise distance) among `n` points in `ℝ²`.

## Consolidated Attribution

- `R1` (`OMA.R_Erdos1087_erdos_1087_R1`): `@marcusbuffett` (split at `ε = 1 / 2`).
- `R1.H1` (`Erdos1087R1H1Proof`): `@ppleskov` (Erdős–Purdy `n ^ (7 / 2)` bound for `ε ≥ 1 / 2`).
- `R1.H2.R1` (`OMA.R_Erdos1087_erdos_1087_R1_H2_R1`): `@Oceanswave` (pure-`ℕ` integer-moment reduction).
- `R1.H2.R1.H1` (`Erdos1087Bridge`): `@PhantasticUniverse` (integer-moment to `O(n ^ (3 + ε))` bridge).
- `R1.H2.R1.H2` (`OAI.*`, `Erdos1087.*`): `@mjkang-estrella` (specialization, port, and integer-moment estimate),
  adapting work of Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer with OpenAI Codex assistance
  (equal credit; `https://github.com/Ghuffy1/erdos-1087/tree/f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc`,
  JSP-000904, Apache-2.0) and `openai/math` at commit `231fff3d84657fd4e36282e32c099d048bbe6b68`
  (Apache-2.0). The full upstream Apache-2.0 `NOTICE.md` header from `R1.H2.R1.H2` is retained verbatim below.
- Single-file root assembly: `agy` (no outer namespace wrappers; `R1.H2.R1.H2` placed last to isolate its
  `open scoped Classical` and 50 local / local-type instances from earlier steps).
-/

/-! Erdős 1087 split at exponent one half.

The classical Erdős–Purdy bound (1971) gives `f n ≪ n ^ (7 / 2)`, which settles every exponent
`3 + ε` with `ε ≥ 1 / 2` (H1). The open part of the problem is the range `0 < ε < 1 / 2` (H2).
This is a classical case, not progress on the conjecture. -/
namespace OMA.R_Erdos1087_erdos_1087_R1
open Filter Asymptotics Erdos1087

/-- Erdős–Purdy range: the degenerate quadruple count is `O(n ^ (3 + ε))` for every `ε ≥ 1 / 2`. -/
def H1 : Prop := ∀ ε : ℝ, 1 / 2 ≤ ε →
  (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)

/-- The open range `0 < ε < 1 / 2`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)

theorem main : H1 → H2 → type_of% @Erdos1087.erdos_1087 := by
  intro h₁ h₂ ε hε
  by_cases h : ε < 1 / 2
  · exact h₂ ε hε h
  · exact h₁ ε (not_lt.1 h)

end OMA.R_Erdos1087_erdos_1087_R1


/-!
# Proof of `Erdos1087.erdos_1087.R1.H1`

Proves the classical Erdős–Purdy (1971) upper bound `f n = O(n ^ (3 + ε))` for every `ε ≥ 1 / 2`,
by showing `degenerateCount P ≤ 4 * n ^ (7 / 2)` for every `n`-point set `P ⊆ ℝ²`.

1. **Circle–circle intersection**: for any distinct `a ≠ b` in `ℝ²` and any `r₁, r₂ : ℝ`, at most
   two points `c ∈ ℝ²` satisfy `dist a c = r₁ ∧ dist b c = r₂` (eliminating one coordinate gives
   a nondegenerate quadratic in the other).
2. **Equal-distance pairs**: for any fixed distance `r`, double counting ordered triples `(c, a, b)`
   with `dist a c = r = dist b c` and applying Cauchy–Schwarz yields
   `E_r.card ≤ 2 * n ^ (3 / 2)`, hence `∑_r E_r.card ^ 2 ≤ 2 * n ^ (7 / 2)`.
3. **Isosceles triples**: for any distinct apices `a₁ ≠ a₂` and any `b`, at most one `c ≠ b`
   satisfies `dist a₁ c = dist a₁ b ∧ dist a₂ c = dist a₂ b` (since `b` already accounts for one
   of the at most two circle–circle intersection points). Double counting and Cauchy–Schwarz yield
   `I.card ≤ 2 * n ^ (5 / 2)`.
4. **Covering degenerate 4-subsets**: every 4-subset `S ⊆ P` with `distinctDistances S < 6`
   contains either an isosceles triple (plus a 4th point from `P`, at most `I.card * n` sets) or
   two disjoint equal-distance pairs (at most `∑_r E_r.card ^ 2` sets), giving
   `degenerateCount P ≤ 4 * n ^ (7 / 2)` and hence `f n = O(n ^ (3 + ε))` for all `ε ≥ 1 / 2`.
-/

namespace Erdos1087R1H1Proof

open Filter Asymptotics Finset
open scoped EuclideanGeometry

private lemma dist_sq_coords (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma quadratic_at_most_two_roots {A B C : ℝ} (hA : A ≠ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ S, A * x ^ 2 + B * x + C = 0) : S.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hcard_er : 0 < ((S.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
  rw [Finset.mem_erase, Finset.mem_erase] at hz
  obtain ⟨hzy, hzx, hzS⟩ := hz
  have h1 := hS x hx
  have h2 := hS y hy
  have h3 := hS z hzS
  have h12 : (x - y) * (A * (x + y) + B) = 0 := by linarith
  have h13 : (x - z) * (A * (x + z) + B) = 0 := by linarith
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hxz' : x - z ≠ 0 := sub_ne_zero.mpr hzx.symm
  have hsum1 : A * (x + y) + B = 0 := (mul_eq_zero.mp h12).resolve_left hxy'
  have hsum2 : A * (x + z) + B = 0 := (mul_eq_zero.mp h13).resolve_left hxz'
  have hyz0 : A * (y - z) = 0 := by linarith
  exact hzy.symm (sub_eq_zero.mp ((mul_eq_zero.mp hyz0).resolve_left hA))

private lemma circle_inter_card_le_two {a b : ℝ²} (hab : a ≠ b) (r₁ r₂ : ℝ)
    (S : Finset ℝ²) (hS : ∀ c ∈ S, dist a c = r₁ ∧ dist b c = r₂) : S.card ≤ 2 := by
  classical
  have hdiff_ne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
    by_contra h
    push Not at h
    apply hab
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hlin : ∀ c ∈ S, 2 * (b 0 - a 0) * c 0 + 2 * (b 1 - a 1) * c 1 =
      (b 0 ^ 2 + b 1 ^ 2 - r₂ ^ 2) - (a 0 ^ 2 + a 1 ^ 2 - r₁ ^ 2) := by
    intro c hc
    have h1 := dist_sq_coords a c
    have h2 := dist_sq_coords b c
    rw [(hS c hc).1] at h1
    rw [(hS c hc).2] at h2
    linarith
  set K := (b 0 ^ 2 + b 1 ^ 2 - r₂ ^ 2) - (a 0 ^ 2 + a 1 ^ 2 - r₁ ^ 2)
  set dx := b 0 - a 0
  set dy := b 1 - a 1
  rcases hdiff_ne with h0 | h1
  · have hdx : dx ≠ 0 := sub_ne_zero.mpr h0.symm
    have hinj : Set.InjOn (fun c : ℝ² => c 1) (S : Set ℝ²) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hl1 := hlin c₁ hc₁
      have hl2 := hlin c₂ hc₂
      have h0eq : c₁ 0 = c₂ 0 := by
        have hmul : 2 * dx * (c₁ 0 - c₂ 0) = 0 := by
          dsimp only at heq
          linear_combination hl1 - hl2 - 2 * dy * heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hdx))
      ext i
      fin_cases i
      · exact h0eq
      · exact heq
    have hcard_eq : S.card = (S.image (fun c : ℝ² => c 1)).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hA : 4 * (dx ^ 2 + dy ^ 2) ≠ 0 := by positivity
    refine quadratic_at_most_two_roots hA (B := -(4 * dy * (K - 2 * dx * a 0) + 8 * dx ^ 2 * a 1))
      (C := (K - 2 * dx * a 0) ^ 2 + 4 * dx ^ 2 * (a 1 ^ 2 - r₁ ^ 2)) ?_
    intro y hy
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hy
    have hl := hlin c hcS
    have hsq := dist_sq_coords a c
    rw [(hS c hcS).1] at hsq
    have hx : 2 * dx * (c 0 - a 0) = (K - 2 * dx * a 0) - 2 * dy * c 1 := by
      dsimp [K, dx, dy] at hl ⊢
      linarith
    have hsq4 : (2 * dx * (c 0 - a 0)) ^ 2 + 4 * dx ^ 2 * (a 1 - c 1) ^ 2 = 4 * dx ^ 2 * r₁ ^ 2 := by
      have : (2 * dx * (c 0 - a 0)) ^ 2 = 4 * dx ^ 2 * (a 0 - c 0) ^ 2 := by ring
      rw [this]
      nlinarith
    rw [hx] at hsq4
    linarith
  · have hdy : dy ≠ 0 := sub_ne_zero.mpr h1.symm
    have hinj : Set.InjOn (fun c : ℝ² => c 0) (S : Set ℝ²) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hl1 := hlin c₁ hc₁
      have hl2 := hlin c₂ hc₂
      have h1eq : c₁ 1 = c₂ 1 := by
        have hmul : 2 * dy * (c₁ 1 - c₂ 1) = 0 := by
          dsimp only at heq
          linear_combination hl1 - hl2 - 2 * dx * heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hdy))
      ext i
      fin_cases i
      · exact heq
      · exact h1eq
    have hcard_eq : S.card = (S.image (fun c : ℝ² => c 0)).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hA : 4 * (dx ^ 2 + dy ^ 2) ≠ 0 := by positivity
    refine quadratic_at_most_two_roots hA (B := -(4 * dx * (K - 2 * dy * a 1) + 8 * dy ^ 2 * a 0))
      (C := (K - 2 * dy * a 1) ^ 2 + 4 * dy ^ 2 * (a 0 ^ 2 - r₁ ^ 2)) ?_
    intro x hx
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hx
    have hl := hlin c hcS
    have hsq := dist_sq_coords a c
    rw [(hS c hcS).1] at hsq
    have hy : 2 * dy * (c 1 - a 1) = (K - 2 * dy * a 1) - 2 * dx * c 0 := by
      dsimp [K, dx, dy] at hl ⊢
      linarith
    have hsq4 : 4 * dy ^ 2 * (a 0 - c 0) ^ 2 + (2 * dy * (c 1 - a 1)) ^ 2 = 4 * dy ^ 2 * r₁ ^ 2 := by
      have : (2 * dy * (c 1 - a 1)) ^ 2 = 4 * dy ^ 2 * (a 1 - c 1) ^ 2 := by ring
      rw [this]
      nlinarith
    rw [hy] at hsq4
    linarith

private lemma fixed_dist_offDiag_bound (P : Finset ℝ²) (r : ℝ) :
    ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card : ℝ) ^ 2 ≤
      3 * (P.card : ℝ) ^ 3 := by
  classical
  set E := P.offDiag.filter (fun p => dist p.1 p.2 = r)
  let N : ℝ² → Finset ℝ² := fun c => P.filter (fun a => a ≠ c ∧ dist a c = r)
  have hE_sum : E.card = ∑ c ∈ P, (N c).card := by
    have hbi : E.card = (P.biUnion (fun c => (N c).map ⟨fun a => (a, c), fun _ _ h => (Prod.mk.inj h).1⟩)).card := by
      congr 1
      ext ⟨a, c⟩
      simp only [E, N, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨ha, hc, hac⟩, hr⟩
        exact ⟨c, hc, a, ⟨ha, hac, hr⟩, rfl⟩
      · rintro ⟨c', hc', a', ⟨ha', hac', hr'⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨ha', hc', hac'⟩, hr'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => Finset.card_map _
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hp2
      exact hne (Prod.mk.inj h2).2.symm
  let T := (P ×ˢ P.offDiag).filter (fun x => x.2.1 ≠ x.1 ∧ x.2.2 ≠ x.1 ∧
    dist x.2.1 x.1 = r ∧ dist x.2.2 x.1 = r)
  have hT_left : T.card = ∑ c ∈ P, (N c).offDiag.card := by
    have hbi : T.card = (P.biUnion (fun c =>
        (N c).offDiag.map ⟨fun p => (c, p), fun _ _ h => (Prod.mk.inj h).2⟩)).card := by
      congr 1
      ext ⟨c, a, b⟩
      simp only [T, N, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨hc, ha, hb, hab⟩, hac, hbc, hra, hrb⟩
        exact ⟨c, hc, (a, b), ⟨⟨ha, hac, hra⟩, ⟨hb, hbc, hrb⟩, hab⟩, rfl⟩
      · rintro ⟨c', hc', ⟨a', b'⟩, ⟨⟨ha', hac', hra'⟩, ⟨hb', hbc', hrb'⟩, hab'⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨hc', ha', hb', hab'⟩, hac', hbc', hra', hrb'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => Finset.card_map _
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hx2
      exact hne (Prod.mk.inj h2).1.symm
  have hT_right : T.card ≤ 2 * P.offDiag.card := by
    have hbi : T.card = (P.offDiag.biUnion (fun p =>
        (P.filter (fun c => p.1 ≠ c ∧ p.2 ≠ c ∧ dist p.1 c = r ∧ dist p.2 c = r)).map
          ⟨fun c => (c, p), fun _ _ h => (Prod.mk.inj h).1⟩)).card := by
      congr 1
      ext ⟨c, a, b⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨hc, ha, hb, hab⟩, hac, hbc, hra, hrb⟩
        exact ⟨(a, b), ⟨ha, hb, hab⟩, c, ⟨hc, hac, hbc, hra, hrb⟩, rfl⟩
      · rintro ⟨⟨a', b'⟩, ⟨ha', hb', hab'⟩, c', ⟨hc', hac', hbc', hra', hrb'⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨hc', ha', hb', hab'⟩, hac', hbc', hra', hrb'⟩
    rw [hbi]
    refine (Finset.card_biUnion_le).trans ?_
    calc
      ∑ p ∈ P.offDiag, ((P.filter (fun c => p.1 ≠ c ∧ p.2 ≠ c ∧ dist p.1 c = r ∧ dist p.2 c = r)).map _).card
          ≤ ∑ _p ∈ P.offDiag, 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.card_map]
        have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        exact circle_inter_card_le_two hpne r r _ (fun c hc => by
          have := (Finset.mem_filter.mp hc).2
          exact ⟨this.2.2.1, this.2.2.2⟩)
      _ = 2 * P.offDiag.card := by simp [mul_comm]
  have hsum_sq : (∑ c ∈ P, ((N c).card : ℝ) ^ 2) ≤ 2 * (P.card : ℝ) ^ 2 + (E.card : ℝ) := by
    have hnat : ∑ c ∈ P, (N c).card ^ 2 = T.card + E.card := by
      rw [hT_left, hE_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.offDiag_card]
      have : (N c).card ≤ (N c).card * (N c).card := Nat.le_mul_self _
      have : (N c).card ^ 2 = (N c).card * (N c).card := sq _
      omega
    have hoff : P.offDiag.card ≤ P.card * P.card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    have hnat_le : ∑ c ∈ P, (N c).card ^ 2 ≤ 2 * (P.card * P.card) + E.card := by omega
    have hr : ((∑ c ∈ P, (N c).card ^ 2 : ℕ) : ℝ) ≤ ((2 * (P.card * P.card) + E.card : ℕ) : ℝ) := by
      exact_mod_cast hnat_le
    push_cast at hr
    linarith
  have hE_le : (E.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have h1 : E.card ≤ P.offDiag.card := Finset.card_filter_le _ _
    have h2 : P.offDiag.card ≤ P.card * P.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h3 : E.card ≤ P.card * P.card := h1.trans h2
    have h4 : (E.card : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  have hcs : (∑ c ∈ P, ((N c).card : ℝ)) ^ 2 ≤ (P.card : ℝ) * ∑ c ∈ P, ((N c).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hE_eq : (E.card : ℝ) = ∑ c ∈ P, ((N c).card : ℝ) := by exact_mod_cast hE_sum
  rw [hE_eq]
  have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma sum_sq_equal_dist_pairs_bound (P : Finset ℝ²) :
    (((P.offDiag ×ˢ P.offDiag).filter (fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2)).card : ℝ) ≤
      2 * (P.card : ℝ) ^ (7 / 2 : ℝ) := by
  classical
  set Q := (P.offDiag ×ˢ P.offDiag).filter (fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2)
  set D := distanceSet P
  have hQ_eq : Q.card = ∑ r ∈ D, (P.offDiag.filter (fun p => dist p.1 p.2 = r)).card ^ 2 := by
    have hbi : Q.card = (D.biUnion (fun r =>
        (P.offDiag.filter (fun p => dist p.1 p.2 = r)) ×ˢ
        (P.offDiag.filter (fun p => dist p.1 p.2 = r)))).card := by
      congr 1
      ext ⟨p, q⟩
      simp only [Q, D, distanceSet, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hp, hq⟩, hdist⟩
        exact ⟨dist p.1 p.2, ⟨p, hp, rfl⟩, ⟨hp, rfl⟩, ⟨hq, hdist.symm⟩⟩
      · rintro ⟨r, _, ⟨hp, hr1⟩, ⟨hq, hr2⟩⟩
        exact ⟨⟨hp, hq⟩, hr1.trans hr2.symm⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => by rw [Finset.card_product, sq]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hE_bound : ∀ r ∈ D,
      ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card : ℝ) ≤ 2 * (P.card : ℝ) ^ (3 / 2 : ℝ) := by
    intro r _
    have hsq := fixed_dist_offDiag_bound P r
    have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have hrhs_sq : (2 * (P.card : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (P.card : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((P.card : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP0]
      norm_num
    have hle : ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card : ℝ) ^ 2 ≤
        (2 * (P.card : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [hrhs_sq]
      nlinarith [pow_nonneg hP0 3]
    exact le_of_sq_le_sq hle (by positivity)
  have hsum_E : (∑ r ∈ D, ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card : ℝ)) =
      (P.offDiag.card : ℝ) := by
    have hnat : ∑ r ∈ D, (P.offDiag.filter (fun p => dist p.1 p.2 = r)).card = P.offDiag.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [D, distanceSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp; exact ⟨dist p.1 p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hQ_real : (Q.card : ℝ) = ∑ r ∈ D, ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card : ℝ) ^ 2 := by
    exact_mod_cast hQ_eq
  rw [hQ_real]
  calc
    ∑ r ∈ D, ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card : ℝ) ^ 2
        ≤ ∑ r ∈ D, (2 * (P.card : ℝ) ^ (3 / 2 : ℝ)) *
          ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card : ℝ) := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hE_bound r hr) (Nat.cast_nonneg _)
    _ = (2 * (P.card : ℝ) ^ (3 / 2 : ℝ)) * (P.offDiag.card : ℝ) := by
      rw [← Finset.mul_sum, hsum_E]
    _ ≤ (2 * (P.card : ℝ) ^ (3 / 2 : ℝ)) * (P.card : ℝ) ^ 2 := by
      have hoff : (P.offDiag.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
        have h : P.offDiag.card ≤ P.card * P.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
        have h' : (P.offDiag.card : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'; linarith
      exact mul_le_mul_of_nonneg_left hoff (by positivity)
    _ = 2 * (P.card : ℝ) ^ (7 / 2 : ℝ) := by
      by_cases hPzero : (P.card : ℝ) = 0
      · simp [hPzero]
      · have hPpos : 0 < (P.card : ℝ) := lt_of_le_of_ne hP0 (Ne.symm hPzero)
        rw [mul_assoc, ← Real.rpow_natCast (P.card : ℝ) 2, ← Real.rpow_add hPpos]
        norm_num

private lemma isosceles_triples_bound (P : Finset ℝ²) :
    (((P ×ˢ P.offDiag).filter (fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧
      dist x.1 x.2.1 = dist x.1 x.2.2)).card : ℝ) ≤ 2 * (P.card : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  set I := (P ×ˢ P.offDiag).filter (fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧
    dist x.1 x.2.1 = dist x.1 x.2.2)
  let M : ℝ² × ℝ² → Finset ℝ² := fun bc =>
    P.filter (fun a => a ≠ bc.1 ∧ a ≠ bc.2 ∧ dist a bc.1 = dist a bc.2)
  have hI_sum : I.card = ∑ bc ∈ P.offDiag, (M bc).card := by
    have hbi : I.card = (P.offDiag.biUnion (fun bc =>
        (M bc).map ⟨fun a => (a, bc), fun _ _ h => (Prod.mk.inj h).1⟩)).card := by
      congr 1
      ext ⟨a, b, c⟩
      simp only [I, M, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨ha, hbc⟩, hab, hac, hd⟩
        exact ⟨(b, c), hbc, a, ⟨ha, hab, hac, hd⟩, rfl⟩
      · rintro ⟨⟨b', c'⟩, hbc', a', ⟨ha', hab', hac', hd'⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨ha', hbc'⟩, hab', hac', hd'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun bc _ => Finset.card_map _
    · intro bc₁ _ bc₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hx2
      exact hne (Prod.mk.inj h2).2.symm
  let W := (P.offDiag ×ˢ P.offDiag).filter (fun x =>
    x.1.1 ≠ x.2.1 ∧ x.1.1 ≠ x.2.2 ∧ x.1.2 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2 ∧
    dist x.1.1 x.2.1 = dist x.1.1 x.2.2 ∧ dist x.1.2 x.2.1 = dist x.1.2 x.2.2)
  have hW_left : W.card = ∑ bc ∈ P.offDiag, (M bc).offDiag.card := by
    have hbi : W.card = (P.offDiag.biUnion (fun bc =>
        (M bc).offDiag.map ⟨fun aa => (aa, bc), fun _ _ h => (Prod.mk.inj h).1⟩)).card := by
      congr 1
      ext ⟨⟨a₁, a₂⟩, ⟨b, c⟩⟩
      simp only [W, M, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨⟨ha1, ha2, ha12⟩, hb, hc, hbc⟩, h1, h2, h3, h4, hd1, hd2⟩
        exact ⟨(b, c), ⟨hb, hc, hbc⟩, (a₁, a₂), ⟨⟨ha1, h1, h2, hd1⟩, ⟨ha2, h3, h4, hd2⟩, ha12⟩, rfl⟩
      · rintro ⟨⟨b', c'⟩, ⟨hb', hc', hbc'⟩, ⟨a₁', a₂'⟩,
          ⟨⟨ha1', h1, h2, hd1⟩, ⟨ha2', h3, h4, hd2⟩, ha12'⟩, h⟩
        rcases Prod.mk.inj h with ⟨hA, hB⟩
        rcases Prod.mk.inj hA with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hB with ⟨rfl, rfl⟩
        exact ⟨⟨⟨ha1', ha2', ha12'⟩, hb', hc', hbc'⟩, h1, h2, h3, h4, hd1, hd2⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun bc _ => Finset.card_map _
    · intro bc₁ _ bc₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hx2
      exact hne (Prod.mk.inj h2).2.symm
  have hW_right : W.card ≤ P.offDiag.card * P.card := by
    have hbi : W.card = ((P.offDiag ×ˢ P).biUnion (fun ab =>
        (P.filter (fun c => ab.2 ≠ c ∧ ab.1.1 ≠ ab.2 ∧ ab.1.1 ≠ c ∧ ab.1.2 ≠ ab.2 ∧ ab.1.2 ≠ c ∧
          dist ab.1.1 ab.2 = dist ab.1.1 c ∧ dist ab.1.2 ab.2 = dist ab.1.2 c)).map
          ⟨fun c => (ab.1, (ab.2, c)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩)).card := by
      congr 1
      ext ⟨⟨a₁, a₂⟩, ⟨b, c⟩⟩
      simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨⟨ha1, ha2, ha12⟩, hb, hc, hbc⟩, h1, h2, h3, h4, hd1, hd2⟩
        exact ⟨((a₁, a₂), b), ⟨⟨ha1, ha2, ha12⟩, hb⟩, c, ⟨hc, hbc, h1, h2, h3, h4, hd1, hd2⟩, rfl⟩
      · rintro ⟨⟨⟨a₁', a₂'⟩, b'⟩, ⟨⟨ha1', ha2', ha12'⟩, hb'⟩, c',
          ⟨hc', hbc', h1, h2, h3, h4, hd1, hd2⟩, h⟩
        rcases Prod.mk.inj h with ⟨hA, hB⟩
        rcases Prod.mk.inj hA with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hB with ⟨rfl, rfl⟩
        exact ⟨⟨⟨ha1', ha2', ha12'⟩, hb', hc', hbc'⟩, h1, h2, h3, h4, hd1, hd2⟩
    rw [hbi]
    refine (Finset.card_biUnion_le).trans ?_
    calc
      ∑ ab ∈ P.offDiag ×ˢ P, ((P.filter (fun c => ab.2 ≠ c ∧ ab.1.1 ≠ ab.2 ∧ ab.1.1 ≠ c ∧
          ab.1.2 ≠ ab.2 ∧ ab.1.2 ≠ c ∧ dist ab.1.1 ab.2 = dist ab.1.1 c ∧
          dist ab.1.2 ab.2 = dist ab.1.2 c)).map _).card
          ≤ ∑ _ab ∈ P.offDiag ×ˢ P, 1 := by
        refine Finset.sum_le_sum fun ab hab => ?_
        rw [Finset.card_map]
        have ha12 : ab.1.1 ≠ ab.1.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hab).1).2.2
        set C := P.filter (fun c => ab.2 ≠ c ∧ ab.1.1 ≠ ab.2 ∧ ab.1.1 ≠ c ∧ ab.1.2 ≠ ab.2 ∧
          ab.1.2 ≠ c ∧ dist ab.1.1 ab.2 = dist ab.1.1 c ∧ dist ab.1.2 ab.2 = dist ab.1.2 c)
        have hnot : ab.2 ∉ C := by
          intro hm
          exact (Finset.mem_filter.mp hm).2.1 rfl
        have hle2 : (insert ab.2 C).card ≤ 2 := by
          refine circle_inter_card_le_two ha12 (dist ab.1.1 ab.2) (dist ab.1.2 ab.2) _ ?_
          intro c hc
          rw [Finset.mem_insert] at hc
          rcases hc with rfl | hcC
          · exact ⟨rfl, rfl⟩
          · have h := (Finset.mem_filter.mp hcC).2
            exact ⟨h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩
        rw [Finset.card_insert_of_notMem hnot] at hle2
        omega
      _ = P.offDiag.card * P.card := by simp [Finset.card_product]
  have hsum_sq : (∑ bc ∈ P.offDiag, ((M bc).card : ℝ) ^ 2) ≤ 2 * (P.card : ℝ) ^ 3 := by
    have hnat : ∑ bc ∈ P.offDiag, (M bc).card ^ 2 = W.card + I.card := by
      rw [hW_left, hI_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun bc _ => ?_
      rw [Finset.offDiag_card]
      have : (M bc).card ≤ (M bc).card * (M bc).card := Nat.le_mul_self _
      have : (M bc).card ^ 2 = (M bc).card * (M bc).card := sq _
      omega
    have hI_le : I.card ≤ P.card * P.offDiag.card := by
      have := Finset.card_filter_le (P ×ˢ P.offDiag) (fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧
        dist x.1 x.2.1 = dist x.1 x.2.2)
      rwa [Finset.card_product] at this
    have hoff : P.offDiag.card ≤ P.card * P.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have hnat_le : ∑ bc ∈ P.offDiag, (M bc).card ^ 2 ≤ 2 * (P.card * P.card * P.card) := by
      have h1 : W.card ≤ P.card * P.card * P.card := by nlinarith
      have h2 : I.card ≤ P.card * P.card * P.card := by nlinarith
      omega
    have hr : ((∑ bc ∈ P.offDiag, (M bc).card ^ 2 : ℕ) : ℝ) ≤
        ((2 * (P.card * P.card * P.card) : ℕ) : ℝ) := by exact_mod_cast hnat_le
    push_cast at hr
    linarith
  have hcs : (∑ bc ∈ P.offDiag, ((M bc).card : ℝ)) ^ 2 ≤
      (P.offDiag.card : ℝ) * ∑ bc ∈ P.offDiag, ((M bc).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hI_eq : (I.card : ℝ) = ∑ bc ∈ P.offDiag, ((M bc).card : ℝ) := by exact_mod_cast hI_sum
  have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hoff_r : (P.offDiag.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have h : P.offDiag.card ≤ P.card * P.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h' : (P.offDiag.card : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'; linarith
  have hsq : (I.card : ℝ) ^ 2 ≤ (2 * (P.card : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
    have hrhs : (2 * (P.card : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = 4 * (P.card : ℝ) ^ 5 := by
      rw [mul_pow, ← Real.rpow_natCast ((P.card : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hP0]
      norm_num
    rw [hrhs, hI_eq]
    have hnn : 0 ≤ ∑ bc ∈ P.offDiag, ((M bc).card : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [pow_nonneg hP0 5]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma exists_equal_dist_pairs_of_hasRepeatedDistance {S : Finset ℝ²}
    (hcard : S.card = 4) (hrep : Erdos1087.HasRepeatedDistance S) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c) ∨
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      dist a b = dist c d ∧ S = {a, b, c, d}) := by
  classical
  unfold Erdos1087.HasRepeatedDistance distinctDistances at hrep
  rw [hcard] at hrep
  have hchoose : (4 : ℕ).choose 2 = 6 := by decide
  rw [hchoose] at hrep
  let pairDist : Finset ℝ² → ℝ := fun e =>
    if h : e.card = 2 then
      let a := (Finset.card_eq_two.mp h).choose
      let b := (Finset.card_eq_two.mp h).choose_spec.choose
      dist a b
    else 0
  have hpairDist_eq : ∀ {e : Finset ℝ²} {x y : ℝ²}, x ≠ y → e = {x, y} → pairDist e = dist x y := by
    intro e x y hxy he
    have h2 : e.card = 2 := by rw [he, Finset.card_pair hxy]
    simp only [pairDist, dif_pos h2]
    set a := (Finset.card_eq_two.mp h2).choose
    set b := (Finset.card_eq_two.mp h2).choose_spec.choose
    have hab := (Finset.card_eq_two.mp h2).choose_spec.choose_spec
    have hset : ({a, b} : Finset ℝ²) = {x, y} := hab.2.symm.trans he
    have ha : a ∈ ({x, y} : Finset ℝ²) := by rw [← hset]; simp
    have hb : b ∈ ({x, y} : Finset ℝ²) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    change dist a b = dist x y
    rcases ha with hax | hay <;> rcases hb with hbx | hby
    · exact absurd (hax.trans hbx.symm) hab.1
    · rw [hax, hby]
    · rw [hay, hbx]; exact dist_comm _ _
    · exact absurd (hay.trans hby.symm) hab.1
  have hmaps : Set.MapsTo pairDist (S.powersetCard 2 : Set (Finset ℝ²)) (distanceSet S : Set ℝ) := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_powersetCard] at he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he.2
    rw [hpairDist_eq hxy rfl, Finset.mem_coe, distanceSet, Finset.mem_image]
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨he.1 (by simp), he.1 (by simp), hxy⟩, rfl⟩
  have hlt : (distanceSet S).card < (S.powersetCard 2).card := by
    rw [Finset.card_powersetCard, hcard, hchoose]
    exact hrep
  obtain ⟨e₁, he₁, e₂, he₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  rw [Finset.mem_powersetCard] at he₁ he₂
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he₁.2
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he₂.2
  rw [hpairDist_eq hab rfl, hpairDist_eq hcd rfl] at heq
  have haS : a ∈ S := he₁.1 (by simp)
  have hbS : b ∈ S := he₁.1 (by simp)
  have hcS : c ∈ S := he₂.1 (by simp)
  have hdS : d ∈ S := he₂.1 (by simp)
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne (by rw [h])
    exact Or.inl ⟨a, haS, b, hbS, d, hdS, hab, hcd, hbd, heq⟩
  by_cases had : a = d
  · subst had
    have hbc : b ≠ c := fun h => hne (by rw [h, Finset.pair_comm])
    exact Or.inl ⟨a, haS, b, hbS, c, hcS, hab, hcd.symm, hbc, heq.trans (dist_comm _ _)⟩
  by_cases hbc : b = c
  · subst hbc
    exact Or.inl ⟨b, hbS, a, haS, d, hdS, hab.symm, hcd, had, (dist_comm _ _).trans heq⟩
  by_cases hbd : b = d
  · subst hbd
    exact Or.inl ⟨b, hbS, a, haS, c, hcS, hab.symm, hcd.symm, hac,
      (dist_comm _ _).trans (heq.trans (dist_comm _ _))⟩
  right
  refine ⟨a, haS, b, hbS, c, hcS, d, hdS, hab, hcd, hac, had, hbc, hbd, heq, ?_⟩
  have hsub : ({a, b, c, d} : Finset ℝ²) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset ℝ²).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard4])).symm

private lemma degenerateCount_le_bound (P : Finset ℝ²) :
    (Erdos1087.degenerateCount P : ℝ) ≤ 4 * (P.card : ℝ) ^ (7 / 2 : ℝ) := by
  classical
  unfold Erdos1087.degenerateCount
  set I := (P ×ˢ P.offDiag).filter (fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧
    dist x.1 x.2.1 = dist x.1 x.2.2)
  set Q := (P.offDiag ×ˢ P.offDiag).filter (fun pq => dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2)
  let f₁ : (ℝ² × ℝ² × ℝ²) × ℝ² → Finset ℝ² := fun x => {x.1.1, x.1.2.1, x.1.2.2, x.2}
  let f₂ : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Finset ℝ² := fun pq => {pq.1.1, pq.1.2, pq.2.1, pq.2.2}
  have hcover : (P.powersetCard 4).filter Erdos1087.HasRepeatedDistance ⊆
      (I ×ˢ P).image f₁ ∪ Q.image f₂ := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨hSP, hScard⟩, hrep⟩ := hS
    rw [Finset.mem_union]
    rcases exists_equal_dist_pairs_of_hasRepeatedDistance hScard hrep with
      ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hd⟩ |
      ⟨a, ha, b, hb, c, hc, d, hd', hab, hcd, hac, had, hbc, hbd, hdist, hSeq⟩
    · left
      have hsub3 : ({a, b, c} : Finset ℝ²) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a, b, c} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hsdiff : (S \ {a, b, c}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub3, hScard, hcard3]
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hsdiff
      have he_mem : e ∈ S \ {a, b, c} := by rw [he]; simp
      have heS : e ∈ S := (Finset.mem_sdiff.mp he_mem).1
      have hSeq' : {a, b, c, e} = S := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> assumption
        · intro hxS
          by_cases hxa : x = a; · exact Or.inl hxa
          by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
          by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl hxc))
          have hxs : x ∈ S \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hxS, by simp [hxa, hxb, hxc]⟩
          rw [he, Finset.mem_singleton] at hxs
          exact Or.inr (Or.inr (Or.inr hxs))
      refine Finset.mem_image.mpr ⟨((a, (b, c)), e), Finset.mem_product.mpr ⟨?_, hSP heS⟩, hSeq'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hSP ha,
        Finset.mem_offDiag.mpr ⟨hSP hb, hSP hc, hbc⟩⟩, hab, hac, hd⟩
    · right
      refine Finset.mem_image.mpr ⟨((a, b), (c, d)), ?_, hSeq.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_offDiag.mpr ⟨hSP ha, hSP hb, hab⟩,
         Finset.mem_offDiag.mpr ⟨hSP hc, hSP hd', hcd⟩⟩, hdist⟩
  have hcard_le : ((P.powersetCard 4).filter Erdos1087.HasRepeatedDistance).card ≤
      I.card * P.card + Q.card := by
    calc
      ((P.powersetCard 4).filter Erdos1087.HasRepeatedDistance).card
          ≤ ((I ×ˢ P).image f₁ ∪ Q.image f₂).card := Finset.card_le_card hcover
      _ ≤ ((I ×ˢ P).image f₁).card + (Q.image f₂).card := Finset.card_union_le _ _
      _ ≤ (I ×ˢ P).card + Q.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = I.card * P.card + Q.card := by rw [Finset.card_product]
  have hcast : (((P.powersetCard 4).filter Erdos1087.HasRepeatedDistance).card : ℝ) ≤
      (I.card : ℝ) * (P.card : ℝ) + (Q.card : ℝ) := by exact_mod_cast hcard_le
  have hI := isosceles_triples_bound P
  have hQ := sum_sq_equal_dist_pairs_bound P
  have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hIP : (I.card : ℝ) * (P.card : ℝ) ≤ 2 * (P.card : ℝ) ^ (7 / 2 : ℝ) := by
    by_cases hPzero : (P.card : ℝ) = 0
    · simp [hPzero]
    · have hPpos : 0 < (P.card : ℝ) := lt_of_le_of_ne hP0 (Ne.symm hPzero)
      calc
        (I.card : ℝ) * (P.card : ℝ) ≤ (2 * (P.card : ℝ) ^ (5 / 2 : ℝ)) * (P.card : ℝ) :=
          mul_le_mul_of_nonneg_right hI hP0
        _ = 2 * ((P.card : ℝ) ^ (5 / 2 : ℝ) * (P.card : ℝ)) := by ring
        _ = 2 * (P.card : ℝ) ^ ((5 / 2 : ℝ) + 1) := by
          rw [← Real.rpow_add_one (ne_of_gt hPpos)]
        _ = 2 * (P.card : ℝ) ^ (7 / 2 : ℝ) := by norm_num
  linarith

private lemma f_le_bound (n : ℕ) : (Erdos1087.f n : ℝ) ≤ 4 * (n : ℝ) ^ (7 / 2 : ℝ) := by
  unfold Erdos1087.f
  set S := {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ Erdos1087.degenerateCount P = m}
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := by
      refine ⟨n.choose 4, ?_⟩
      rintro m ⟨P, rfl, rfl⟩
      exact Erdos1087.degenerateCount_le P
    have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
    obtain ⟨P, hPcard, hPeq⟩ := hmem
    rw [← hPeq, ← hPcard]
    exact degenerateCount_le_bound P
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    simp only [Nat.bot_eq_zero, Nat.cast_zero]
    positivity

end Erdos1087R1H1Proof

private theorem hR1_H1 : OMA.R_Erdos1087_erdos_1087_R1.H1 := by
  intro ε hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (7 / 2 : ℝ) ≤ (n : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hf := Erdos1087R1H1Proof.f_le_bound n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith


-- Reduction Erdos1087.erdos_1087.R1.H2.R1 of step Erdos1087.erdos_1087.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 1087 (`R1.H2.R1`)

Reduces `OMA.R_Erdos1087_erdos_1087_R1.H2` completely out of `ℝ`, `Real.rpow`, `=O[atTop]`,
`Filter.atTop`, and the real exponent `ε ∈ (0, 1 / 2)` into the pure-`ℕ` polynomial-power bound
`(f n) ^ m ≤ C * n ^ (3 * m + 1)` for every integer `m ≥ 3`, lifting back via `m = max 3 ⌈1 / ε⌉₊`
and `m`-th roots.
-/

namespace OMA.R_Erdos1087_erdos_1087_R1_H2_R1

open Filter Asymptotics Erdos1087

def H1 : Prop :=
  (∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    (f n) ^ m ≤ C * n ^ (3 * m + 1)) →
  (
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)
  )

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    (f n) ^ m ≤ C * n ^ (3 * m + 1)

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1087_erdos_1087_R1_H2_R1


/-! From `f(n)^m ≤ C n^(3m+1)` for every `m ≥ 3` to `f(n) = O(n^(3+ε))`: take `m ≥ 1/ε`;
then `f(n)^m ≤ (C n^(3+ε))^m`. -/

namespace Erdos1087Bridge

lemma key (x y C ε : ℝ) (m : ℕ) (hm : 1 ≤ m) (hmε : 1 ≤ (m : ℝ) * ε) (hx : 0 ≤ x)
    (hy : 1 ≤ y) (hC : 1 ≤ C) (h : x ^ m ≤ C * y ^ (3 * m + 1)) :
    x ≤ C * y ^ (3 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hCm : C ≤ C ^ m := le_self_pow₀ hC (by omega)
  have hexp : y ^ (3 * m + 1) ≤ (y ^ (3 + ε)) ^ m := by
    rw [← Real.rpow_mul_natCast hy0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hy
    push_cast
    nlinarith
  have h2 : x ^ m ≤ (C * y ^ (3 + ε)) ^ m := by
    rw [mul_pow]
    calc x ^ m ≤ C * y ^ (3 * m + 1) := h
      _ ≤ C ^ m * (y ^ (3 + ε)) ^ m := by
        apply mul_le_mul hCm hexp (by positivity) (by positivity)
  exact (pow_le_pow_iff_left₀ hx (by positivity) (by omega : m ≠ 0)).mp h2

end Erdos1087Bridge

open Erdos1087 in
private theorem hR1_H2_R1_H1 : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h ε hε _
  let m := max 3 ⌈1 / ε⌉₊
  have hm3 : 3 ≤ m := le_max_left _ _
  have hmε : 1 ≤ (m : ℝ) * ε := by
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈1 / ε⌉₊)
  obtain ⟨C, N, hC, hN⟩ := h m hm3
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hr : ((f n : ℕ) : ℝ) ^ m ≤
      (C : ℝ) * (n : ℝ) ^ (3 * m + 1) := by
    exact_mod_cast hN n (le_of_max_le_left hn)
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact Erdos1087Bridge.key _ _ _ ε m (by omega) hmε (by positivity) hn1
    (by exact_mod_cast hC) hr


/-!
# Integer moments for repeated distances in the Euclidean plane

Credit: @mjkang-estrella for the specialization, port to this Mathlib
version and integer estimate for the final step of @Oceanswave's reduction.
The underlying planar estimate and Lean argument are due to Will Howe,
Grant Huffman, Jensen Kohlmeyer and Liam Kruer with OpenAI Codex assistance.
All four share equal credit. The model and pinned-distance work below is
adapted from JSP-000904, Apache-2.0, under the license at LICENSE.
https://github.com/Ghuffy1/erdos-1087/tree/f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc
Source paths mark the modified modules. Changes include using the problem's
own definitions, dropping unrelated results, removing custom syntax, spelling
out instances and working in a single file. The final argument uses the model
bound at exponent 3 + 1/m and takes an integer upper bound on the coefficient.
No claim of priority is made for the solution of the Erdős–Purdy problem.

Upstream NOTICE.md follows. Relative links refer to the cited revision.
# Source and license notes

All uses of existing Lean sources are credited below. The [Apache License 2.0](LICENSE) applies to the indicated upstream material. [Sources.json](Sources.json) gives the commit-pinned URLs, upstream Git blobs and local file mappings. Attribution here makes no claim about priority.

## Problem and earlier bounds

Copyright 2025 and 2026 The Formal Conjectures Authors. The [public problem file](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/ErdosProblems/1087.lean) supplies the metric definitions, target, and lower and upper variant statements. The targets in this project use the ordinary Euclidean metric in dimension two. The local namespace contains the [metric definitions](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjecturesForMathlib/Geometry/Metric.lean). Category annotations are omitted.

[ChironTheCentaur's proof of the two variants](https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/3ebbe229c6da72563ddc994daf507a32dc972271/FormalConjecturesProofs/Erdos1087QuadruplesFC.lean) supplies the source of [Classical.lean](Erdos1087/Classical.lean), including the repeated-distance classification, upper bound at exponent 7/2, grid construction and lower bound. The local version imports Mathlib, defines the plane notation locally, and drops the upstream module publicity declarations. This contribution predates the present formalization. It does not prove the open exponent.

## Number fields and pinned distances

The local files listed below incorporate code from [OpenAI math at 231fff3](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/Main.lean), under the [upstream license](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/LICENSE). The root of the upstream Lean module path is `lean/OAI/Geometry/PinnedDistances/`.

* [Transfer](Erdos1087/Transfer.lean) uses the independent specialization section of [ArithmeticSequence](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/ArithmeticSequence.lean). The real graph remains fixed. Only its distance-equality pattern is realized in a number field. This avoids needing an order-preserving real specialization.
* [ProductFormula](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/ProductFormula.lean), [Hierarchy](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/Hierarchy.lean), [RandomGrids](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/RandomGrids.lean), [ArithmeticHierarchy](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/ArithmeticHierarchy.lean), [Variance](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/Variance.lean), [ArithmeticVariance](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/ArithmeticVariance.lean) and [SmallCells](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/SmallCells.lean) are in the identically named local files. The first file imports Mathlib directly and subsequent files use local imports. Each file identifies its original revision.
* The general identities at the beginning of [Normalization](Erdos1087/Normalization.lean) are from [ArithmeticGraphs](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/ArithmeticGraphs.lean) and [GlobalPotentials](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/GlobalPotentials.lean). The final part specializes them to the model constructed here.

### Additional reuse and changes

The remaining adapted files are listed below. Each adapted Lean file also identifies its source and the nature of the changes. The table groups modules with related roles. All OpenAI sources use the same [pinned directory](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances).

| Local files | Upstream source | Scope |
| --- | --- | --- |
| FiberOverlap, GlobalOverlap | Same names | Hierarchical shell estimates and their arithmetic integration |
| Marked, ShellSplit, GlobalComparison | SmallCells, FiberOverlap, GlobalOverlap respectively | Extend the level comparison to dominated submeasures with two complement costs |
| ScaleLemmas | ArithmeticGraphs | Extract the general scale results |
| MinPotentials, GlobalPotentials, CutApproximation, TreeTransport, CutGeometry, FiberTransport, TreeContradiction, UnboundedContradiction | Same names | Reuse of general arithmetic and cut estimates, with selected graph applications removed |
| Transport | TreeContradiction | Replace the incoming family by an axis mixture with controlled error |
| FiniteLaw, ConditionalIntegral, MobiusObstruction, EnergyLaw, MixtureLaw, WeightedSelection, LogBounds, EmpiricalCompactness, FiniteMixtures | Same names | Probability, energy, projective transformations and compactness |
| ChartLimits, GridBounds, PartitionIntegrals, VarianceRates, ProductLimits, MeasureLimits, FiniteObstruction, LimitObstruction, NormalizedGraphs, BoundedRates, BoundedContradiction | Same names | General results and the adaptation of the bounded-scale argument. Changes include weighted sampling, the two projections and the proof of the required product laws |

The earlier theorem [arithmetic_sequence_impossible](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/ArithmeticContradiction.lean) has assumptions expressed by [PreparedGraph](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/IncomingFibers.lean). The proof here does not invoke that theorem on the new sampling law. The [proof guide](ProofGuide.md) identifies the mathematical changes.

## Mathematical context

The [1971 question](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6) is due to Erdős and Purdy. Relevant prior work includes [Lund and Petridis](https://arxiv.org/abs/1810.00765) on bisectors and isosceles triples, [OpenAI's weak pinned planar distance theorem](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-weak-pinned-planar-distance-theorem-September-23-2026/build/sections), and the public reductions or estimates for this particular problem in [Plasma AI](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/problems/distance_problems/E1087/_index.md), [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/commit/d86f3daf86f55c36558b04557aade91750f360ee), [Mark Vladimir Prizmic](https://github.com/markprizmic1-source/preprints/blob/f7ecdf246e30d2707a70725eef8a015c9e555c7b/erdos-1087/Prizmic_degenerate_quadruples.pdf) and [Wesley Wan](https://github.com/Wewan123/Erdos_1087_Publication/blob/ead1008a956a05d4a064a8dff5461415ba983647/main.tex).

See [the contribution statement](AUTHORS.md) for the credited team, AI assistance and the distinction between the new argument and prior results. See [the proof guide](ProofGuide.md) for differences between the mathematical proof and the formal proof.
-/

-- Adapted from Erdos1087/ProductFormula.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ProductFormula.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: direct import of Mathlib for the isolated arithmetic argument.
-/

namespace OAI

universe u1 u2 u3 u4

section

/- The finite-place absolute values are norm-normalized. Dividing their logarithms
   by [K:ℚ] gives the weighted contribution of locally normalized absolute values. -/

noncomputable section
open NumberField
open scoped BigOperators

namespace WeakPinned.Arithmetic

variable {K : Type u1} [Field K]

lemma totallyComplex_of_sq_neg_one (ii : K) (hii : ii ^ 2 = -1) :
    NumberField.IsTotallyComplex K := by
  constructor
  intro v
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  let φ := InfinitePlace.embedding_of_isReal hv
  have h := congrArg φ hii
  simp only [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (φ ii)]

variable [NumberField K]

lemma log_product_formula (z : K) (hz : z ≠ 0) :
    (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v z)) +
      ∑ᶠ v : FinitePlace K, Real.log (v z) = 0 := by
  have hi : ∀ v : InfinitePlace K, 0 < v z := fun _ => InfinitePlace.pos_iff.mpr hz
  have hf : ∀ v : FinitePlace K, 0 < v z := fun _ => FinitePlace.pos_iff.mpr hz
  have h := congrArg Real.log (NumberField.prod_abs_eq_one hz)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hi v).ne')
    (finprod_ne_zero fun v => (hf v).ne'), Real.log_prod (fun v _ => pow_ne_zero _ (hi v).ne'),
    Real.log_finprod hf, Real.log_one] at h
  simpa only [Real.log_pow] using h

def archWeight (v : InfinitePlace K) : ℝ :=
  (v.mult : ℝ) / Module.finrank ℚ K

lemma sum_archWeight : ∑ v : InfinitePlace K, archWeight v = 1 := by
  classical
  unfold archWeight
  rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self]
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'

lemma archWeight_nonneg (v : InfinitePlace K) : 0 ≤ archWeight v := by
  unfold archWeight
  positivity

/-- The finitely many nonunit places for a given finite list of differences. -/
lemma finite_nonunit_places {ι : Type u2} [Finite ι] (z : ι → K)
    (hz : ∀ i, z i ≠ 0) :
    {v : FinitePlace K | ∃ i, v (z i) ≠ 1}.Finite := by
  have he : {v : FinitePlace K | ∃ i, v (z i) ≠ 1} =
      ⋃ i, Function.mulSupport (fun v : FinitePlace K => v (z i)) := by
    ext v
    simp
  rw [he]
  exact Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport (hz i))

omit [NumberField K] in
/-- Multiplicativity gives the constant depth sum on each nonzero fiber at
    every absolute value; neither the embeddings nor the field are fixed. -/
lemma raw_fiber_identity (v : AbsoluteValue K ℝ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    -Real.log (v a) + -Real.log (v b) = -Real.log (v (a * b)) := by
  rw [map_mul, Real.log_mul (v.pos ha).ne' (v.pos hb).ne']
  ring

/-- The algebraic inversion identity used both by the unbounded tree argument
    and the bounded Mobius argument. This is valid in any field. -/
lemma paired_coordinate {F : Type u3} [Field F] (a b c d t : F)
    (ha : c ≠ a) (h : (c-a)*(d-b)=t) : d = b + t/(c-a) := by
  have h' : d-b = t/(c-a) := (eq_div_iff (sub_ne_zero.mpr ha)).mpr
    (by simpa [mul_comm] using h)
  rw [← h']
  ring

lemma paired_difference {F : Type u4} [Field F] (a b c d z w t : F)
    (hc : c ≠ a) (hz : z ≠ a)
    (hcd : (c-a)*(d-b)=t) (hzw : (z-a)*(w-b)=t) :
    w-d = t * (c-z) / ((z-a)*(c-a)) := by
  rw [paired_coordinate a b c d t hc hcd, paired_coordinate a b z w t hz hzw]
  field_simp
  ring

lemma finite_raw_ultra (v : FinitePlace K) {x y z : K}
    (_hxy : x ≠ y) (_hyz : y ≠ z) (hxz : x ≠ z) :
    min (-Real.log (v (x-y))) (-Real.log (v (y-z))) ≤ -Real.log (v (x-z)) := by
  have h := v.add_le (x-y) (y-z)
  rw [sub_add_sub_cancel] at h
  have hp : 0 < v (x-z) := FinitePlace.pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hl := Real.log_le_log hp h
  by_cases hc : v (x-y) ≤ v (y-z)
  · rw [max_eq_right hc] at hl
    exact (min_le_right _ _).trans (neg_le_neg hl)
  · rw [max_eq_left (le_of_not_ge hc)] at hl
    exact (min_le_left _ _).trans (neg_le_neg hl)

lemma normalized_log_product_formula (z : K) (hz : z ≠ 0) :
    (∑ v : InfinitePlace K, archWeight v * (-Real.log (v z))) +
      (Module.finrank ℚ K : ℝ)⁻¹ * ∑ᶠ v : FinitePlace K, -Real.log (v z) = 0 := by
  have hh := log_product_formula z hz
  simp only [archWeight, div_eq_mul_inv]
  rw [finsum_neg_distrib]
  have he : (∑ v : InfinitePlace K, (v.mult:ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ * (-Real.log (v z))) =
      -(Module.finrank ℚ K : ℝ)⁻¹ * ∑ v : InfinitePlace K, (v.mult:ℝ) * Real.log (v z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [he]
  linear_combination -(Module.finrank ℚ K : ℝ)⁻¹ * hh

end WeakPinned.Arithmetic

end
end

end OAI

end

-- Adapted from Erdos1087/Hierarchy.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/Hierarchy.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: direct import of the previous local module for the isolated arithmetic argument.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open NumberField
open scoped BigOperators

/- Deterministic giant-removal identity. -/

noncomputable section
open MeasureTheory
open scoped Topology

namespace WeakPinned.Hierarchy
variable {P : Type u1} [Fintype P] [DecidableEq P]

structure Depth (P : Type u2) where
  value : P → P → ℝ
  symm : ∀ x y, value x y = value y x
  ultra : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    min (value x y) (value y z) ≤ value x z

namespace Depth

variable (d : Depth P)

def share (r : ℝ) (x y : P) : Prop := x = y ∨ r ≤ d.value x y
instance (r : ℝ) (x y : P) : Decidable (d.share r x y) := Classical.propDecidable _

omit [Fintype P] [DecidableEq P] in
lemma share_refl (r : ℝ) (x : P) : d.share r x x := Or.inl rfl
omit [Fintype P] [DecidableEq P] in
lemma share_symm {r : ℝ} {x y : P} (h : d.share r x y) : d.share r y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa only [d.symm y x] using h)
omit [Fintype P] in
lemma share_trans {r : ℝ} {x y z : P} (hxy : d.share r x y) (hyz : d.share r y z) :
    d.share r x z := by
  by_cases h₁ : x = y
  · subst y; exact hyz
  by_cases h₂ : y = z
  · subst z; exact hxy
  by_cases h₃ : x = z
  · exact Or.inl h₃
  exact Or.inr ((le_min (hxy.resolve_left h₁) (hyz.resolve_left h₂)).trans
    (d.ultra x y z h₁ h₂ h₃))
omit [Fintype P] [DecidableEq P] in
lemma share_mono {r t : ℝ} (htr : t ≤ r) {x y : P} (h : d.share r x y) :
    d.share t x y := h.imp_right (htr.trans ·)

def cell (r : ℝ) (x : P) : Finset P := Finset.univ.filter (d.share r x)
omit [DecidableEq P] in
@[simp] lemma mem_cell (r : ℝ) (x y : P) : y ∈ d.cell r x ↔ d.share r x y := by
  simp [cell]
omit [DecidableEq P] in
@[simp] lemma self_mem_cell (r : ℝ) (x : P) : x ∈ d.cell r x := by
  simp [share_refl]
omit [DecidableEq P] in
lemma cell_nonempty (r : ℝ) (x : P) : (d.cell r x).Nonempty := ⟨x, d.self_mem_cell r x⟩

lemma cell_eq_of_share {r : ℝ} {x y : P} (h : d.share r x y) : d.cell r x = d.cell r y := by
  ext z
  simp only [mem_cell]
  exact ⟨fun hz => d.share_trans (d.share_symm h) hz, fun hz => d.share_trans h hz⟩

omit [DecidableEq P] in
lemma cell_mono {r t : ℝ} (htr : t ≤ r) (x : P) : d.cell r x ⊆ d.cell t x := by
  intro z hz
  exact (d.mem_cell t x z).mpr (d.share_mono htr ((d.mem_cell r x z).mp hz))

def cells (r : ℝ) : Finset (Finset P) := Finset.univ.image (d.cell r)
@[simp] lemma mem_cells (r : ℝ) (C : Finset P) : C ∈ d.cells r ↔ ∃ x, d.cell r x = C := by
  simp [cells]
lemma cell_mem_cells (r : ℝ) (x : P) : d.cell r x ∈ d.cells r := by simp

lemma cell_of_mem {r : ℝ} {C : Finset P} (hC : C ∈ d.cells r) {x : P} (hx : x ∈ C) :
    C = d.cell r x := by
  obtain ⟨z, rfl⟩ := (d.mem_cells r C).mp hC
  exact d.cell_eq_of_share ((d.mem_cell r z x).mp hx)

lemma cells_disjoint {r : ℝ} {C D : Finset P} (hC : C ∈ d.cells r)
    (hD : D ∈ d.cells r) (hne : C ≠ D) : Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro x hx hd
  exact hne ((d.cell_of_mem hC hx).trans (d.cell_of_mem hD hd).symm)

lemma cells_pair_sum (r : ℝ) (x y : P) :
    (∑ C ∈ d.cells r, (if x ∈ C ∧ y ∈ C then (1 : ℝ) else 0)) =
      if d.share r x y then 1 else 0 := by
  have h : ∀ C ∈ d.cells r, (if x ∈ C ∧ y ∈ C then (1 : ℝ) else 0) =
      if C = d.cell r x then (if d.share r x y then 1 else 0) else 0 := by
    intro C hC
    by_cases hx : x ∈ C
    · rw [d.cell_of_mem hC hx]
      simp [d.share_refl]
    · have hne : C ≠ d.cell r x := by intro he; apply hx; simpa [he] using d.self_mem_cell r x
      simp [hx, hne]
  rw [Finset.sum_congr rfl h]
  simp [d.cell_mem_cells r x]

def giants (r : ℝ) : Finset (Finset P) :=
  (d.cells r).filter (fun C => Fintype.card P < 2*C.card)

@[simp] lemma mem_giants (r : ℝ) (C : Finset P) : C ∈ d.giants r ↔
    C ∈ d.cells r ∧ Fintype.card P < 2*C.card := by simp [giants]

lemma giants_unique {r : ℝ} {C D : Finset P} (hC : C ∈ d.giants r)
    (hD : D ∈ d.giants r) : C = D := by
  rw [d.mem_giants] at hC hD
  by_contra hne
  have hd := d.cells_disjoint hC.1 hD.1 hne
  have hc := Finset.card_le_univ (C ∪ D)
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

lemma giants_card_le_one (r : ℝ) : (d.giants r).card ≤ 1 :=
  Finset.card_le_one.mpr (fun _C hC _D hD => d.giants_unique hC hD)

def giant (r : ℝ) : Finset P := (d.giants r).biUnion id

lemma giant_eq {r : ℝ} {C : Finset P} (hC : C ∈ d.giants r) : d.giant r = C := by
  have he : d.giants r = {C} := Finset.ext fun D => by
    simp only [Finset.mem_singleton]
    exact ⟨fun hd => d.giants_unique hd hC, fun hd => hd ▸ hC⟩
  simp [giant, he]

def transformed (r : ℝ) : Multiset (Finset P) :=
  ((d.cells r).filter (fun C => ¬Fintype.card P < 2*C.card)).val +
  ((d.giants r).val.map (fun C => Cᶜ))

def sumCells (f : Finset P → ℝ) (r : ℝ) : ℝ := ((d.transformed r).map f).sum

def pairOverlap (r : ℝ) (x y : P) : ℝ :=
  d.sumCells (fun C => if x ∈ C ∧ y ∈ C then 1 else 0) r

def giantIndicator (r : ℝ) : ℝ := if (d.giants r).Nonempty then 1 else 0

def outsideIndicator (r : ℝ) (x : P) : ℝ :=
  if (d.giants r).Nonempty ∧ x ∉ d.giant r then 1 else 0

lemma sumCells_formula (f : Finset P → ℝ) (r : ℝ) :
    d.sumCells f r = (∑ C ∈ d.cells r, f C) +
      ∑ C ∈ d.giants r, (f Cᶜ - f C) := by
  classical
  simp only [sumCells, transformed, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Finset.sum, Function.comp_def]
  change (∑ C ∈ (d.cells r).filter (fun C => ¬Fintype.card P < 2*C.card), f C) +
    (∑ C ∈ d.giants r, f Cᶜ) = (∑ C ∈ d.cells r, f C) +
      ∑ C ∈ d.giants r, (f Cᶜ - f C)
  rw [Finset.sum_sub_distrib]
  have hh := Finset.sum_filter_add_sum_filter_not (d.cells r)
    (fun C => Fintype.card P < 2*C.card) f
  change (∑ C ∈ d.giants r, f C) + _ = _ at hh
  linarith

lemma pairOverlap_formula (r : ℝ) (x y : P) :
    d.pairOverlap r x y = (if d.share r x y then 1 else 0) -
      d.giantIndicator r + d.outsideIndicator r x + d.outsideIndicator r y := by
  unfold pairOverlap
  rw [d.sumCells_formula, d.cells_pair_sum]
  unfold giantIndicator outsideIndicator
  by_cases hg : (d.giants r).Nonempty
  · obtain ⟨G,hG⟩ := hg
    have he : d.giants r = {G} := Finset.ext fun C => by
      simp only [Finset.mem_singleton]
      exact ⟨fun hc => d.giants_unique hc hG, fun hc => hc ▸ hG⟩
    rw [d.giant_eq hG]
    have hg : (d.giants r).Nonempty := ⟨G,hG⟩
    simp only [he, Finset.sum_singleton, Finset.mem_compl]
    by_cases hx : x ∈ G <;> by_cases hy : y ∈ G <;> simp [hx,hy]
    ring
  · have he : d.giants r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hg
    simp [he]

lemma giants_nonempty_iff (r : ℝ) : (d.giants r).Nonempty ↔
    ∃ x : P, ∃ C : Finset P, Fintype.card P < 2*C.card ∧ ∀ y ∈ C, d.share r x y := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨hC,hc⟩ := (d.mem_giants r C).mp hC
    obtain ⟨x,rfl⟩ := (d.mem_cells r C).mp hC
    exact ⟨x,d.cell r x,hc,fun y hy => (d.mem_cell r x y).mp hy⟩
  · rintro ⟨x,C,hc,hC⟩
    have hsub : C ⊆ d.cell r x := fun y hy => (d.mem_cell r x y).mpr (hC y hy)
    refine ⟨d.cell r x, (d.mem_giants r _).mpr ⟨d.cell_mem_cells r x, ?_⟩⟩
    have := Finset.card_le_card hsub
    omega

lemma giants_mono {r t : ℝ} (htr : t ≤ r) (hr : (d.giants r).Nonempty) :
    (d.giants t).Nonempty := by
  rw [d.giants_nonempty_iff] at hr ⊢
  obtain ⟨x,C,hc,hC⟩ := hr
  exact ⟨x,C,hc,fun y hy => d.share_mono htr (hC y hy)⟩

lemma isClosed_giants : IsClosed {r : ℝ | (d.giants r).Nonempty} := by
  simp_rw [d.giants_nonempty_iff, Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro x
  apply isClosed_iUnion_of_finite
  intro C
  simp only [Set.ofPred_and]
  apply IsClosed.inter
  · by_cases h : Fintype.card P < 2*C.card <;> simp [h]
  · simp_rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    apply isClosed_iInter
    intro hy
    by_cases hxy : x = y
    · simp [share, hxy]
    · simp only [share, hxy, false_or]
      exact isClosed_le continuous_id continuous_const

def radius : ℝ := ∑ x, ∑ y, |d.value x y|

omit [DecidableEq P] in
lemma radius_nonneg : 0 ≤ d.radius := by unfold radius; positivity

omit [DecidableEq P] in
lemma abs_value_le_radius (x y : P) : |d.value x y| ≤ d.radius := by
  have hx : (∑ y, |d.value x y|) ≤ d.radius :=
    Finset.single_le_sum (fun z _ => Finset.sum_nonneg (fun w _ => abs_nonneg (d.value z w)))
      (Finset.mem_univ x)
  exact (Finset.single_le_sum (fun z _ => abs_nonneg (d.value x z)) (Finset.mem_univ y)).trans hx

omit [DecidableEq P] in
lemma cell_of_low {r : ℝ} (hr : r ≤ -d.radius) (x : P) : d.cell r x = Finset.univ := by
  ext y
  simp only [mem_cell, Finset.mem_univ, iff_true]
  exact Or.inr (hr.trans (abs_le.mp (d.abs_value_le_radius x y)).1)

omit [DecidableEq P] in
lemma cell_of_high {r : ℝ} (hr : d.radius < r) (x : P) : d.cell r x = {x} := by
  ext y
  simp only [mem_cell, share, Finset.mem_singleton]
  have hh : ¬r ≤ d.value x y := not_le.mpr ((abs_le.mp (d.abs_value_le_radius x y)).2.trans_lt hr)
  simp [hh, eq_comm]

lemma giants_of_low (hn : 2 ≤ Fintype.card P) {r : ℝ} (hr : r ≤ -d.radius) :
    (d.giants r).Nonempty := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := ‹Nonempty P›
  refine ⟨Finset.univ, (d.mem_giants r _).mpr ⟨?_, ?_⟩⟩
  · exact (d.mem_cells r _).mpr ⟨x, d.cell_of_low hr x⟩
  · simp only [Finset.card_univ]
    omega

lemma giants_le_radius (hn : 2 ≤ Fintype.card P) {r : ℝ} (hr : (d.giants r).Nonempty) :
    r ≤ d.radius := by
  by_contra! h
  obtain ⟨C,hC⟩ := hr
  obtain ⟨hC,hc⟩ := (d.mem_giants r C).mp hC
  obtain ⟨x,rfl⟩ := (d.mem_cells r C).mp hC
  rw [d.cell_of_high h x, Finset.card_singleton] at hc
  omega

/-- The last level containing a giant. -/
def M : ℝ := sSup {r : ℝ | (d.giants r).Nonempty}

lemma giants_cutoff (hn : 2 ≤ Fintype.card P) (r : ℝ) :
    (d.giants r).Nonempty ↔ r ≤ d.M := by
  have hne : Set.Nonempty {t : ℝ | (d.giants t).Nonempty} := ⟨-d.radius,d.giants_of_low hn le_rfl⟩
  have hbd : BddAbove {t : ℝ | (d.giants t).Nonempty} := ⟨d.radius,fun t ht => d.giants_le_radius hn ht⟩
  exact ⟨fun hr => le_csSup hbd hr, fun hr =>
    d.giants_mono hr (d.isClosed_giants.csSup_mem hne hbd)⟩

lemma M_bounds (hn : 2 ≤ Fintype.card P) : -d.radius ≤ d.M ∧ d.M ≤ d.radius := by
  constructor
  · exact (d.giants_cutoff hn _).mp (d.giants_of_low hn le_rfl)
  · exact d.giants_le_radius hn ((d.giants_cutoff hn _).mpr le_rfl)

omit [DecidableEq P] in
lemma measurable_cell (x : P) : Measurable (fun r : ℝ => d.cell r x) := by
  apply measurable_finset_iff.mpr
  intro y
  simp only [mem_cell, share]
  exact measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le measurable_id measurable_const))

lemma measurable_cells : Measurable d.cells := by
  have hm : Measurable (fun r : ℝ => fun x : P => d.cell r x) :=
    measurable_pi_iff.mpr (d.measurable_cell)
  exact (measurable_of_finite (fun f : P → Finset P => Finset.univ.image f)).comp hm

lemma measurable_giants : Measurable d.giants :=
  (measurable_of_finite (fun s : Finset (Finset P) =>
    s.filter (fun C : Finset P => Fintype.card P < 2*C.card))).comp d.measurable_cells

lemma measurable_giant : Measurable d.giant :=
  (measurable_of_finite (fun s : Finset (Finset P) => s.biUnion id)).comp d.measurable_giants

lemma measurable_giantIndicator : Measurable d.giantIndicator :=
  (measurable_of_finite (fun s : Finset (Finset P) => if s.Nonempty then (1 : ℝ) else 0)).comp
    d.measurable_giants

lemma measurable_outsideIndicator (x : P) : Measurable (fun r => d.outsideIndicator r x) := by
  have hm : Measurable (fun r : ℝ => (d.giants r, d.giant r)) :=
    d.measurable_giants.prodMk d.measurable_giant
  exact (measurable_of_finite
    (fun st : Finset (Finset P) × Finset P => if st.1.Nonempty ∧ x ∉ st.2 then (1 : ℝ) else 0)).comp hm

lemma measurable_pairOverlap (x y : P) : Measurable (fun r => d.pairOverlap r x y) := by
  have hm : Measurable (fun r : ℝ => if d.share r x y then (1 : ℝ) else 0) := by
    apply Measurable.ite _ measurable_const measurable_const
    apply measurableSet_setOfPred.mpr
    exact measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le measurable_id measurable_const))
  have ht : Measurable (fun r =>
      (if d.share r x y then (1 : ℝ) else 0) - d.giantIndicator r +
        d.outsideIndicator r x + d.outsideIndicator r y) :=
    ((hm.sub d.measurable_giantIndicator).add (d.measurable_outsideIndicator x)).add
      (d.measurable_outsideIndicator y)
  simpa only [pairOverlap_formula] using ht

lemma outsideIndicator_bounds (r : ℝ) (x : P) :
    0 ≤ d.outsideIndicator r x ∧ d.outsideIndicator r x ≤ 1 := by
  unfold outsideIndicator
  split_ifs <;> norm_num

lemma pairOverlap_bounds (r : ℝ) (x y : P) :
    0 ≤ d.pairOverlap r x y ∧ d.pairOverlap r x y ≤ 2 := by
  have lo : 0 ≤ d.pairOverlap r x y := by
    unfold pairOverlap sumCells
    apply Multiset.sum_nonneg
    intro t ht
    obtain ⟨C,hC,rfl⟩ := Multiset.mem_map.mp ht
    split_ifs <;> norm_num
  refine ⟨lo, ?_⟩
  rw [pairOverlap_formula]
  have hx := (d.outsideIndicator_bounds r x).2
  have hy := (d.outsideIndicator_bounds r y).2
  by_cases hg : (d.giants r).Nonempty
  · simp only [giantIndicator, hg, reduceIte]
    split_ifs <;> linarith
  · simp [giantIndicator, outsideIndicator, hg]
    split_ifs <;> norm_num

lemma outsideIndicator_zero_low (hn : 2 ≤ Fintype.card P) {r : ℝ} (hr : r ≤ -d.radius)
    (x : P) : d.outsideIndicator r x = 0 := by
  have hg : Finset.univ ∈ d.giants r := (d.mem_giants r _).mpr ⟨
    (d.mem_cells r _).mpr ⟨x,d.cell_of_low hr x⟩, by simp only [Finset.card_univ]; omega⟩
  simp [outsideIndicator, d.giant_eq hg]

lemma outsideIndicator_zero_high (hn : 2 ≤ Fintype.card P) {r : ℝ} (hr : d.radius < r)
    (x : P) : d.outsideIndicator r x = 0 := by
  have hg : ¬(d.giants r).Nonempty := fun hg => not_le.mpr hr (d.giants_le_radius hn hg)
  simp [outsideIndicator, hg]

lemma pairOverlap_zero_low (hn : 2 ≤ Fintype.card P) {r : ℝ} (hr : r ≤ -d.radius)
    (x y : P) : d.pairOverlap r x y = 0 := by
  have hxy : d.share r x y := Or.inr (hr.trans (abs_le.mp (d.abs_value_le_radius x y)).1)
  simp [pairOverlap_formula, giantIndicator, d.giants_of_low hn hr,
    d.outsideIndicator_zero_low hn hr, hxy]

lemma pairOverlap_zero_high (hn : 2 ≤ Fintype.card P) {r : ℝ} (hr : d.radius < r)
    (x y : P) (hxy : x ≠ y) : d.pairOverlap r x y = 0 := by
  have hg : ¬(d.giants r).Nonempty := fun hg => not_le.mpr hr (d.giants_le_radius hn hg)
  have hs : ¬d.share r x y := by
    simp only [share, hxy, false_or]
    exact not_le.mpr ((abs_le.mp (d.abs_value_le_radius x y)).2.trans_lt hr)
  simp [pairOverlap_formula, giantIndicator, hg, hs, d.outsideIndicator_zero_high hn hr]

/- The diagonal is deliberately absent from overlapLength's domain: the
   transformed singleton tails have infinite diagonal overlap. -/
def potential (x : P) : ℝ := ∫ r : ℝ, d.outsideIndicator r x

def overlapLength (x y : P) (_ : x ≠ y) : ℝ := ∫ r : ℝ, d.pairOverlap r x y

lemma integrable_supported_Icc {f : ℝ → ℝ} {a b C : ℝ}
    (hm : Measurable f) (hb : ∀ r, ‖f r‖ ≤ C)
    (hz : ∀ r ∉ Set.Icc a b, f r = 0) : Integrable f := by
  have hi : IntegrableOn f (Set.Icc a b) :=
    IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall hb)
  have he : (Set.Icc a b).indicator f = f := by
    apply Set.indicator_eq_self.mpr
    intro r hr
    by_contra hn
    exact hr (hz r hn)
  simpa only [he] using hi.integrable_indicator measurableSet_Icc

lemma outsideIndicator_zero_compl (hn : 2 ≤ Fintype.card P) (x : P) :
    ∀ r ∉ Set.Icc (-d.radius) d.radius, d.outsideIndicator r x = 0 := by
  intro r hr
  by_cases hlo : r ≤ -d.radius
  · exact d.outsideIndicator_zero_low hn hlo x
  · exact d.outsideIndicator_zero_high hn
      (lt_of_not_ge (fun hhi => hr ⟨le_of_not_ge hlo, hhi⟩)) x

lemma pairOverlap_zero_compl (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    ∀ r ∉ Set.Icc (-d.radius) d.radius, d.pairOverlap r x y = 0 := by
  intro r hr
  by_cases hlo : r ≤ -d.radius
  · exact d.pairOverlap_zero_low hn hlo x y
  · exact d.pairOverlap_zero_high hn
      (lt_of_not_ge (fun hhi => hr ⟨le_of_not_ge hlo, hhi⟩)) x y hxy

lemma integrable_outsideIndicator (hn : 2 ≤ Fintype.card P) (x : P) :
    Integrable (fun r => d.outsideIndicator r x) := by
  apply integrable_supported_Icc (d.measurable_outsideIndicator x) (C := 1)
  · intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (d.outsideIndicator_bounds r x).1]
    exact (d.outsideIndicator_bounds r x).2
  · exact d.outsideIndicator_zero_compl hn x

lemma integrable_pairOverlap (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    Integrable (fun r => d.pairOverlap r x y) := by
  apply integrable_supported_Icc (d.measurable_pairOverlap x y) (C := 2)
  · intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (d.pairOverlap_bounds r x y).1]
    exact (d.pairOverlap_bounds r x y).2
  · exact d.pairOverlap_zero_compl hn x y hxy

lemma integral_cutoff {R a : ℝ} (hR : 0 ≤ R) (ha : a ∈ Set.Icc (-R) R) :
    (∫ r : ℝ in Set.Icc (-R) R, if r ≤ a then (1 : ℝ) else 0) = a + R := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  change (∫ r : ℝ in (-R)..R, {r : ℝ | r ≤ a}.indicator (fun _ => (1 : ℝ)) r) = a + R
  rw [intervalIntegral.integral_indicator ha, intervalIntegral.integral_const]
  simp

lemma depth_identity (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    d.value x y = d.M + d.overlapLength x y hxy - d.potential x - d.potential y := by
  let I := Set.Icc (-d.radius) d.radius
  have hoc : IntegrableOn (fun r : ℝ => if r ≤ d.value x y then (1 : ℝ) else 0) I := by
    apply IntegrableOn.of_bound measure_Icc_lt_top
      ((measurable_const.ite (measurableSet_le measurable_id measurable_const)
        measurable_const).aestronglyMeasurable) 1
    exact Filter.Eventually.of_forall (fun r => by split_ifs <;> norm_num)
  have hgc : IntegrableOn (fun r : ℝ => if r ≤ d.M then (1 : ℝ) else 0) I := by
    apply IntegrableOn.of_bound measure_Icc_lt_top
      ((measurable_const.ite (measurableSet_le measurable_id measurable_const)
        measurable_const).aestronglyMeasurable) 1
    exact Filter.Eventually.of_forall (fun r => by split_ifs <;> norm_num)
  have hs : IntegrableOn (fun r : ℝ => (if r ≤ d.value x y then (1 : ℝ) else 0) -
      (if r ≤ d.M then (1 : ℝ) else 0)) I := hoc.sub hgc
  have hx := (d.integrable_outsideIndicator hn x).integrableOn (s := I)
  have hy := (d.integrable_outsideIndicator hn y).integrableOn (s := I)
  have ha : IntegrableOn (fun r : ℝ => (if r ≤ d.value x y then (1 : ℝ) else 0) -
      (if r ≤ d.M then (1 : ℝ) else 0) + d.outsideIndicator r x) I := hs.add hx
  have he : (∫ r in I, d.pairOverlap r x y) =
      (∫ r in I, if r ≤ d.value x y then (1 : ℝ) else 0) -
      (∫ r in I, if r ≤ d.M then (1 : ℝ) else 0) +
      (∫ r in I, d.outsideIndicator r x) + (∫ r in I, d.outsideIndicator r y) := by
    calc
      _ = ∫ r in I, ((if r ≤ d.value x y then (1 : ℝ) else 0) -
          (if r ≤ d.M then 1 else 0) + d.outsideIndicator r x + d.outsideIndicator r y) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro r _
        simp only [pairOverlap_formula, share, hxy, false_or, giantIndicator,
          d.giants_cutoff hn]
      _ = _ := by rw [integral_add ha hy, integral_add hs hx, integral_sub hoc hgc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (d.pairOverlap_zero_compl hn x y hxy)] at he
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (d.outsideIndicator_zero_compl hn x),
    setIntegral_eq_integral_of_forall_compl_eq_zero (d.outsideIndicator_zero_compl hn y)] at he
  change d.overlapLength x y hxy = _ at he
  dsimp only [I] at he
  rw [integral_cutoff d.radius_nonneg (abs_le.mp (d.abs_value_le_radius x y)),
    integral_cutoff d.radius_nonneg (d.M_bounds hn)] at he
  change d.overlapLength x y hxy = _ - _ + d.potential x + d.potential y at he
  linarith

lemma potential_nonneg (x : P) : 0 ≤ d.potential x :=
  integral_nonneg (fun r => (d.outsideIndicator_bounds r x).1)

lemma overlapLength_nonneg (x y : P) (hxy : x ≠ y) : 0 ≤ d.overlapLength x y hxy :=
  integral_nonneg (fun r => (d.pairOverlap_bounds r x y).1)

lemma integral_bound_supported {f : ℝ → ℝ} {R C : ℝ} (hR : 0 ≤ R)
    (hi : Integrable f) (hb : ∀ r, f r ≤ C)
    (hz : ∀ r ∉ Set.Icc (-R) R, f r = 0) : (∫ r, f r) ≤ 2*R*C := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hh := integral_mono (hi.integrableOn (s := Set.Icc (-R) R))
    (integrableOn_const (s := Set.Icc (-R) R) (μ := volume)
      (C := C) (measure_Icc_lt_top.ne)) (fun r => hb r)
  rw [setIntegral_const] at hh
  simp only [Measure.real, Real.volume_Icc, sub_neg_eq_add,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ R+R), smul_eq_mul] at hh
  nlinarith

lemma potential_le (hn : 2 ≤ Fintype.card P) (x : P) : d.potential x ≤ 2*d.radius := by
  have hh := integral_bound_supported d.radius_nonneg (d.integrable_outsideIndicator hn x)
    (fun r => (d.outsideIndicator_bounds r x).2) (d.outsideIndicator_zero_compl hn x)
  change d.potential x ≤ _ at hh
  simpa only [mul_one] using hh

lemma overlapLength_le (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    d.overlapLength x y hxy ≤ 4*d.radius := by
  have hh := integral_bound_supported d.radius_nonneg (d.integrable_pairOverlap hn x y hxy)
    (fun r => (d.pairOverlap_bounds r x y).2) (d.pairOverlap_zero_compl hn x y hxy)
  change d.overlapLength x y hxy ≤ _ at hh
  linarith

lemma zero_values (hn : 2 ≤ Fintype.card P) (hzero : ∀ x y, d.value x y = 0) :
    d.M = 0 ∧ (∀ x, d.potential x = 0) ∧
      (∀ x y (hxy : x ≠ y), d.overlapLength x y hxy = 0) := by
  have hr : d.radius = 0 := by simp [radius, hzero]
  refine ⟨?_, ?_, ?_⟩
  · have := d.M_bounds hn
    rw [hr] at this
    linarith [this.1, this.2]
  · intro x
    have := d.potential_le hn x
    rw [hr] at this
    linarith [d.potential_nonneg x]
  · intro x y hxy
    have := d.overlapLength_le hn x y hxy
    rw [hr] at this
    linarith [d.overlapLength_nonneg x y hxy]

/- Joint measurability and averaging over a family of realized hierarchies. -/
section Param
variable {Ω : Type u3} [MeasurableSpace Ω] (D : Ω → Depth P)
  (hD : ∀ x y, Measurable (fun ω => (D ω).value x y))
  (R : Ω → ℝ) (hR : Measurable R)
include hD hR

omit [DecidableEq P] in
lemma measurable_cell_param (x : P) : Measurable (fun ω => (D ω).cell (R ω) x) := by
  apply measurable_finset_iff.mpr
  intro y
  simp only [mem_cell, share]
  exact measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le hR (hD x y)))

lemma measurable_cells_param : Measurable (fun ω => (D ω).cells (R ω)) := by
  have hm : Measurable (fun ω => fun x : P => (D ω).cell (R ω) x) :=
    measurable_pi_iff.mpr (measurable_cell_param D hD R hR)
  exact (measurable_of_finite (fun f : P → Finset P => Finset.univ.image f)).comp hm

lemma measurable_giants_param : Measurable (fun ω => (D ω).giants (R ω)) :=
  (measurable_of_finite (fun s : Finset (Finset P) =>
    s.filter (fun C : Finset P => Fintype.card P < 2*C.card))).comp
      (measurable_cells_param D hD R hR)

lemma measurable_giant_param : Measurable (fun ω => (D ω).giant (R ω)) :=
  (measurable_of_finite (fun s : Finset (Finset P) => s.biUnion id)).comp
    (measurable_giants_param D hD R hR)

lemma measurable_giantIndicator_param : Measurable (fun ω => (D ω).giantIndicator (R ω)) :=
  (measurable_of_finite (fun s : Finset (Finset P) => if s.Nonempty then (1 : ℝ) else 0)).comp
    (measurable_giants_param D hD R hR)

lemma measurable_outsideIndicator_param (x : P) : Measurable (fun ω => (D ω).outsideIndicator (R ω) x) := by
  have hm := (measurable_giants_param D hD R hR).prodMk (measurable_giant_param D hD R hR)
  exact (measurable_of_finite
    (fun st : Finset (Finset P) × Finset P => if st.1.Nonempty ∧ x ∉ st.2 then (1 : ℝ) else 0)).comp hm

lemma measurable_pairOverlap_param (x y : P) : Measurable (fun ω => (D ω).pairOverlap (R ω) x y) := by
  have hm : Measurable (fun ω => if (D ω).share (R ω) x y then (1:ℝ) else 0) := by
    apply Measurable.ite _ measurable_const measurable_const
    apply measurableSet_setOfPred.mpr
    exact measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le hR (hD x y)))
  have hh : Measurable (fun ω => (if (D ω).share (R ω) x y then (1:ℝ) else 0) -
      (D ω).giantIndicator (R ω) + (D ω).outsideIndicator (R ω) x + (D ω).outsideIndicator (R ω) y) :=
    ((hm.sub (measurable_giantIndicator_param D hD R hR)).add
    (measurable_outsideIndicator_param D hD R hR x)).add
    (measurable_outsideIndicator_param D hD R hR y)
  simpa only [pairOverlap_formula, Pi.add_apply, Pi.sub_apply] using hh

omit hR
lemma measurable_potential_param (x : P) : Measurable (fun ω => (D ω).potential x) := by
  have hm : Measurable (fun p : Ω × ℝ => (D p.1).outsideIndicator p.2 x) :=
    measurable_outsideIndicator_param (P := P) (Ω := Ω × ℝ) (fun p : Ω × ℝ => D p.1)
      (fun x y => (hD x y).comp measurable_fst) Prod.snd measurable_snd x
  simpa only [potential] using hm.stronglyMeasurable.integral_prod_right.measurable

lemma measurable_overlapLength_param (x y : P) (hxy : x ≠ y) :
    Measurable (fun ω => (D ω).overlapLength x y hxy) := by
  have hm : Measurable (fun p : Ω × ℝ => (D p.1).pairOverlap p.2 x y) :=
    measurable_pairOverlap_param (P := P) (Ω := Ω × ℝ) (fun p : Ω × ℝ => D p.1)
      (fun x y => (hD x y).comp measurable_fst) Prod.snd measurable_snd x y
  simpa only [overlapLength] using hm.stronglyMeasurable.integral_prod_right.measurable

lemma measurable_M_param (hn : 2 ≤ Fintype.card P) : Measurable (fun ω => (D ω).M) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ : Finset P).card by simpa using (show 1 < Fintype.card P by omega))
  have hh := (((hD x y).sub (measurable_overlapLength_param D hD x y hxy)).add
    (measurable_potential_param D hD x)).add (measurable_potential_param D hD y)
  have he : (fun ω => (D ω).value x y - (D ω).overlapLength x y hxy +
      (D ω).potential x + (D ω).potential y) = (fun ω => (D ω).M) := by
    funext ω
    have := (D ω).depth_identity hn x y hxy
    linarith
  change Measurable (fun ω => (D ω).value x y - (D ω).overlapLength x y hxy +
      (D ω).potential x + (D ω).potential y) at hh
  rwa [he] at hh

variable {μ : Measure Ω} (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
include hi

omit [DecidableEq P] in
omit hD in
lemma integrable_radius_param : Integrable (fun ω => (D ω).radius) μ := by
  unfold radius
  exact integrable_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => (hi x y).abs))

lemma integrable_potential_param (hn : 2 ≤ Fintype.card P) (x : P) :
    Integrable (fun ω => (D ω).potential x) μ := by
  apply Integrable.mono' ((integrable_radius_param D hi).const_mul 2)
    (measurable_potential_param D hD x).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg ((D ω).potential_nonneg x)]
  exact (D ω).potential_le hn x

lemma integrable_overlapLength_param (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    Integrable (fun ω => (D ω).overlapLength x y hxy) μ := by
  apply Integrable.mono' ((integrable_radius_param D hi).const_mul 4)
    (measurable_overlapLength_param D hD x y hxy).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg ((D ω).overlapLength_nonneg x y hxy)]
  exact (D ω).overlapLength_le hn x y hxy

lemma integrable_M_param (hn : 2 ≤ Fintype.card P) : Integrable (fun ω => (D ω).M) μ := by
  apply Integrable.mono' (integrable_radius_param D hi) (measurable_M_param D hD hn).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ((D ω).M_bounds hn)

lemma integral_depth_identity (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    (∫ ω, (D ω).value x y ∂μ) =
      (∫ ω, (D ω).M ∂μ) + (∫ ω, (D ω).overlapLength x y hxy ∂μ) -
      (∫ ω, (D ω).potential x ∂μ) - (∫ ω, (D ω).potential y ∂μ) := by
  have hiM := integrable_M_param D hD hi hn
  have hiL := integrable_overlapLength_param D hD hi hn x y hxy
  have hix := integrable_potential_param D hD hi hn x
  have hiy := integrable_potential_param D hD hi hn y
  calc
    _ = ∫ ω, (D ω).M + (D ω).overlapLength x y hxy - (D ω).potential x - (D ω).potential y ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω => (D ω).depth_identity hn x y hxy)
    _ = _ := by
      have h₁ : Integrable (fun ω => (D ω).M + (D ω).overlapLength x y hxy) μ := hiM.add hiL
      have h₂ : Integrable (fun ω => (D ω).M + (D ω).overlapLength x y hxy - (D ω).potential x) μ := h₁.sub hix
      rw [integral_sub h₂ hiy, integral_sub h₁ hix, integral_add hiM hiL]
end Param

end Depth
end WeakPinned.Hierarchy

end
end
end

end OAI

end

-- Adapted from Erdos1087/RandomGrids.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/RandomGrids.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: direct import of the previous local module for the isolated arithmetic argument.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology

/- Square-grid construction and the finite-shift sharing law. -/

noncomputable section
open MeasureTheory
open scoped Topology ENNReal
namespace WeakPinned.Grid

def bin (l s x : ℝ) : ℤ := ⌊(x-s)/l⌋
def shares (l s x y : ℝ) : ℝ := if bin l s x = bin l s y then 1 else 0

lemma bin_period {l : ℝ} (hl : 0 < l) (s x : ℝ) :
    bin l (s+l) x = bin l s x - 1 := by
  unfold bin
  rw [show (x-(s+l))/l = (x-s)/l - 1 by field_simp; ring]
  exact Int.floor_sub_one _

lemma shares_period {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    Function.Periodic (fun s => shares l s x y) l := by
  intro s
  simp [shares, bin_period hl]

lemma shares_symm (l s x y : ℝ) : shares l s x y = shares l s y x := by
  simp only [shares, eq_comm]

lemma measurable_shares (l x y : ℝ) : Measurable (fun s => shares l s x y) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun
    (((measurable_const.sub measurable_id).div_const l).floor)
    (((measurable_const.sub measurable_id).div_const l).floor)

lemma bin_small_shift {l x s : ℝ} (hl : 0 < l) (hs : s ∈ Set.Ioc x (x+l)) :
    bin l s x = -1 := by
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hl).mpr
    norm_num
    linarith [hs.2]
  · apply (div_lt_iff₀ hl).mpr
    norm_num
    linarith [hs.1]

lemma shares_small_shift {l x y s : ℝ} (hl : 0 < l) (hxy : x ≤ y)
    (hs : s ∈ Set.Ioc x (x+l)) : shares l s x y = if y < s then 1 else 0 := by
  have he : bin l s y = -1 ↔ y < s := by
    simp only [bin, Int.floor_eq_iff]
    constructor
    · intro h
      have := (div_lt_iff₀ hl).mp h.2
      norm_num at this
      linarith
    · intro h
      constructor
      · apply (le_div_iff₀ hl).mpr
        norm_num
        linarith [hs.2]
      · apply (div_lt_iff₀ hl).mpr
        norm_num
        linarith
  simp only [shares, bin_small_shift hl hs, eq_comm (a := (-1 : ℤ))]
  simp only [he]

lemma shares_integral {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    (∫ s : ℝ in Set.Ioc 0 l, shares l s x y) = max 0 (l-|x-y|) := by
  wlog hxy : x ≤ y
  · simpa only [shares_symm l _ x y, abs_sub_comm x y] using this hl y x (le_of_not_ge hxy)
  have hp := (shares_period hl x y).intervalIntegral_add_eq 0 x
  simp only [zero_add] at hp
  rw [intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_of_le (by linarith : x ≤ x+l)] at hp
  rw [hp]
  have he : (∫ s : ℝ in Set.Ioc x (x+l), shares l s x y) =
      ∫ s : ℝ in Set.Ioc x (x+l), if y < s then (1 : ℝ) else 0 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact shares_small_shift hl hxy hs
  rw [he]
  change (∫ s : ℝ in Set.Ioc x (x+l), (Set.Ioi y).indicator (fun _ => (1 : ℝ)) s) = _
  rw [setIntegral_indicator measurableSet_Ioi]
  rw [show Set.Ioc x (x+l) ∩ Set.Ioi y = Set.Ioc y (x+l) by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩; exact ⟨h₃,h₂⟩
    · intro h; exact ⟨⟨hxy.trans_lt h.1,h.2⟩,h.1⟩]
  rw [setIntegral_const]
  simp only [Measure.real, Real.volume_Ioc, smul_eq_mul, mul_one, ENNReal.toReal_ofReal']
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  rw [max_comm]
  congr 1
  ring

lemma shares_integrableOn (l x y a b : ℝ) :
    IntegrableOn (fun s => shares l s x y) (Set.Ioc a b) := by
  apply IntegrableOn.of_bound measure_Ioc_lt_top (measurable_shares l x y).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun s => by unfold shares; split_ifs <;> norm_num)

/-- Independent uniform shifts in the two axes give a product of overlap lengths.
    This integral is unnormalized planar Lebesgue mass. -/
lemma square_shares_integral {l : ℝ} (hl : 0 < l) (x y : ℝ × ℝ) :
    (∫ s₁ : ℝ in Set.Ioc 0 l, ∫ s₂ : ℝ in Set.Ioc 0 l,
      shares l s₁ x.1 y.1 * shares l s₂ x.2 y.2) =
      max 0 (l-|x.1-y.1|) * max 0 (l-|x.2-y.2|) := by
  simp_rw [integral_const_mul]
  rw [integral_mul_const, shares_integral hl, shares_integral hl]

lemma shares_gap {l : ℝ} (hl : 0 < l) {s x y : ℝ}
    (h : bin l s x = bin l s y) : |x-y| < l := by
  have hx := Int.floor_le ((x-s)/l)
  have hy := Int.lt_floor_add_one ((y-s)/l)
  have hx' := Int.floor_le ((y-s)/l)
  have hy' := Int.lt_floor_add_one ((x-s)/l)
  change (bin l s x : ℝ) ≤ (x-s)/l at hx
  change (y-s)/l < (bin l s y : ℝ) + 1 at hy
  change (bin l s y : ℝ) ≤ (y-s)/l at hx'
  change (x-s)/l < (bin l s x : ℝ) + 1 at hy'
  rw [h] at hx hy'
  rw [abs_lt]
  constructor
  · have : (y-s)/l < (x-s)/l+1 := by linarith
    have hh := (div_lt_iff₀ hl).mp this
    field_simp at hh
    linarith
  · have : (x-s)/l < (y-s)/l+1 := by linarith
    have hh := (div_lt_iff₀ hl).mp this
    field_simp at hh
    linarith

lemma bin_double {l : ℝ} (hl : 0 < l) (s x : ℝ) (b : ℤ) :
    bin (2*l) (s+b*l) x = (bin l s x-b)/2 := by
  unfold bin
  rw [show (x-(s+b*l))/(2*l) = ((x-s)/l-b)/2 by field_simp; ring]
  have hh := Int.floor_div_natCast (((x-s)/l)-(b:ℝ)) 2
  norm_num only [Nat.cast_ofNat, Int.floor_sub_intCast] at hh
  exact hh

lemma nested_bins {l : ℝ} (hl : 0 < l) (s x y : ℝ) (b : ℤ)
    (h : bin l s x = bin l s y) : bin (2*l) (s+b*l) x = bin (2*l) (s+b*l) y := by
  rw [bin_double hl, bin_double hl, h]

/-- Normalized Lebesgue measure on a half-open interval of positive length. -/
def uniformInterval (l : ℝ) : Measure ℝ :=
  (ENNReal.ofReal l)⁻¹ • volume.restrict (Set.Ioc 0 l)

lemma uniformInterval_probability {l : ℝ} (hl : 0 < l) :
    IsProbabilityMeasure (uniformInterval l) := by
  constructor
  simp only [uniformInterval, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hl)) ENNReal.ofReal_ne_top

instance uniformInterval_finite (l : ℝ) : IsFiniteMeasure (uniformInterval l) := by
  by_cases hl : 0 < l
  · let := uniformInterval_probability hl
    infer_instance
  · have hz : uniformInterval l = 0 := by
      simp [uniformInterval, Set.Ioc_eq_empty_of_le (not_lt.mp hl)]
    rw [hz]
    infer_instance

lemma translate_restrict_Ioc (l : ℝ) :
    (volume.restrict (Set.Ioc 0 l)).map (fun x => x+l) =
      volume.restrict (Set.Ioc l (l+l)) := by
  have hh := (measurePreserving_add_right volume l).restrict_preimage
    (measurableSet_Ioc (a := l) (b := l+l))
  have he : (fun x : ℝ => x+l) ⁻¹' Set.Ioc l (l+l) = Set.Ioc 0 l := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he] at hh
  exact hh.map_eq

open ProbabilityTheory in
/-- A fair binary step of length `l`. -/
def binaryStep (l : ℝ) : Measure ℝ := bernoulliMeasure 0 l ⟨1/2, by norm_num⟩

instance binaryStep_probability (l : ℝ) : IsProbabilityMeasure (binaryStep l) := by
  unfold binaryStep
  infer_instance

lemma binaryStep_eq (l : ℝ) :
    binaryStep l = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac l := by
  simp only [binaryStep, ProbabilityTheory.bernoulliMeasure_def]
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  congr 2
  · rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((1:ℝ)/2) = _
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (1-(1:ℝ)/2) = _
    norm_num only [show (1-(1:ℝ)/2) = 1/2 by norm_num]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

lemma uniform_double {l : ℝ} (hl : 0 < l) :
    (uniformInterval l).conv (binaryStep l) = uniformInterval (2*l) := by
  rw [binaryStep_eq, Measure.conv_add, Measure.conv_smul_right,
    Measure.conv_smul_right, Measure.conv_dirac_zero, Measure.conv_dirac]
  rw [uniformInterval, Measure.map_smul, translate_restrict_Ioc]
  have hu : Set.Ioc 0 l ∪ Set.Ioc l (l+l) = Set.Ioc 0 (2*l) := by
    rw [Set.Ioc_union_Ioc_eq_Ioc hl.le (by linarith)]
    congr 1; linarith
  have hd : Disjoint (Set.Ioc 0 l) (Set.Ioc l (l+l)) :=
    Set.disjoint_left.mpr (by intro x h₁ h₂; exact (not_lt_of_ge h₁.2) h₂.1)
  rw [smul_smul, smul_smul, ← smul_add, ← Measure.restrict_union hd measurableSet_Ioc, hu]
  congr 1
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [ENNReal.mul_inv]

/-- One initial uniform shift followed by independent fair coarsening bits,
    before introducing phase and orientation. -/
def incrementLaw : ℕ → Measure ℝ
  | 0 => uniformInterval 1
  | n+1 => binaryStep (2^n)

instance incrementLaw_probability (n : ℕ) : IsProbabilityMeasure (incrementLaw n) := by
  cases n with
  | zero => exact uniformInterval_probability zero_lt_one
  | succ n => exact binaryStep_probability _

def axisLaw : Measure (ℕ → ℝ) := Measure.infinitePi incrementLaw
instance axisLaw_probability : IsProbabilityMeasure axisLaw := by
  unfold axisLaw
  infer_instance

def shift (n : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (n+1), ω i

lemma measurable_shift (n : ℕ) : Measurable (shift n) := by
  exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)

lemma shift_zero (ω : ℕ → ℝ) : shift 0 ω = ω 0 := by simp [shift]
lemma shift_succ (n : ℕ) (ω : ℕ → ℝ) :
    shift (n+1) ω = shift n ω + ω (n+1) := by simp [shift, Finset.sum_range_succ]

lemma map_shift (n : ℕ) : axisLaw.map (shift n) = uniformInterval (2^n) := by
  induction n with
  | zero =>
      simp only [pow_zero]
      rw [show shift 0 = (fun ω => ω 0) by funext ω; exact shift_zero ω]
      exact Measure.infinitePi_map_eval incrementLaw 0
  | succ n ih =>
      have hind := ProbabilityTheory.iIndepFun_infinitePi
        (P := incrementLaw) (X := fun _ => id) (fun _ => measurable_id)
      have hi := hind.indepFun_finsetSum_of_notMem
        (fun i => measurable_pi_apply i) (s := Finset.range (n+1)) (i := n+1) (by simp)
      have he : (∑ j ∈ Finset.range (n+1), (fun ω : ℕ → ℝ => id (ω j))) = shift n := by
        funext ω
        simp [shift]
      rw [he] at hi
      have hm := hi.map_add_eq_map_conv_map₀ (measurable_shift n).aemeasurable
        (measurable_pi_apply (n+1)).aemeasurable
      change axisLaw.map (fun ω => shift n ω + ω (n+1)) = _ at hm
      simp only [← shift_succ] at hm
      change axisLaw.map (shift (n+1)) = (axisLaw.map (shift n)).conv ((Measure.infinitePi incrementLaw).map (fun f => f (n+1))) at hm
      rw [ih, Measure.infinitePi_map_eval incrementLaw (n+1)] at hm
      rw [incrementLaw, uniform_double (by positivity)] at hm
      simpa only [pow_succ, mul_comm (2^n) (2:ℝ)] using hm

lemma integral_uniform_shares {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    (∫ s, shares l s x y ∂uniformInterval l) = max 0 (1-|x-y|/l) := by
  rw [uniformInterval, integral_smul_measure, shares_integral hl]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hl.le, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hl.le), mul_zero]
  congr 1
  field_simp

lemma integral_shift_shares (n : ℕ) (x y : ℝ) :
    (∫ ω, shares (2^n) (shift n ω) x y ∂axisLaw) =
      max 0 (1-|x-y|/(2^n)) := by
  rw [← integral_map (measurable_shift n).aemeasurable
    (measurable_shares (2^n) x y).aestronglyMeasurable, map_shift]
  exact integral_uniform_shares (by positivity) x y

lemma integral_shares_nat_periods {l : ℝ} (hl : 0 < l) (k : ℕ) (x y : ℝ) :
    (∫ s in Set.Ioc 0 (k*l), shares l s x y) = (k:ℝ)*max 0 (l-|x-y|) := by
  have hh := (shares_period hl x y).intervalIntegral_add_zsmul_eq (k:ℤ) 0
    (fun a b => ⟨shares_integrableOn l x y a b, shares_integrableOn l x y b a⟩)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ k*l),
    intervalIntegral.integral_of_le hl.le, shares_integral hl] at hh
  exact hh

/-- The fine-scale shift is the original unit shift. Its sharing law is still
    the correct uniform-modulo-side law, not a fresh independent grid. -/
lemma integral_fine_shares (n : ℕ) (x y : ℝ) :
    (∫ ω, shares ((2:ℝ)^(- (n:ℤ))) (shift 0 ω) x y ∂axisLaw) =
      max 0 (1-|x-y|/((2:ℝ)^(- (n:ℤ)))) := by
  rw [← integral_map (measurable_shift 0).aemeasurable
    (measurable_shares _ x y).aestronglyMeasurable, map_shift]
  simp only [pow_zero, uniformInterval, ENNReal.ofReal_one, inv_one, one_smul]
  have hl : 0 < (2:ℝ)^(-(n:ℤ)) := by positivity
  have he : ((2^n:ℕ):ℝ)*(2:ℝ)^(-(n:ℤ)) = 1 := by
    simp [zpow_neg, zpow_natCast]
  have hh := integral_shares_nat_periods hl (2^n) x y
  rw [he] at hh
  rw [hh, mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ ((2^n:ℕ):ℝ)), mul_zero]
  congr 1
  simp only [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_inv_eq_mul]
  field_simp

lemma binaryStep_ae (l : ℝ) : ∀ᵐ x ∂binaryStep l, x = 0 ∨ x = l := by
  rw [binaryStep_eq]
  simp only [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (by measurability)).mpr (Or.inl rfl)
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (by measurability)).mpr (Or.inr rfl)

lemma axis_increment_ae (n : ℕ) :
    ∀ᵐ ω ∂axisLaw, ω (n+1) = 0 ∨ ω (n+1) = (2:ℝ)^n := by
  have hh : ∀ᵐ x ∂incrementLaw (n+1), x = 0 ∨ x = (2:ℝ)^n := binaryStep_ae _
  apply ae_of_ae_map (μ := axisLaw) (f := fun ω : ℕ → ℝ => ω (n+1))
    (p := fun x : ℝ => x = 0 ∨ x = (2:ℝ)^n) (measurable_pi_apply (n+1)).aemeasurable
  simpa only [axisLaw, Measure.infinitePi_map_eval] using hh

lemma bins_nested_ae (n : ℕ) (x y : ℝ) :
    ∀ᵐ ω ∂axisLaw, bin (2^n) (shift n ω) x = bin (2^n) (shift n ω) y →
      bin (2^(n+1)) (shift (n+1) ω) x = bin (2^(n+1)) (shift (n+1) ω) y := by
  filter_upwards [axis_increment_ae n] with ω hω
  intro h
  rcases hω with hω | hω
  · simpa only [shift_succ, hω, pow_succ, mul_comm (2^n) (2:ℝ),
      Int.cast_zero, zero_mul, add_zero] using nested_bins (by positivity) (shift n ω) x y 0 h
  · simpa only [shift_succ, hω, pow_succ, mul_comm (2^n) (2:ℝ),
      Int.cast_one, one_mul] using nested_bins (by positivity) (shift n ω) x y 1 h

/-- Both independent axis constructions, before phase and rotation. -/
abbrev GridSample := (ℕ → ℝ) × (ℕ → ℝ)
def squareLaw : Measure GridSample := axisLaw.prod axisLaw
instance squareLaw_probability : IsProbabilityMeasure squareLaw := by
  unfold squareLaw
  infer_instance

def shiftZ (m : ℤ) (ω : ℕ → ℝ) : ℝ := shift m.toNat ω

def shareAt (m : ℤ) (ω : GridSample) (x y : ℝ × ℝ) : Prop :=
  bin ((2:ℝ)^m) (shiftZ m ω.1) x.1 = bin ((2:ℝ)^m) (shiftZ m ω.1) y.1 ∧
  bin ((2:ℝ)^m) (shiftZ m ω.2) x.2 = bin ((2:ℝ)^m) (shiftZ m ω.2) y.2

lemma measurableSet_shareAt (m : ℤ) (x y : ℝ × ℝ) :
    MeasurableSet {ω | shareAt m ω x y} := by
  unfold shareAt bin shiftZ
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun
      (((measurable_const.sub ((measurable_shift _).comp measurable_fst)).div_const _).floor)
      (((measurable_const.sub ((measurable_shift _).comp measurable_fst)).div_const _).floor)
  · exact measurableSet_eq_fun
      (((measurable_const.sub ((measurable_shift _).comp measurable_snd)).div_const _).floor)
      (((measurable_const.sub ((measurable_shift _).comp measurable_snd)).div_const _).floor)

lemma integral_shiftZ_shares (m : ℤ) (x y : ℝ) :
    (∫ ω, shares ((2:ℝ)^m) (shiftZ m ω) x y ∂axisLaw) =
      max 0 (1-|x-y|/((2:ℝ)^m)) := by
  cases m with
  | ofNat n =>
      change (∫ ω, shares ((2:ℝ)^(n:ℤ)) (shift n ω) x y ∂axisLaw) =
        max 0 (1-|x-y|/((2:ℝ)^(n:ℤ)))
      simpa only [zpow_natCast] using integral_shift_shares n x y
  | negSucc n =>
      simpa [shiftZ, Int.negSucc_eq, Int.toNat_of_nonpos] using
        integral_fine_shares (n+1) x y

lemma sharing_probability (m : ℤ) (x y : ℝ × ℝ) :
    squareLaw.real {ω | shareAt m ω x y} =
      max 0 (1-|x.1-y.1|/((2:ℝ)^m)) * max 0 (1-|x.2-y.2|/((2:ℝ)^m)) := by
  rw [← integral_indicator_one (measurableSet_shareAt m x y)]
  have he : (fun ω : GridSample => Set.indicator {ω | shareAt m ω x y} 1 ω) =
      (fun ω => shares ((2:ℝ)^m) (shiftZ m ω.1) x.1 y.1 *
        shares ((2:ℝ)^m) (shiftZ m ω.2) x.2 y.2) := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq, shareAt, shares, Pi.one_apply]
    by_cases h₁ : bin ((2:ℝ)^m) (shiftZ m ω.1) x.1 = bin ((2:ℝ)^m) (shiftZ m ω.1) y.1 <;>
      by_cases h₂ : bin ((2:ℝ)^m) (shiftZ m ω.2) x.2 = bin ((2:ℝ)^m) (shiftZ m ω.2) y.2 <;>
      simp [h₁,h₂]
  rw [he, squareLaw, integral_prod_mul (fun ω : ℕ → ℝ => shares ((2:ℝ)^m) (shiftZ m ω) x.1 y.1)
    (fun ω : ℕ → ℝ => shares ((2:ℝ)^m) (shiftZ m ω) x.2 y.2),
    integral_shiftZ_shares, integral_shiftZ_shares]

lemma max_sharing_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - max 0 (1-a) * max 0 (1-b) ≤ a+b := by
  by_cases ha' : a ≤ 1
  · by_cases hb' : b ≤ 1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [mul_nonneg ha hb]
    · rw [max_eq_left (show 1-b ≤ 0 by linarith)]
      nlinarith
  · rw [max_eq_left (by linarith)]
    nlinarith

lemma separation_probability_le (m : ℤ) (x y : ℝ × ℝ) :
    squareLaw.real {ω | ¬ shareAt m ω x y} ≤
      (|x.1-y.1|+|x.2-y.2|)/((2:ℝ)^m) := by
  change squareLaw.real {ω | shareAt m ω x y}ᶜ ≤ _
  rw [measureReal_compl (measurableSet_shareAt m x y), probReal_univ,
    sharing_probability, add_div]
  exact max_sharing_bound (by positivity) (by positivity)

lemma share_eventually_exists (x y : ℝ × ℝ) :
    ∀ᵐ ω ∂squareLaw, ∃ n : ℕ, shareAt n ω x y := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ (measureReal_nonneg)
  have hb (n : ℕ) : squareLaw.real {ω | ¬ ∃ n : ℕ, shareAt n ω x y} ≤
      (|x.1-y.1|+|x.2-y.2|)/((2:ℝ)^n) := by
    refine (measureReal_mono (s₂ := {ω | ¬ shareAt (n:ℤ) ω x y})
      (by intro ω h hn; exact h ⟨n, hn⟩)).trans ?_
    simpa only [zpow_natCast] using separation_probability_le (n:ℤ) x y
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))) hb

lemma axis_nestedZ_ae (m : ℤ) (x y : ℝ) :
    ∀ᵐ ω ∂axisLaw, bin ((2:ℝ)^m) (shiftZ m ω) x = bin ((2:ℝ)^m) (shiftZ m ω) y →
      bin ((2:ℝ)^(m+1)) (shiftZ (m+1) ω) x = bin ((2:ℝ)^(m+1)) (shiftZ (m+1) ω) y := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega]
    simpa only [shiftZ, Int.toNat_natCast, zpow_natCast] using bins_nested_ae n x y
  · have hm' : m+1 ≤ 0 := by omega
    filter_upwards with ω
    intro h
    simp only [shiftZ, Int.toNat_of_nonpos (by omega : m ≤ 0)] at h
    have hh := nested_bins (by positivity : 0 < (2:ℝ)^m) (shift 0 ω) x y 0
    simpa only [shiftZ, Int.toNat_of_nonpos (by omega : m ≤ 0),
      Int.toNat_of_nonpos hm', zpow_add₀ (by norm_num : (2:ℝ)≠0), zpow_one,
      mul_comm ((2:ℝ)^m) (2:ℝ), Int.cast_zero, zero_mul, add_zero] using hh h

lemma shareAt_nested_ae (m : ℤ) (x y : ℝ × ℝ) :
    ∀ᵐ ω ∂squareLaw, shareAt m ω x y → shareAt (m+1) ω x y := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (axis_nestedZ_ae m x.1 y.1),
    Measure.quasiMeasurePreserving_snd.ae (axis_nestedZ_ae m x.2 y.2)] with ω hx hy
  exact fun h => ⟨hx h.1, hy h.2⟩

lemma shareAt_symm (m : ℤ) (ω : GridSample) (x y : ℝ × ℝ) :
    shareAt m ω x y ↔ shareAt m ω y x := by simp [shareAt, eq_comm]
lemma shareAt_trans (m : ℤ) (ω : GridSample) (x y z : ℝ × ℝ)
    (hxy : shareAt m ω x y) (hyz : shareAt m ω y z) : shareAt m ω x z :=
  ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

lemma shareAt_bddBelow (ω : GridSample) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    BddBelow {m : ℤ | shareAt m ω x y} := by
  have bound {a b : ℝ} (h : a ≠ b) (f : ℤ → ℝ) :
      BddBelow {m : ℤ | bin ((2:ℝ)^m) (f m) a = bin ((2:ℝ)^m) (f m) b} := by
    obtain ⟨k,hk⟩ := exists_mem_Ico_zpow (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num : (1:ℝ)<2)
    refine ⟨k, fun m hm => ?_⟩
    have hh := shares_gap (by positivity : 0 < (2:ℝ)^m) hm
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hk.1.trans hh.le)
  by_cases h₁ : x.1 = y.1
  · have h₂ : x.2 ≠ y.2 := fun h₂ => hxy (Prod.ext h₁ h₂)
    exact (bound h₂ (fun m => shiftZ m ω.2)).mono (fun _ h => h.2)
  · exact (bound h₁ (fun m => shiftZ m ω.1)).mono (fun _ h => h.1)

def minScale (ω : GridSample) (x y : ℝ × ℝ) : ℤ := sInf {m | shareAt m ω x y}

def gridDepth (ω : GridSample) (x y : ℝ × ℝ) : ℝ :=
  -(minScale ω x y : ℝ) * Real.log 2

lemma minScale_symm (ω : GridSample) (x y : ℝ × ℝ) :
    minScale ω x y = minScale ω y x := by
  unfold minScale
  congr 1
  ext m
  exact shareAt_symm m ω x y

lemma minScale_mem {ω : GridSample} {x y : ℝ × ℝ} (hxy : x ≠ y)
    (he : ∃ m, shareAt m ω x y) : shareAt (minScale ω x y) ω x y :=
  Int.csInf_mem he (shareAt_bddBelow ω hxy)

lemma minScale_le {ω : GridSample} {x y : ℝ × ℝ} (hxy : x ≠ y)
    {m : ℤ} (hm : shareAt m ω x y) : minScale ω x y ≤ m :=
  csInf_le (shareAt_bddBelow ω hxy) hm

lemma shareAt_iff_minScale_le {ω : GridSample} {x y : ℝ × ℝ} (hxy : x ≠ y)
    (he : ∃ m, shareAt m ω x y)
    (hn : ∀ m, shareAt m ω x y → shareAt (m+1) ω x y) (m : ℤ) :
    shareAt m ω x y ↔ minScale ω x y ≤ m := by
  constructor
  · exact minScale_le hxy
  · intro hm
    have hmono : Monotone (fun k => shareAt k ω x y) := monotone_int_of_le_succ hn
    exact hmono hm (minScale_mem hxy he)

lemma minScale_eq_iff {ω : GridSample} {x y : ℝ × ℝ} (hxy : x ≠ y) (m : ℤ) :
    minScale ω x y = m ↔
      (shareAt m ω x y ∧ ∀ k : ℤ, k < m → ¬ shareAt k ω x y) ∨
      (m = 0 ∧ ¬ ∃ k : ℤ, shareAt k ω x y) := by
  by_cases he : ∃ k, shareAt k ω x y
  · have hs := minScale_mem hxy he
    constructor
    · intro h
      left
      rw [h] at hs
      refine ⟨hs, fun k hk hks => ?_⟩
      have hh := minScale_le hxy hks
      omega
    · rintro (⟨hm,hmin⟩ | ⟨_,hn⟩)
      · apply le_antisymm (minScale_le hxy hm)
        by_contra h
        exact hmin _ (by omega) hs
      · exact False.elim (hn he)
  · have hz : minScale ω x y = 0 := by
      unfold minScale
      rw [show {m | shareAt m ω x y} = ∅ by ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]; exact iff_false_intro (fun h => he ⟨m,h⟩)]
      exact Int.csInf_empty
    simp only [hz]
    constructor
    · intro hm
      exact Or.inr ⟨hm.symm,he⟩
    · rintro (⟨hm,_⟩ | ⟨rfl,_⟩)
      · exact False.elim (he ⟨m,hm⟩)
      · rfl

lemma measurable_minScale {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Measurable (fun ω => minScale ω x y) := by
  apply measurable_to_countable'
  intro m
  change MeasurableSet {ω | minScale ω x y = m}
  have he : {ω : GridSample | minScale ω x y = m} =
      ({ω | shareAt m ω x y} ∩ {ω | ∀ k < m, ¬shareAt k ω x y}) ∪
      ({ω | m = 0} ∩ {ω | ¬∃ k, shareAt k ω x y}) := by
    ext ω
    exact minScale_eq_iff hxy m
  rw [he]
  apply MeasurableSet.union
  · apply (measurableSet_shareAt m x y).inter
    have he : {ω : GridSample | ∀ k < m, ¬shareAt k ω x y} =
        ⋂ k : ℤ, ⋂ (_ : k < m), {ω : GridSample | shareAt k ω x y}ᶜ := by
      ext ω
      simp
    rw [he]
    exact MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun (_ : k < m) => (measurableSet_shareAt k x y).compl
  · apply (MeasurableSet.const (m = 0)).inter
    have he : {ω : GridSample | ¬∃ k, shareAt k ω x y} =
        (⋃ k : ℤ, {ω : GridSample | shareAt k ω x y})ᶜ := by
      ext ω
      simp
    rw [he]
    exact (MeasurableSet.iUnion fun k => measurableSet_shareAt k x y).compl

lemma measurable_gridDepth {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Measurable (fun ω => gridDepth ω x y) := by
  exact (((measurable_of_countable (fun n : ℤ => (n:ℝ))).comp (measurable_minScale hxy)).neg).mul_const _

lemma gridDepth_ultra_ae {x y z : ℝ × ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∀ᵐ ω ∂squareLaw, min (gridDepth ω x y) (gridDepth ω y z) ≤ gridDepth ω x z := by
  have hn : ∀ᵐ ω ∂squareLaw, ∀ m : ℤ,
      (shareAt m ω x y → shareAt (m+1) ω x y) ∧
      (shareAt m ω y z → shareAt (m+1) ω y z) := by
    rw [ae_all_iff]
    intro m
    filter_upwards [shareAt_nested_ae m x y, shareAt_nested_ae m y z] with ω h₁ h₂ using ⟨h₁,h₂⟩
  filter_upwards [share_eventually_exists x y, share_eventually_exists y z, hn] with ω h₁ h₂ hn
  have e₁ : ∃ m : ℤ, shareAt m ω x y := by obtain ⟨n,hn⟩ := h₁; exact ⟨n,hn⟩
  have e₂ : ∃ m : ℤ, shareAt m ω y z := by obtain ⟨n,hn⟩ := h₂; exact ⟨n,hn⟩
  have hm : minScale ω x z ≤ max (minScale ω x y) (minScale ω y z) := by
    apply minScale_le hxz
    apply shareAt_trans _ ω x y z
    · exact (shareAt_iff_minScale_le hxy e₁ (fun m => (hn m).1) _).mpr (le_max_left _ _)
    · exact (shareAt_iff_minScale_le hyz e₂ (fun m => (hn m).2) _).mpr (le_max_right _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold gridDepth
  have hm' : (minScale ω x z : ℝ) ≤ max (minScale ω x y : ℝ) (minScale ω y z : ℝ) := by exact_mod_cast hm
  by_cases hl : (minScale ω x y : ℝ) ≤ minScale ω y z
  · rw [max_eq_right hl] at hm'
    apply (min_le_right _ _).trans
    nlinarith
  · rw [max_eq_left (le_of_not_ge hl)] at hm'
    apply (min_le_left _ _).trans
    nlinarith

/-- Euclidean norm can subsequently be used for `R`: only its elementary
    comparison with the two coordinate gaps is needed for the tail bound. -/
lemma error_upper_ae {x y : ℝ × ℝ} (hxy : x ≠ y) {R : ℝ} (hR : 0 < R)
    (hgap : R ≤ |x.1-y.1|+|x.2-y.2|) :
    ∀ᵐ ω ∂squareLaw, gridDepth ω x y + Real.log R ≤ Real.log 2 := by
  filter_upwards [share_eventually_exists x y] with ω he
  obtain ⟨n,hn⟩ := he
  have hs := minScale_mem hxy ⟨n,hn⟩
  have h₁ := shares_gap (by positivity : 0 < (2:ℝ)^(minScale ω x y)) hs.1
  have h₂ := shares_gap (by positivity : 0 < (2:ℝ)^(minScale ω x y)) hs.2
  have hr : R ≤ 2*(2:ℝ)^(minScale ω x y) := by linarith
  have hh := Real.log_le_log hR hr
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity), Real.log_zpow] at hh
  unfold gridDepth
  linarith

lemma error_lower_tail {x y : ℝ × ℝ} (hxy : x ≠ y) {R : ℝ} (hR : 0 < R)
    (hgap : |x.1-y.1|+|x.2-y.2| ≤ 2*R) (u : ℝ) :
    squareLaw.real {ω | gridDepth ω x y + Real.log R < -u} ≤ 4*Real.exp (-u) := by
  obtain ⟨m,hm⟩ := exists_mem_Ico_zpow (mul_pos hR (Real.exp_pos u))
    (by norm_num : (1:ℝ)<2)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm₁ : (m:ℝ)*Real.log 2 ≤ Real.log R + u := by
    have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^m) hm.1
    rw [Real.log_zpow, Real.log_mul hR.ne' (Real.exp_ne_zero _), Real.log_exp] at hh
    exact hh
  have hsub : {ω | gridDepth ω x y + Real.log R < -u} ⊆
      {ω | ¬shareAt m ω x y} := by
    intro ω hω hs
    have hk : (minScale ω x y : ℝ) ≤ (m:ℝ) := by exact_mod_cast minScale_le hxy hs
    have := mul_le_mul_of_nonneg_right hk hl.le
    change gridDepth ω x y + Real.log R < -u at hω
    unfold gridDepth at hω
    linarith
  refine (measureReal_mono hsub).trans ((separation_probability_le m x y).trans ?_)
  have hpow : 0 < (2:ℝ)^m := by positivity
  have hm₂ : R*Real.exp u < 2*(2:ℝ)^m := by
    simpa only [zpow_add₀ (by norm_num : (2:ℝ)≠0), zpow_one, mul_comm] using hm.2
  apply (div_le_iff₀ hpow).mpr
  have hex : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hh := mul_le_mul_of_nonneg_right hm₂.le (Real.exp_nonneg (-u))
  nlinarith

lemma error_abs_tail {x y : ℝ × ℝ} (hxy : x ≠ y) {R : ℝ} (hR : 0 < R)
    (hgap₁ : R ≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂ : |x.1-y.1|+|x.2-y.2| ≤ 2*R) {u : ℝ} (_hu : 0 ≤ u) :
    squareLaw.real {ω | u < |gridDepth ω x y + Real.log R|} ≤ 4*Real.exp (-u) := by
  by_cases hsmall : u ≤ Real.log 2
  · have hp : squareLaw.real {ω | u < |gridDepth ω x y + Real.log R|} ≤ 1 :=
      measureReal_le_one
    have hex : (1:ℝ)/2 ≤ Real.exp (-u) := by
      have := Real.exp_le_exp.mpr (neg_le_neg hsmall)
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)] at this
      simpa only [one_div] using this
    linarith
  · have hle : squareLaw.real {ω | u < |gridDepth ω x y + Real.log R|} ≤
        squareLaw.real {ω | gridDepth ω x y + Real.log R < -u} := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [error_upper_ae hxy hR hgap₁] with ω hω
      intro hh
      rcases lt_abs.mp hh with hh | hh
      · exact False.elim (hsmall (hh.le.trans hω))
      · change gridDepth ω x y + Real.log R < -u
        linarith
    exact hle.trans (error_lower_tail hxy hR hgap₂ u)

lemma error_abs_lintegral_le {x y : ℝ × ℝ} (hxy : x ≠ y) {R : ℝ} (hR : 0 < R)
    (hgap₁ : R ≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂ : |x.1-y.1|+|x.2-y.2| ≤ 2*R) :
    (∫⁻ ω, ENNReal.ofReal |gridDepth ω x y + Real.log R| ∂squareLaw) ≤ ENNReal.ofReal 4 := by
  rw [lintegral_eq_lintegral_meas_lt squareLaw
    (by filter_upwards with ω; exact abs_nonneg _)
    (((measurable_gridDepth hxy).add_const _).abs.aemeasurable)]
  have he : IntegrableOn (fun u : ℝ => 4 * Real.exp (-u)) (Set.Ioi 0) volume := by
    change Integrable (fun u : ℝ => 4 * Real.exp (-u)) (volume.restrict (Set.Ioi 0))
    simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).const_mul 4
  calc
    _ ≤ ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (4*Real.exp (-u)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [← ENNReal.ofReal_toReal (measure_ne_top squareLaw _)]
      exact ENNReal.ofReal_le_ofReal (error_abs_tail hxy hR hgap₁ hgap₂ hu.le)
    _ = ENNReal.ofReal 4 := by
      rw [← ofReal_integral_eq_lintegral_ofReal he (by filter_upwards with u; positivity)]
      congr 1
      rw [integral_const_mul]
      have hi := integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) (0:ℝ)
      simp only [neg_one_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, div_one] at hi
      rw [hi]
      norm_num

lemma error_integrable {x y : ℝ × ℝ} (hxy : x ≠ y) {R : ℝ} (hR : 0 < R)
    (hgap₁ : R ≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂ : |x.1-y.1|+|x.2-y.2| ≤ 2*R) :
    Integrable (fun ω => gridDepth ω x y + Real.log R) squareLaw := by
  have hm : AEStronglyMeasurable (fun ω => gridDepth ω x y + Real.log R) squareLaw :=
    ((measurable_gridDepth hxy).add_const (Real.log R)).aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  refine ⟨hm.norm, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (by filter_upwards with ω; exact norm_nonneg _)).mpr
  simpa only [Real.norm_eq_abs] using
    (error_abs_lintegral_le hxy hR hgap₁ hgap₂).trans_lt ENNReal.ofReal_lt_top

lemma mean_abs_error_le {x y : ℝ × ℝ} (hxy : x ≠ y) {R : ℝ} (hR : 0 < R)
    (hgap₁ : R ≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂ : |x.1-y.1|+|x.2-y.2| ≤ 2*R) :
    (∫ ω, |gridDepth ω x y + Real.log R| ∂squareLaw) ≤ 4 := by
  have hi := (error_integrable hxy hR hgap₁ hgap₂).abs
  have hh := error_abs_lintegral_le hxy hR hgap₁ hgap₂
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards with ω; exact abs_nonneg _)] at hh
  have hh' := ENNReal.toReal_mono (by simp : ENNReal.ofReal (4:ℝ) ≠ ⊤) hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun ω => abs_nonneg _),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤4)] using hh'

lemma minScale_cdf {x y : ℝ × ℝ} (hxy : x ≠ y) (m : ℤ) :
    squareLaw.real {ω | minScale ω x y ≤ m} =
      max 0 (1-|x.1-y.1|/((2:ℝ)^m)) * max 0 (1-|x.2-y.2|/((2:ℝ)^m)) := by
  have hn : ∀ᵐ ω ∂squareLaw, ∀ k : ℤ, shareAt k ω x y → shareAt (k+1) ω x y := by
    rw [ae_all_iff]
    exact fun k => shareAt_nested_ae k x y
  have he : {ω | minScale ω x y ≤ m} =ᵐ[squareLaw] {ω | shareAt m ω x y} := by
    filter_upwards [share_eventually_exists x y, hn] with ω he hn
    apply propext
    obtain ⟨n,hn'⟩ := he
    exact (shareAt_iff_minScale_le hxy ⟨n,hn'⟩ hn m).symm
  rw [measureReal_def, measure_congr he]
  exact sharing_probability m x y

lemma minScale_law_same_gaps {x y x' y' : ℝ × ℝ} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h₁ : |x.1-y.1| = |x'.1-y'.1|) (h₂ : |x.2-y.2| = |x'.2-y'.2|) :
    Measure.map (fun ω => minScale ω x y) squareLaw =
      Measure.map (fun ω => minScale ω x' y') squareLaw := by
  apply Measure.ext_of_Iic
  intro m
  rw [Measure.map_apply (measurable_minScale hxy) measurableSet_Iic,
    Measure.map_apply (measurable_minScale hxy') measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change squareLaw.real {ω | minScale ω x y ≤ m} = squareLaw.real {ω | minScale ω x' y' ≤ m}
  rw [minScale_cdf hxy, minScale_cdf hxy', h₁, h₂]

lemma mean_depth_same_gaps {x y x' y' : ℝ × ℝ} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h₁ : |x.1-y.1| = |x'.1-y'.1|) (h₂ : |x.2-y.2| = |x'.2-y'.2|) :
    (∫ ω, gridDepth ω x y ∂squareLaw) = ∫ ω, gridDepth ω x' y' ∂squareLaw := by
  have hf : Measurable (fun n : ℤ => -(n:ℝ)*Real.log 2) := measurable_of_countable _
  unfold gridDepth
  rw [← integral_map (measurable_minScale hxy).aemeasurable hf.aestronglyMeasurable,
      ← integral_map (measurable_minScale hxy').aemeasurable hf.aestronglyMeasurable,
      minScale_law_same_gaps hxy hxy' h₁ h₂]

lemma minScale_law_double {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Measure.map (fun ω => minScale ω (2*x.1,2*x.2) (2*y.1,2*y.2)) squareLaw =
      Measure.map (fun ω => minScale ω x y + 1) squareLaw := by
  have hd : (2*x.1,2*x.2) ≠ (2*y.1,2*y.2) := by
    intro h
    apply hxy
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at h₁ h₂ ⊢ <;> linarith
  apply Measure.ext_of_Iic
  intro m
  rw [Measure.map_apply (measurable_minScale hd) measurableSet_Iic,
    Measure.map_apply ((measurable_minScale hxy).add_const 1) measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change squareLaw.real {ω | minScale ω (2*x.1,2*x.2) (2*y.1,2*y.2) ≤ m} =
    squareLaw.real {ω | minScale ω x y + 1 ≤ m}
  rw [show {ω | minScale ω x y + 1 ≤ m} = {ω | minScale ω x y ≤ m-1} by ext ω; simp only [Set.mem_ofPred_eq]; omega,
    minScale_cdf hd, minScale_cdf hxy]
  have hpow : (2:ℝ)^(m-1) = (2:ℝ)^m / 2 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  have hq (a b : ℝ) : |2*a-2*b| / (2:ℝ)^m = |a-b| / ((2:ℝ)^m/2) := by
    rw [← mul_sub, abs_mul]
    norm_num
    ring
  rw [hpow, hq x.1 y.1, hq x.2 y.2]

lemma gridDepth_integrable {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Integrable (fun ω => gridDepth ω x y) squareLaw := by
  let R := |x.1-y.1|+|x.2-y.2|
  have hR : 0 < R := by
    by_cases h₁ : x.1 = y.1
    · have h₂ : x.2 ≠ y.2 := fun h₂ => hxy (Prod.ext h₁ h₂)
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr h₂))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h₁)) (abs_nonneg _)
  have hi := error_integrable hxy hR (le_refl R) (by linarith : R ≤ 2*R)
  have hh := hi.sub (integrable_const (Real.log R))
  change Integrable (fun ω => (gridDepth ω x y + Real.log R) - Real.log R) squareLaw at hh
  simpa only [add_sub_cancel_right] using hh

lemma mean_depth_double {x y : ℝ × ℝ} (hxy : x ≠ y) :
    (∫ ω, gridDepth ω (2*x.1,2*x.2) (2*y.1,2*y.2) ∂squareLaw) =
      (∫ ω, gridDepth ω x y ∂squareLaw) - Real.log 2 := by
  have hd : (2*x.1,2*x.2) ≠ (2*y.1,2*y.2) := by
    intro h
    apply hxy
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at h₁ h₂ ⊢ <;> linarith
  have hid : ProbabilityTheory.IdentDistrib
      (fun ω => minScale ω (2*x.1,2*x.2) (2*y.1,2*y.2))
      (fun ω => minScale ω x y + 1) squareLaw squareLaw :=
    ⟨(measurable_minScale hd).aemeasurable,
      ((measurable_minScale hxy).add_const 1).aemeasurable, minScale_law_double hxy⟩
  have hh := (hid.comp (measurable_of_countable (fun n : ℤ => -(n:ℝ)*Real.log 2))).integral_eq
  change (∫ ω, gridDepth ω (2*x.1,2*x.2) (2*y.1,2*y.2) ∂squareLaw) = _ at hh
  rw [hh]
  calc
    _ = ∫ ω, gridDepth ω x y - Real.log 2 ∂squareLaw := by
      apply integral_congr_ae
      filter_upwards with ω
      simp [gridDepth]
      ring
    _ = _ := by rw [integral_sub (gridDepth_integrable hxy) (integrable_const _)]; simp

/-- Parameter measurability, needed before integrating orientation and phase. -/
lemma measurableSet_shareAt_param {T : Type u1} [MeasurableSpace T]
    {W : T → GridSample} {X Y : T → ℝ × ℝ}
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y) (m : ℤ) :
    MeasurableSet {t | shareAt m (W t) (X t) (Y t)} := by
  unfold shareAt bin shiftZ
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun
      ((hX.fst.sub ((measurable_shift _).comp hW.fst)).div_const _).floor
      ((hY.fst.sub ((measurable_shift _).comp hW.fst)).div_const _).floor
  · exact measurableSet_eq_fun
      ((hX.snd.sub ((measurable_shift _).comp hW.snd)).div_const _).floor
      ((hY.snd.sub ((measurable_shift _).comp hW.snd)).div_const _).floor

lemma measurable_minScale_param {T : Type u2} [MeasurableSpace T]
    {W : T → GridSample} {X Y : T → ℝ × ℝ}
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y) (hne : ∀ t, X t ≠ Y t) :
    Measurable (fun t => minScale (W t) (X t) (Y t)) := by
  apply measurable_to_countable'
  intro m
  change MeasurableSet {t | minScale (W t) (X t) (Y t) = m}
  have he : {t | minScale (W t) (X t) (Y t) = m} =
      ({t | shareAt m (W t) (X t) (Y t)} ∩
        ⋂ k : ℤ, ⋂ (_ : k < m), {t | shareAt k (W t) (X t) (Y t)}ᶜ) ∪
      ({t | m = 0} ∩ (⋃ k : ℤ, {t | shareAt k (W t) (X t) (Y t)})ᶜ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_iUnion]
    exact minScale_eq_iff (hne t) m
  rw [he]
  exact ((measurableSet_shareAt_param hW hX hY m).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun (_ : k < m) =>
      (measurableSet_shareAt_param hW hX hY k).compl)).union
    ((MeasurableSet.const (m = 0)).inter (MeasurableSet.iUnion fun k =>
      measurableSet_shareAt_param hW hX hY k).compl)

lemma measurable_gridDepth_param {T : Type u3} [MeasurableSpace T]
    {W : T → GridSample} {X Y : T → ℝ × ℝ}
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y) (hne : ∀ t, X t ≠ Y t) :
    Measurable (fun t => gridDepth (W t) (X t) (Y t)) := by
  exact (((measurable_of_countable (fun n : ℤ => (n:ℝ))).comp
    (measurable_minScale_param hW hX hY hne)).neg).mul_const _

def polarPair (t θ : ℝ) : ℝ × ℝ := (Real.exp t * Real.cos θ, Real.exp t * Real.sin θ)

def polarMean (t θ : ℝ) : ℝ :=
  (∫ ω, gridDepth ω (0,0) (polarPair t θ) ∂squareLaw) + t

lemma zero_ne_polarPair (t θ : ℝ) : (0,0) ≠ polarPair t θ := by
  intro h
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have h₁ : Real.cos θ = 0 := (mul_eq_zero.mp (congrArg Prod.fst h).symm).resolve_left he
  have h₂ : Real.sin θ = 0 := (mul_eq_zero.mp (congrArg Prod.snd h).symm).resolve_left he
  have hh := Real.sin_sq_add_cos_sq θ
  rw [h₁,h₂] at hh
  norm_num at hh

lemma polarPair_gaps (t θ : ℝ) :
    Real.exp t ≤ |(polarPair t θ).1|+|(polarPair t θ).2| ∧
    |(polarPair t θ).1|+|(polarPair t θ).2| ≤ 2*Real.exp t := by
  have hsum : 1 ≤ |Real.cos θ|+|Real.sin θ| := by
    have hsq := Real.sin_sq_add_cos_sq θ
    have hpos := mul_nonneg (abs_nonneg (Real.cos θ)) (abs_nonneg (Real.sin θ))
    have hc := abs_nonneg (Real.cos θ)
    have hs := abs_nonneg (Real.sin θ)
    nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ)]
  have hsum' : |Real.cos θ|+|Real.sin θ| ≤ 2 := by
    linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
  simp only [polarPair, abs_mul, abs_of_pos (Real.exp_pos t)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg t)]
  · nlinarith [mul_le_mul_of_nonneg_left hsum' (Real.exp_nonneg t)]

lemma polarMean_integral (t θ : ℝ) :
    polarMean t θ = ∫ ω, gridDepth ω (0,0) (polarPair t θ) + t ∂squareLaw := by
  rw [integral_add (gridDepth_integrable (zero_ne_polarPair t θ)) (integrable_const _)]
  simp [polarMean]

lemma polarMean_bound (t θ : ℝ) : |polarMean t θ| ≤ 4 := by
  rw [polarMean_integral]
  have hg := polarPair_gaps t θ
  have hh := mean_abs_error_le (zero_ne_polarPair t θ) (Real.exp_pos t)
    (by simpa only [zero_sub, abs_neg] using hg.1)
    (by simpa only [zero_sub, abs_neg] using hg.2)
  rw [Real.log_exp] at hh
  have hb : |∫ ω, gridDepth ω (0,0) (polarPair t θ) + t ∂squareLaw| ≤
      ∫ ω, |gridDepth ω (0,0) (polarPair t θ) + t| ∂squareLaw := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
      (f := fun ω => gridDepth ω (0,0) (polarPair t θ) + t) (μ := squareLaw))
  exact hb.trans hh

lemma measurable_polarPair : Measurable (fun p : ℝ × ℝ => polarPair p.1 p.2) := by
  exact (measurable_fst.exp.mul measurable_snd.cos).prodMk
    (measurable_fst.exp.mul measurable_snd.sin)

lemma measurable_polarMean : Measurable (fun p : ℝ × ℝ => polarMean p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × GridSample =>
      gridDepth p.2 (0,0) (polarPair p.1.1 p.1.2)) :=
    measurable_gridDepth_param measurable_snd measurable_const
      (measurable_polarPair.comp measurable_fst) (fun p => zero_ne_polarPair _ _)
  have hi : StronglyMeasurable (fun p : ℝ × ℝ => ∫ ω,
      gridDepth ω (0,0) (polarPair p.1 p.2) ∂squareLaw) :=
    hm.stronglyMeasurable.integral_prod_right
  exact hi.measurable.add measurable_fst

lemma polarPair_double (t θ : ℝ) : polarPair (t+Real.log 2) θ =
    (2*(polarPair t θ).1,2*(polarPair t θ).2) := by
  simp only [polarPair,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
  congr 1 <;> ring

lemma polarMean_period_phase (θ : ℝ) : Function.Periodic (fun t => polarMean t θ) (Real.log 2) := by
  intro t
  have hm := mean_depth_double (zero_ne_polarPair t θ)
  simp only [mul_zero] at hm
  simp only [polarMean,polarPair_double,hm]
  ring

lemma polarMean_period_angle (t : ℝ) : Function.Periodic (polarMean t) (2*Real.pi) := by
  intro θ
  simp only [polarMean,polarPair,Real.cos_periodic θ,Real.sin_periodic θ]

lemma uniformInterval_integral {l : ℝ} (hl : 0 < l) (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformInterval l) = l⁻¹ * ∫ x in (0:ℝ)..l, f x := by
  rw [uniformInterval, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hl.le, smul_eq_mul, intervalIntegral.integral_of_le hl.le]

lemma uniformInterval_period_shift {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (a : ℝ) :
    (∫ x, f (x+a) ∂uniformInterval l) = ∫ x, f x ∂uniformInterval l := by
  rw [uniformInterval_integral hl, uniformInterval_integral hl,
    intervalIntegral.integral_comp_add_right]
  congr 1
  simpa only [zero_add, add_comm l a] using hf.intervalIntegral_add_eq a 0

lemma uniformInterval_period_sub {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (a : ℝ) :
    (∫ x, f (a-x) ∂uniformInterval l) = ∫ x, f (-x) ∂uniformInterval l := by
  have hp : Function.Periodic (fun x => f (-x)) l := by
    intro x
    simpa only [neg_add, sub_eq_add_neg] using hf.sub_eq (-x)
  have hh := uniformInterval_period_shift hl hp (-a)
  simpa only [neg_add, neg_neg, sub_eq_add_neg, add_comm] using hh

/-- The universal archimedean error mean, before any configuration is chosen. -/
def kappa : ℝ := ∫ ξ, ∫ θ, polarMean (-ξ) θ
  ∂uniformInterval (2*Real.pi) ∂uniformInterval (Real.log 2)

lemma polar_average_constant (t φ : ℝ) :
    (∫ ξ, ∫ θ, polarMean (t-ξ) (θ+φ)
      ∂uniformInterval (2*Real.pi) ∂uniformInterval (Real.log 2)) = kappa := by
  simp_rw [uniformInterval_period_shift (by positivity : 0 < 2*Real.pi)
    (polarMean_period_angle _) φ]
  have hp : Function.Periodic
      (fun t => ∫ θ, polarMean t θ ∂uniformInterval (2*Real.pi)) (Real.log 2) := by
    intro x
    apply integral_congr_ae
    filter_upwards with θ
    exact polarMean_period_phase θ x
  exact uniformInterval_period_sub (Real.log_pos (by norm_num)) hp t

def rotateC (ξ θ : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-ξ) : ℂ) * Complex.exp ((θ : ℂ)*Complex.I) * z

def rotatePair (ξ θ : ℝ) (z : ℂ) : ℝ × ℝ :=
  ((rotateC ξ θ z).re, (rotateC ξ θ z).im)

lemma rotateC_sub (ξ θ : ℝ) (z w : ℂ) :
    rotateC ξ θ (z-w) = rotateC ξ θ z - rotateC ξ θ w := by
  exact mul_sub _ _ _

lemma norm_rotateC (ξ θ : ℝ) (z : ℂ) :
    ‖rotateC ξ θ z‖ = Real.exp (-ξ) * ‖z‖ := by
  simp only [rotateC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]

lemma rotatePair_ne (ξ θ : ℝ) {z w : ℂ} (hne : z ≠ w) :
    rotatePair ξ θ z ≠ rotatePair ξ θ w := by
  intro he
  have h : rotateC ξ θ z = rotateC ξ θ w := Complex.ext
    (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hn := norm_rotateC ξ θ (z-w)
  rw [rotateC_sub, h, sub_self, norm_zero] at hn
  have hz : ‖z-w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  exact (mul_ne_zero (Real.exp_ne_zero _) hz) hn.symm

lemma rotatePair_gaps (ξ θ : ℝ) (z w : ℂ) :
    Real.exp (-ξ)*‖z-w‖ ≤
      |(rotatePair ξ θ z).1-(rotatePair ξ θ w).1| +
      |(rotatePair ξ θ z).2-(rotatePair ξ θ w).2| ∧
    |(rotatePair ξ θ z).1-(rotatePair ξ θ w).1| +
      |(rotatePair ξ θ z).2-(rotatePair ξ θ w).2| ≤ 2*(Real.exp (-ξ)*‖z-w‖) := by
  have hh := Complex.norm_le_abs_re_add_abs_im (rotateC ξ θ (z-w))
  have hr := Complex.abs_re_le_norm (rotateC ξ θ (z-w))
  have hi := Complex.abs_im_le_norm (rotateC ξ θ (z-w))
  rw [norm_rotateC, rotateC_sub] at hh hr hi
  simp only [Complex.sub_re, Complex.sub_im] at hh hr hi
  exact ⟨hh, by dsimp only [rotatePair]; linarith⟩

lemma rotateC_polar (ξ θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    rotateC ξ θ z = (Real.exp (Real.log ‖z‖-ξ) : ℂ) *
      Complex.exp (((θ+z.arg : ℝ) : ℂ)*Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add,
    Real.exp_sub, Real.exp_log (norm_pos_iff.mpr hz),
    div_eq_mul_inv, ← Real.exp_neg, Complex.ofReal_mul]
  calc
    _ = (Real.exp (-ξ) : ℂ) * Complex.exp ((θ:ℂ)*Complex.I) *
        ((‖z‖:ℂ) * Complex.exp ((z.arg:ℂ)*Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
      rfl
    _ = _ := by ring

lemma exp_polarPair (t θ : ℝ) :
    ((Real.exp t : ℂ) * Complex.exp ((θ:ℂ)*Complex.I)).re = (polarPair t θ).1 ∧
    ((Real.exp t : ℂ) * Complex.exp ((θ:ℂ)*Complex.I)).im = (polarPair t θ).2 := by
  simp [polarPair, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]

lemma rotated_mean (ξ θ : ℝ) {z w : ℂ} (hne : z ≠ w) :
    (∫ ω, gridDepth ω (rotatePair ξ θ z) (rotatePair ξ θ w) ∂squareLaw)
      - ξ + Real.log ‖z-w‖ = polarMean (Real.log ‖z-w‖-ξ) (θ+(z-w).arg) := by
  have hp := exp_polarPair (Real.log ‖z-w‖-ξ) (θ+(z-w).arg)
  rw [← rotateC_polar ξ θ (sub_ne_zero.mpr hne), rotateC_sub] at hp
  have hm := mean_depth_same_gaps (rotatePair_ne ξ θ hne)
    (zero_ne_polarPair (Real.log ‖z-w‖-ξ) (θ+(z-w).arg))
    (by dsimp only [rotatePair]; simp only [zero_sub, abs_neg, ← hp.1]; rfl)
    (by dsimp only [rotatePair]; simp only [zero_sub, abs_neg, ← hp.2]; rfl)
  rw [hm, polarMean]
  ring

abbrev FullSample := (ℝ × ℝ) × GridSample

def phaseLaw : Measure (ℝ × ℝ) :=
  (uniformInterval (Real.log 2)).prod (uniformInterval (2*Real.pi))

def fullLaw : Measure FullSample := phaseLaw.prod squareLaw

instance phaseLaw_probability : IsProbabilityMeasure phaseLaw := by
  let := uniformInterval_probability (Real.log_pos (by norm_num : (1:ℝ) < 2))
  let := uniformInterval_probability (by positivity : 0 < 2*Real.pi)
  exact Measure.prod.instIsProbabilityMeasure _ _

instance fullLaw_probability : IsProbabilityMeasure fullLaw := by
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Actual jointly defined hierarchy depth in the original complex plane. -/
def depth (ω : FullSample) (z w : ℂ) : ℝ :=
  gridDepth ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w) - ω.1.1

def error (ω : FullSample) (z w : ℂ) : ℝ := depth ω z w + Real.log ‖z-w‖

lemma measurable_rotatePair (z : ℂ) : Measurable (fun p : ℝ × ℝ => rotatePair p.1 p.2 z) := by
  unfold rotatePair rotateC
  fun_prop

lemma measurable_depth {z w : ℂ} (hne : z ≠ w) : Measurable (fun ω => depth ω z w) := by
  unfold depth
  exact (measurable_gridDepth_param measurable_snd
    ((measurable_rotatePair z).comp measurable_fst)
    ((measurable_rotatePair w).comp measurable_fst)
    (fun p => rotatePair_ne _ _ hne)).sub measurable_fst.fst

lemma measurable_error {z w : ℂ} (hne : z ≠ w) : Measurable (fun ω => error ω z w) :=
  (measurable_depth hne).add_const _

lemma error_fixed_phase {z w : ℂ} (hne : z ≠ w) (p : ℝ × ℝ) (ω : GridSample) :
    error (p,ω) z w = gridDepth ω (rotatePair p.1 p.2 z) (rotatePair p.1 p.2 w) +
      Real.log (Real.exp (-p.1)*‖z-w‖) := by
  rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)), Real.log_exp]
  simp only [error, depth]
  ring

lemma error_integrable_fixed {z w : ℂ} (hne : z ≠ w) (p : ℝ × ℝ) :
    Integrable (fun ω => error (p,ω) z w) squareLaw := by
  simp_rw [error_fixed_phase hne p]
  exact error_integrable (rotatePair_ne _ _ hne)
    (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (rotatePair_gaps _ _ _ _).1 (rotatePair_gaps _ _ _ _).2

lemma mean_abs_error_fixed {z w : ℂ} (hne : z ≠ w) (p : ℝ × ℝ) :
    (∫ ω, |error (p,ω) z w| ∂squareLaw) ≤ 4 := by
  simp_rw [error_fixed_phase hne p]
  exact mean_abs_error_le (rotatePair_ne _ _ hne)
    (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (rotatePair_gaps _ _ _ _).1 (rotatePair_gaps _ _ _ _).2

lemma error_integrable_full {z w : ℂ} (hne : z ≠ w) :
    Integrable (fun ω => error ω z w) fullLaw := by
  apply (integrable_prod_iff (measurable_error hne).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (error_integrable_fixed hne)
  · apply Integrable.of_bound ((measurable_error hne).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable) 4
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simpa only [Real.norm_eq_abs] using mean_abs_error_fixed hne p

lemma mean_error_fixed {z w : ℂ} (hne : z ≠ w) (p : ℝ × ℝ) :
    (∫ ω, error (p,ω) z w ∂squareLaw) =
      polarMean (Real.log ‖z-w‖-p.1) (p.2+(z-w).arg) := by
  have hi : Integrable (fun ω => gridDepth ω (rotatePair p.1 p.2 z) (rotatePair p.1 p.2 w)) squareLaw :=
    gridDepth_integrable (rotatePair_ne _ _ hne)
  have his : Integrable (fun ω => gridDepth ω (rotatePair p.1 p.2 z) (rotatePair p.1 p.2 w) - p.1) squareLaw :=
    hi.sub (integrable_const p.1)
  simp only [error, depth]
  rw [integral_add his (integrable_const (Real.log ‖z-w‖)), integral_sub hi (integrable_const p.1)]
  simp only [integral_const, probReal_univ, one_smul]
  exact rotated_mean _ _ hne

lemma measurable_shifted_polarMean (t φ : ℝ) :
    Measurable (fun p : ℝ × ℝ => polarMean (t-p.1) (p.2+φ)) := by
  have h₁ : Measurable (fun p : ℝ × ℝ => t-p.1) := measurable_const.sub measurable_fst
  have h₂ : Measurable (fun p : ℝ × ℝ => p.2+φ) := measurable_snd.add_const φ
  change Measurable ((fun p : ℝ × ℝ => polarMean p.1 p.2) ∘
    (fun p : ℝ × ℝ => (t-p.1,p.2+φ)))
  apply Measurable.comp measurable_polarMean
  exact h₁.prodMk h₂

lemma mean_error_full {z w : ℂ} (hne : z ≠ w) :
    (∫ ω, error ω z w ∂fullLaw) = kappa := by
  rw [fullLaw, integral_prod _ (error_integrable_full hne)]
  simp_rw [mean_error_fixed hne]
  have hm := measurable_shifted_polarMean (Real.log ‖z-w‖) (z-w).arg
  have hi := Integrable.of_bound (μ := phaseLaw) hm.aestronglyMeasurable 4
    (Filter.Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using polarMean_bound _ _))
  rw [phaseLaw, integral_prod _ hi]
  exact polar_average_constant _ _

lemma abs_error_tail_full {z w : ℂ} (hne : z ≠ w) {u : ℝ} (hu : 0 ≤ u) :
    fullLaw.real {ω | u < |error ω z w|} ≤ 4*Real.exp (-u) := by
  have hs : MeasurableSet {ω : FullSample | u < |error ω z w|} :=
    measurableSet_lt measurable_const (measurable_error hne).abs
  have hb : fullLaw {ω | u < |error ω z w|} ≤ ENNReal.ofReal (4*Real.exp (-u)) := by
    rw [fullLaw, Measure.prod_apply hs]
    calc
      _ ≤ ∫⁻ _p, ENNReal.ofReal (4*Real.exp (-u)) ∂phaseLaw := by
        apply lintegral_mono
        intro p
        have he : squareLaw.real {ω | u < |error (p,ω) z w|} ≤ 4*Real.exp (-u) := by
          simp_rw [error_fixed_phase hne p]
          exact error_abs_tail (rotatePair_ne _ _ hne)
            (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
            (rotatePair_gaps _ _ _ _).1 (rotatePair_gaps _ _ _ _).2 hu
        have hh := ENNReal.ofReal_le_ofReal he
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
        exact hh
      _ = _ := by simp
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.exp (-u))] using hh

lemma mean_abs_error_full {z w : ℂ} (hne : z ≠ w) :
    (∫ ω, |error ω z w| ∂fullLaw) ≤ 4 := by
  rw [fullLaw, integral_prod _ (error_integrable_full hne).abs]
  calc
    _ ≤ ∫ _p, (4:ℝ) ∂phaseLaw := integral_mono
      (error_integrable_full hne).abs.integral_prod_left (integrable_const _)
      (mean_abs_error_fixed hne)
    _ = _ := by simp

lemma depth_symm (ω : FullSample) (z w : ℂ) : depth ω z w = depth ω w z := by
  simp only [depth,gridDepth,minScale_symm ω.2 (rotatePair ω.1.1 ω.1.2 z)
    (rotatePair ω.1.1 ω.1.2 w)]

lemma depth_ultra_ae {x y z : ℂ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∀ᵐ ω ∂fullLaw, min (depth ω x y) (depth ω y z) ≤ depth ω x z := by
  have hs : MeasurableSet {ω : FullSample | min (depth ω x y) (depth ω y z) ≤ depth ω x z} :=
    measurableSet_le ((measurable_depth hxy).min (measurable_depth hyz)) (measurable_depth hxz)
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  filter_upwards with p
  filter_upwards [gridDepth_ultra_ae (rotatePair_ne p.1 p.2 hxy)
    (rotatePair_ne p.1 p.2 hyz) (rotatePair_ne p.1 p.2 hxz)] with ω hh
  simpa only [depth,min_sub_sub_right,sub_le_sub_iff_right] using hh

end WeakPinned.Grid

end
end
end
end

end OAI

end

-- Adapted from Erdos1087/ArithmeticHierarchy.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ArithmeticHierarchy.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: direct import of the previous local module for the isolated arithmetic argument.
-/

namespace OAI

universe u1 u2 u3 u4

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal

noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
namespace WeakPinned.Global
open Hierarchy
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable {K : Type u2} [Field K] [NumberField K]
variable (Z : P → K) (hZ : Function.Injective Z)
include hZ

def good (v : InfinitePlace K) (ω : Grid.FullSample) : Prop :=
  ∀ x y z : P, x ≠ y → y ≠ z → x ≠ z →
    min (Grid.depth ω (v.embedding (Z x)) (v.embedding (Z y)))
      (Grid.depth ω (v.embedding (Z y)) (v.embedding (Z z))) ≤
        Grid.depth ω (v.embedding (Z x)) (v.embedding (Z z))

omit [Fintype P] [DecidableEq P] [NumberField K] in
lemma embedding_ne (v : InfinitePlace K) {x y : P} (hne : x ≠ y) :
    v.embedding (Z x) ≠ v.embedding (Z y) :=
  fun hh => hne (hZ (v.embedding.injective hh))

omit [DecidableEq P] [NumberField K] in
lemma measurableSet_good (v : InfinitePlace K) : MeasurableSet {ω | good Z v ω} := by
  simp only [good, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro x
  apply MeasurableSet.iInter
  intro y
  apply MeasurableSet.iInter
  intro z
  apply MeasurableSet.iInter
  intro hxy
  apply MeasurableSet.iInter
  intro hyz
  apply MeasurableSet.iInter
  intro hxz
  exact measurableSet_le
    ((Grid.measurable_depth (embedding_ne Z hZ v hxy)).min
      (Grid.measurable_depth (embedding_ne Z hZ v hyz)))
    (Grid.measurable_depth (embedding_ne Z hZ v hxz))

omit [DecidableEq P] [NumberField K] in
lemma good_ae (v : InfinitePlace K) : ∀ᵐ ω ∂Grid.fullLaw, good Z v ω := by
  simp only [good, Filter.eventually_all]
  intro x y z hxy hyz hxz
  exact Grid.depth_ultra_ae (embedding_ne Z hZ v hxy)
    (embedding_ne Z hZ v hyz) (embedding_ne Z hZ v hxz)

instance good_decidable (v : InfinitePlace K) (ω : Grid.FullSample) : Decidable (good Z v ω) :=
  Classical.propDecidable _

def arch (v : InfinitePlace K) (ω : Grid.FullSample) : Depth P where
  value x y := if good Z v ω ∧ x ≠ y then Grid.depth ω (v.embedding (Z x)) (v.embedding (Z y)) else 0
  symm x y := by
    by_cases h : good Z v ω
    · by_cases hxy : x = y
      · subst y; rfl
      · simp [h, hxy, Ne.symm hxy, Grid.depth_symm]
    · simp [h]
  ultra x y z hxy hyz hxz := by
    by_cases h : good Z v ω
    · simpa [h,hxy,hyz,hxz] using h x y z hxy hyz hxz
    · simp [h]

omit [NumberField K] in
lemma arch_value_ae (v : InfinitePlace K) {x y : P} (hxy : x ≠ y) :
    (fun ω => (arch Z v ω).value x y) =ᵐ[Grid.fullLaw]
      (fun ω => Grid.depth ω (v.embedding (Z x)) (v.embedding (Z y))) := by
  filter_upwards [good_ae Z hZ v] with ω h
  simp [arch,h,hxy]

omit [NumberField K] in
lemma arch_measurable (v : InfinitePlace K) (x y : P) :
    Measurable (fun ω => (arch Z v ω).value x y) := by
  by_cases hxy : x = y
  · subst y
    simpa only [arch,ne_eq,not_true_eq_false,and_false,reduceIte] using
      (measurable_const : Measurable (fun _ : Grid.FullSample => (0:ℝ)))
  · simpa [arch,hxy] using (Grid.measurable_depth (embedding_ne Z hZ v hxy)).ite
      (measurableSet_good Z hZ v) (measurable_const : Measurable (fun _ : Grid.FullSample => (0:ℝ)))

omit [NumberField K] in
lemma arch_integrable (v : InfinitePlace K) (x y : P) :
    Integrable (fun ω => (arch Z v ω).value x y) Grid.fullLaw := by
  by_cases hxy : x = y
  · subst y
    simpa only [arch,ne_eq,not_true_eq_false,and_false,reduceIte] using
      (integrable_const (0:ℝ) : Integrable (fun _ : Grid.FullSample => (0:ℝ)) Grid.fullLaw)
  · have hi := (Grid.error_integrable_full (embedding_ne Z hZ v hxy)).sub
      (integrable_const (Real.log ‖v.embedding (Z x) - v.embedding (Z y)‖))
    have he : (fun ω => Grid.error ω (v.embedding (Z x)) (v.embedding (Z y)) -
        Real.log ‖v.embedding (Z x) - v.embedding (Z y)‖) =
        (fun ω => Grid.depth ω (v.embedding (Z x)) (v.embedding (Z y))) := by
      funext ω; simp only [Grid.error,add_sub_cancel_right]
    change Integrable (fun ω => Grid.error ω (v.embedding (Z x)) (v.embedding (Z y)) -
        Real.log ‖v.embedding (Z x) - v.embedding (Z y)‖) Grid.fullLaw at hi
    rw [he] at hi
    exact hi.congr (arch_value_ae Z hZ v hxy).symm

lemma arch_mean (v : InfinitePlace K) (x y : P) (hxy : x ≠ y) :
    (∫ ω, (arch Z v ω).value x y ∂Grid.fullLaw) = -Real.log (v (Z x-Z y)) + Grid.kappa := by
  rw [integral_congr_ae (arch_value_ae Z hZ v hxy)]
  have hh := Grid.mean_error_full (embedding_ne Z hZ v hxy)
  have hi := (arch_integrable Z hZ v x y).congr (arch_value_ae Z hZ v hxy)
  simp only [Grid.error] at hh
  rw [integral_add hi (integrable_const _)] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  rw [← map_sub, InfinitePlace.norm_embedding_eq] at hh
  linarith

def finite (v : FinitePlace K) : Depth P where
  value x y := if x = y then 0 else -Real.log (v (Z x-Z y))
  symm x y := by
    by_cases hxy : x = y
    · subst y; rfl
    · simp only [hxy,Ne.symm hxy,reduceIte]
      rw [← neg_sub (Z x) (Z y), map_neg_eq_map]
  ultra x y z hxy hyz hxz := by
    simp only [hxy,hyz,hxz,reduceIte]
    exact Arithmetic.finite_raw_ultra v (hZ.ne hxy) (hZ.ne hyz) (hZ.ne hxz)

abbrev DiffPair := {p : P × P // p.1 ≠ p.2}

def badPlaces : Finset (FinitePlace K) :=
  (Arithmetic.finite_nonunit_places (fun p : DiffPair (P := P) => Z p.1.1 - Z p.1.2)
    (fun p => sub_ne_zero.mpr (hZ.ne p.2))).toFinset

omit [DecidableEq P] in
lemma badPlaces_mem (v : FinitePlace K) : v ∈ badPlaces Z hZ ↔ ∃ x y, x ≠ y ∧ v (Z x-Z y) ≠ 1 := by
  simp only [badPlaces, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨⟨x,y⟩,hne⟩,hh⟩
    exact ⟨x,y,hne,hh⟩
  · rintro ⟨x,y,hne,hh⟩
    exact ⟨⟨(x,y),hne⟩,hh⟩

lemma finite_value_sum (x y : P) (hxy : x ≠ y) :
    (∑ v ∈ badPlaces Z hZ, (finite Z hZ v).value x y) =
      ∑ᶠ v : FinitePlace K, -Real.log (v (Z x-Z y)) := by
  simp only [finite,hxy,reduceIte]
  symm
  apply finsum_eq_sum_of_support_subset
  intro v hv
  apply (badPlaces_mem Z hZ v).mpr
  refine ⟨x,y,hxy,?_⟩
  intro hh
  exact hv (by simp [hh])

def S (x : P) : ℝ :=
  (∑ v : InfinitePlace K, Arithmetic.archWeight v * ∫ ω, (arch Z v ω).potential x ∂Grid.fullLaw) +
    (Module.finrank ℚ K : ℝ)⁻¹ * ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).potential x

def L (x y : P) (hxy : x ≠ y) : ℝ :=
  (∑ v : InfinitePlace K, Arithmetic.archWeight v * ∫ ω, (arch Z v ω).overlapLength x y hxy ∂Grid.fullLaw) +
    (Module.finrank ℚ K : ℝ)⁻¹ * ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).overlapLength x y hxy

def M : ℝ :=
  (∑ v : InfinitePlace K, Arithmetic.archWeight v * ∫ ω, (arch Z v ω).M ∂Grid.fullLaw) +
    (Module.finrank ℚ K : ℝ)⁻¹ * ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).M

lemma coordinate_overlap_identity (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    L Z hZ x y hxy = Grid.kappa - M Z hZ + S Z hZ x + S Z hZ y := by
  have harch : (∑ v : InfinitePlace K, Arithmetic.archWeight v *
      (∫ ω, (arch Z v ω).M ∂Grid.fullLaw)) +
      (∑ v : InfinitePlace K, Arithmetic.archWeight v *
      (∫ ω, (arch Z v ω).overlapLength x y hxy ∂Grid.fullLaw)) -
      (∑ v : InfinitePlace K, Arithmetic.archWeight v *
      (∫ ω, (arch Z v ω).potential x ∂Grid.fullLaw)) -
      (∑ v : InfinitePlace K, Arithmetic.archWeight v *
      (∫ ω, (arch Z v ω).potential y ∂Grid.fullLaw)) =
      (∑ v : InfinitePlace K, Arithmetic.archWeight v * (-Real.log (v (Z x-Z y)))) + Grid.kappa := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have he : ∀ v : InfinitePlace K,
        Arithmetic.archWeight v * (∫ ω, (arch Z v ω).M ∂Grid.fullLaw) +
        Arithmetic.archWeight v * (∫ ω, (arch Z v ω).overlapLength x y hxy ∂Grid.fullLaw) -
        Arithmetic.archWeight v * (∫ ω, (arch Z v ω).potential x ∂Grid.fullLaw) -
        Arithmetic.archWeight v * (∫ ω, (arch Z v ω).potential y ∂Grid.fullLaw) =
        Arithmetic.archWeight v * (-Real.log (v (Z x-Z y))) + Arithmetic.archWeight v * Grid.kappa := by
      intro v
      have hh := Depth.integral_depth_identity (arch Z v) (arch_measurable Z hZ v)
        (arch_integrable Z hZ v) hn x y hxy
      rw [arch_mean Z hZ v x y hxy] at hh
      linear_combination -Arithmetic.archWeight v * hh
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Arithmetic.sum_archWeight,one_mul]
  have hfin : (∑ v ∈ badPlaces Z hZ, (finite Z hZ v).M) +
      (∑ v ∈ badPlaces Z hZ, (finite Z hZ v).overlapLength x y hxy) -
      (∑ v ∈ badPlaces Z hZ, (finite Z hZ v).potential x) -
      (∑ v ∈ badPlaces Z hZ, (finite Z hZ v).potential y) =
      ∑ᶠ v : FinitePlace K, -Real.log (v (Z x-Z y)) := by
    rw [← finite_value_sum Z hZ x y hxy, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact ((finite Z hZ v).depth_identity hn x y hxy).symm
  have hprod := Arithmetic.normalized_log_product_formula (Z x-Z y) (sub_ne_zero.mpr (hZ.ne hxy))
  dsimp only [L,M,S]
  linear_combination harch + (Module.finrank ℚ K : ℝ)⁻¹ * hfin + hprod

lemma S_nonneg (x : P) : 0 ≤ S Z hZ x := by
  apply add_nonneg
  · exact Finset.sum_nonneg (fun v _ => mul_nonneg (Arithmetic.archWeight_nonneg v)
      (integral_nonneg (fun ω => (arch Z v ω).potential_nonneg x)))
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun v _ => (finite Z hZ v).potential_nonneg x))

lemma L_nonneg (x y : P) (hxy : x ≠ y) : 0 ≤ L Z hZ x y hxy := by
  apply add_nonneg
  · exact Finset.sum_nonneg (fun v _ => mul_nonneg (Arithmetic.archWeight_nonneg v)
      (integral_nonneg (fun ω => (arch Z v ω).overlapLength_nonneg x y hxy)))
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun v _ => (finite Z hZ v).overlapLength_nonneg x y hxy))

end WeakPinned.Global

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u3} [Fintype P] [DecidableEq P]
variable (d : Depth P)

def count (r : ℝ) (C : Finset P) : ℝ := (d.transformed r).count C

def mass (C : Finset P) : ℝ := if 2 ≤ C.card then ∫ r, d.count r C else 0

lemma sum_map_count (m : Multiset (Finset P)) (f : Finset P → ℝ) :
    (m.map f).sum = ∑ C, (m.count C : ℝ) * f C := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
      simp_rw [Nat.cast_add, add_mul]
      rw [Finset.sum_add_distrib]
      simp [add_comm]

lemma sumCells_count (f : Finset P → ℝ) (r : ℝ) :
    d.sumCells f r = ∑ C, d.count r C * f C := sum_map_count _ _

lemma count_nonneg (r : ℝ) (C : Finset P) : 0 ≤ d.count r C := Nat.cast_nonneg _

lemma count_le_overlap (r : ℝ) (C : Finset P) (x y : P) (hx : x ∈ C) (hy : y ∈ C) :
    d.count r C ≤ d.pairOverlap r x y := by
  rw [pairOverlap, d.sumCells_count]
  calc
    d.count r C = d.count r C * (if x ∈ C ∧ y ∈ C then (1 : ℝ) else 0) := by simp [hx,hy]
    _ ≤ _ := Finset.single_le_sum (f := fun D => d.count r D * (if x ∈ D ∧ y ∈ D then (1 : ℝ) else 0)) (fun D _ => mul_nonneg (d.count_nonneg r D) (by positivity)) (Finset.mem_univ C)

lemma measurable_count (C : Finset P) : Measurable (fun r => d.count r C) := by
  let F : Finset (Finset P) × Finset (Finset P) → ℝ := fun st =>
    (((st.1.filter (fun D => ¬Fintype.card P < 2*D.card)).val +
       st.2.val.map (fun D => Dᶜ)).count C : ℝ)
  have hh : Measurable (fun r => F (d.cells r, d.giants r)) :=
    (measurable_of_finite F).comp (d.measurable_cells.prodMk d.measurable_giants)
  change Measurable (fun r => F (d.cells r, d.giants r))
  exact hh

lemma integrable_count (hn : 2 ≤ Fintype.card P) (C : Finset P) (hC : 2 ≤ C.card) :
    Integrable (fun r => d.count r C) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hC
  apply (d.integrable_pairOverlap hn x y hxy).mono' (d.measurable_count C).aestronglyMeasurable
  filter_upwards with r
  simpa only [Real.norm_eq_abs, abs_of_nonneg (d.count_nonneg r C)] using d.count_le_overlap r C x y hx hy

lemma mass_nonneg (C : Finset P) : 0 ≤ d.mass C := by
  unfold mass
  split_ifs
  · exact integral_nonneg (fun r => d.count_nonneg r C)
  · rfl

lemma mass_singleton (C : Finset P) (hC : C.card ≤ 1) : d.mass C = 0 := by
  simp [mass, show ¬2 ≤ C.card by omega]

lemma mass_le_overlap (hn : 2 ≤ Fintype.card P) (C : Finset P) (x y : P)
    (hxy : x ≠ y) (hx : x ∈ C) (hy : y ∈ C) :
    d.mass C ≤ d.overlapLength x y hxy := by
  have hC : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
  rw [mass, if_pos hC, overlapLength]
  exact integral_mono (d.integrable_count hn C hC) (d.integrable_pairOverlap hn x y hxy)
    (fun r => d.count_le_overlap r C x y hx hy)

lemma integral_sumCells (hn : 2 ≤ Fintype.card P) (f : Finset P → ℝ)
    (hf : ∀ C, C.card ≤ 1 → f C = 0) :
    (∫ r, d.sumCells f r) = ∑ C, d.mass C * f C := by
  have hi (C : Finset P) : Integrable (fun r => d.count r C * f C) := by
    by_cases hC : 2 ≤ C.card
    · exact (d.integrable_count hn C hC).mul_const _
    · simp [hf C (by omega)]
  simp_rw [d.sumCells_count]
  rw [integral_finsetSum _ (fun C _ => hi C)]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hC : 2 ≤ C.card
  · simp [mass,hC,integral_mul_const]
  · simp [mass,hC,hf C (by omega)]

lemma mass_overlap (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    (∑ C, d.mass C * (if x ∈ C ∧ y ∈ C then (1 : ℝ) else 0)) =
      d.overlapLength x y hxy := by
  symm
  apply d.integral_sumCells hn
  intro C hC
  have hh : ¬(x ∈ C ∧ y ∈ C) := by
    rintro ⟨hx,hy⟩
    have := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
    omega
  simp [hh]

section Param
variable {Ω : Type u4} [MeasurableSpace Ω] (D : Ω → Depth P)
    (hD : ∀ x y, Measurable (fun ω => (D ω).value x y))
include hD
lemma measurable_count_param (C : Finset P) :
    Measurable (fun p : Ω × ℝ => (D p.1).count p.2 C) := by
  let F : Finset (Finset P) × Finset (Finset P) → ℝ := fun st =>
    (((st.1.filter (fun E => ¬Fintype.card P < 2*E.card)).val +
       st.2.val.map (fun E => Eᶜ)).count C : ℝ)
  have hm : Measurable (fun p : Ω×ℝ => ((D p.1).cells p.2, (D p.1).giants p.2)) :=
    (measurable_cells_param (P:=P) (Ω:=Ω×ℝ) (fun p : Ω×ℝ => D p.1)
      (fun x y => (hD x y).comp measurable_fst) Prod.snd measurable_snd).prodMk
    (measurable_giants_param (P:=P) (Ω:=Ω×ℝ) (fun p : Ω×ℝ => D p.1)
      (fun x y => (hD x y).comp measurable_fst) Prod.snd measurable_snd)
  have hh : Measurable (fun p : Ω×ℝ => F ((D p.1).cells p.2, (D p.1).giants p.2)) :=
    (measurable_of_finite F).comp hm
  change Measurable (fun p : Ω×ℝ => F ((D p.1).cells p.2, (D p.1).giants p.2))
  exact hh

lemma measurable_mass_param (C : Finset P) : Measurable (fun ω => (D ω).mass C) := by
  unfold mass
  split_ifs with hC
  · exact (measurable_count_param D hD C).stronglyMeasurable.integral_prod_right.measurable
  · exact measurable_const

lemma integrable_mass_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (hn : 2 ≤ Fintype.card P) (C : Finset P) :
    Integrable (fun ω => (D ω).mass C) μ := by
  by_cases hC : 2 ≤ C.card
  · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hC
    apply (integrable_overlapLength_param D hD hi hn x y hxy).mono'
      (measurable_mass_param D hD C).aestronglyMeasurable
    filter_upwards with ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((D ω).mass_nonneg C)] using
      (D ω).mass_le_overlap hn C x y hxy hx hy
  · simp only [mass, hC, reduceIte]
    exact integrable_zero _ _ _

lemma averaged_mass_overlap {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    (∑ C, (∫ ω, (D ω).mass C ∂μ) * (if x ∈ C ∧ y ∈ C then (1 : ℝ) else 0)) =
      ∫ ω, (D ω).overlapLength x y hxy ∂μ := by
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun C _ => (integrable_mass_param D hD hi hn C).mul_const _)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun ω => (D ω).mass_overlap hn x y hxy))
end Param
end WeakPinned.Hierarchy.Depth

end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/Variance.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/Variance.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: direct import of the previous local module for the isolated arithmetic argument.
-/

namespace OAI

universe u1 u2 u3 u4 u5

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators

/- Finite off-diagonal variance. All diagonal terms are identically zero,
   not O(1/n): singleton cells may persist forever. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace WeakPinned.Variance

variable {P : Type u1} [Fintype P] [DecidableEq P]

def prob (B : Finset P) (x : P) : ℝ := if x ∈ B then 1 / B.card else 0

def pairProb (B : Finset P) (x y : P) : ℝ :=
  if x ∈ B ∧ y ∈ B ∧ x ≠ y then 1 / ((B.card : ℝ) * (B.card - 1)) else 0

/-- Mixed cell probability, including B=P without an undefined outside branch.
    The outside column formula is never used when B=P. -/
def mixedProb (B : Finset P) (x y : P) : ℝ :=
  if x ∈ B ∧ x ≠ y then
    if y ∈ B then 1 / ((Fintype.card P : ℝ) * (B.card - 1))
    else 1 / ((Fintype.card P : ℝ) * B.card)
  else 0

lemma sum_prob (B : Finset P) (hB : B.Nonempty) : ∑ x, prob B x = 1 := by
  classical
  rw [show (∑ x, prob B x) = ∑ x ∈ B, 1 / (B.card : ℝ) by simp [prob]]
  simp [hB.card_ne_zero]

lemma sum_pairProb (B : Finset P) (hB : 2 ≤ B.card) (x : P) :
    ∑ y, pairProb B x y = prob B x := by
  classical
  by_cases hx : x ∈ B
  · have hk : (B.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : B.card ≠ 0)
    have hk1 : (B.card : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
      linarith
    have he : ∀ y, pairProb B x y = if y ∈ B.erase x then
        1 / ((B.card : ℝ) * (B.card - 1)) else 0 := by
      intro y
      simp only [pairProb, hx, true_and, Finset.mem_erase, ne_comm (a := y)]
      simp only [and_comm]
    simp_rw [he]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, Finset.card_erase_of_mem hx]
    rw [Nat.cast_sub (by omega)]
    simp only [Nat.cast_one, prob, hx, reduceIte]
    field_simp
  · simp [pairProb, prob, hx]

omit [Fintype P] in
lemma pairProb_symm (B : Finset P) (x y : P) : pairProb B x y = pairProb B y x := by
  simp only [pairProb, and_left_comm, ne_comm]

omit [Fintype P] in
lemma pairProb_diag (B : Finset P) (x : P) : pairProb B x x = 0 := by
  simp [pairProb]

omit [DecidableEq P] in
lemma ambient_card_ge_two (B : Finset P) (hB : 2 ≤ B.card) :
    2 ≤ Fintype.card P := hB.trans (Finset.card_le_univ B)

lemma mixedProb_decompose (B : Finset P) (hB : 2 ≤ B.card) (x y : P) :
    mixedProb B x y = (B.card : ℝ) / Fintype.card P * pairProb B x y +
      prob B x / Fintype.card P * (if y ∈ B then 0 else 1) := by
  have hk : (B.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : B.card ≠ 0)
  have hn : (Fintype.card P : ℝ) ≠ 0 := by
    exact_mod_cast (by have := ambient_card_ge_two B hB; omega : Fintype.card P ≠ 0)
  have hk1 : (B.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
    linarith
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases hxy : x = y
  all_goals simp_all [mixedProb, pairProb, prob]
  all_goals field_simp

lemma sum_mixedProb (B : Finset P) (hB : 2 ≤ B.card) (x : P) :
    ∑ y, mixedProb B x y = prob B x := by
  have hn : (Fintype.card P : ℝ) ≠ 0 := by
    exact_mod_cast (by have := ambient_card_ge_two B hB; omega : Fintype.card P ≠ 0)
  have hout : (∑ y : P, (if y ∈ B then (0 : ℝ) else 1)) =
      Fintype.card P - (B.card : ℝ) := by
    have he : ∀ y : P, (if y ∈ B then (0 : ℝ) else 1) =
        if y ∈ Bᶜ then 1 else 0 := by intro y; simp
    simp_rw [he]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_compl,
      Nat.cast_sub (Finset.card_le_univ B)]
  simp_rw [mixedProb_decompose B hB, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_pairProb B hB, hout]
  field_simp
  ring

lemma sum_mixedProb_left (B : Finset P) (hB : 2 ≤ B.card) (y : P) :
    ∑ x, mixedProb B x y = 1 / Fintype.card P := by
  have hk : (B.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : B.card ≠ 0)
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  simp_rw [mixedProb_decompose B hB, Finset.sum_add_distrib,
    ← Finset.mul_sum, pairProb_symm B _ y, sum_pairProb B hB,
    ← Finset.sum_mul, ← Finset.sum_div, sum_prob B hne]
  by_cases hy : y ∈ B <;> simp [prob, hy]
  field_simp

lemma mixedProb_diag (B : Finset P) (x : P) : mixedProb B x x = 0 := by
  simp [mixedProb]

def signedPair (B : Finset P) (x y : P) : ℝ :=
  pairProb B x y - 2 * mixedProb B x y + pairProb Finset.univ x y

lemma signedPair_diag (B : Finset P) (x : P) : signedPair B x x = 0 := by
  simp [signedPair, pairProb_diag, mixedProb_diag]

lemma signedPair_row (B : Finset P) (hB : 2 ≤ B.card) (x : P) :
    (∑ y, signedPair B x y) = 1 / Fintype.card P - prob B x := by
  have hP : 2 ≤ (Finset.univ : Finset P).card := ambient_card_ge_two B hB
  simp_rw [signedPair, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_pairProb B hB, sum_mixedProb B hB,
    sum_pairProb Finset.univ hP]
  simp only [prob, Finset.mem_univ, reduceIte, Finset.card_univ]
  ring

lemma signedPair_col (B : Finset P) (hB : 2 ≤ B.card) (y : P) :
    (∑ x, signedPair B x y) = prob B y - 1 / Fintype.card P := by
  have hP : 2 ≤ (Finset.univ : Finset P).card := ambient_card_ge_two B hB
  simp_rw [signedPair, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_mixedProb_left B hB, pairProb_symm B _ y,
    pairProb_symm Finset.univ _ y, sum_pairProb B hB,
    sum_pairProb Finset.univ hP]
  simp only [prob, Finset.mem_univ, reduceIte, Finset.card_univ]
  ring

/-- Exact cancellation against every additive off-diagonal overlap kernel.
    Only the sum of the two marginals is constrained. -/
lemma additive_cancel (H L : P → P → ℝ) (b : ℝ) (S : P → ℝ)
    (hdiag : ∀ x, H x x = 0)
    (hmass : (∑ x, ∑ y, H x y) = 0)
    (hmarg : ∀ x, (∑ y, H x y) + ∑ y, H y x = 0)
    (hL : ∀ x y, x ≠ y → L x y = b + S x + S y) :
    (∑ x, ∑ y, H x y * L x y) = 0 := by
  have hterm (x y : P) : H x y * L x y = H x y * (b + S x + S y) := by
    by_cases h : x = y
    · subst y; simp [hdiag]
    · rw [hL x y h]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hb : (∑ x, ∑ y, H x y * b) = (∑ x, ∑ y, H x y) * b := by
    simp_rw [Finset.sum_mul]
  rw [hb, hmass, zero_mul, zero_add]
  have h₁ : (∑ x, ∑ y, H x y * S x) = ∑ x, (∑ y, H x y) * S x := by
    simp_rw [Finset.sum_mul]
  have h₂ : (∑ x, ∑ y, H x y * S y) = ∑ x, (∑ y, H y x) * S x := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x _
  rw [← add_mul, hmarg, zero_mul]

lemma variance_cancel (B : Finset P) (hB : 2 ≤ B.card)
    (L : P → P → ℝ) (b : ℝ) (S : P → ℝ)
    (hL : ∀ x y, x ≠ y → L x y = b + S x + S y) :
    (∑ x, ∑ y, signedPair B x y * L x y) = 0 := by
  apply additive_cancel _ _ b S (signedPair_diag B) _ _ hL
  · simp_rw [signedPair_row B hB, Finset.sum_sub_distrib]
    have hn : (Fintype.card P : ℝ) ≠ 0 := by
      exact_mod_cast (by have := ambient_card_ge_two B hB; omega : Fintype.card P ≠ 0)
    rw [sum_prob B (Finset.card_pos.mp (by omega))]
    simp [hn]
  · intro x
    rw [signedPair_row B hB, signedPair_col B hB]
    ring

/-- Exact cell probabilities, with the diagonal excluded. -/
def pairCell (B C : Finset P) : ℝ := ∑ x ∈ C, ∑ y ∈ C, pairProb B x y

def mixedCell (B C : Finset P) : ℝ := ∑ x ∈ C, ∑ y ∈ C, mixedProb B x y

def cellProb (B C : Finset P) : ℝ := ((B ∩ C).card : ℝ) / B.card

omit [Fintype P] in
lemma sum_prob_cell (B C : Finset P) : ∑ x ∈ C, prob B x = cellProb B C := by
  simp only [prob, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    cellProb, Finset.inter_comm]

omit [Fintype P] in
lemma pairCell_formula (B C : Finset P) :
    pairCell B C = ((B ∩ C).card : ℝ) * ((B ∩ C).card - 1) /
      ((B.card : ℝ) * (B.card - 1)) := by
  classical
  unfold pairCell pairProb
  rw [← Finset.sum_product C C (fun xy : P × P =>
    if xy.1 ∈ B ∧ xy.2 ∈ B ∧ xy.1 ≠ xy.2 then
      1 / ((B.card : ℝ) * (B.card - 1)) else 0), ← Finset.sum_filter]
  have hf : (C ×ˢ C).filter (fun xy => xy.1 ∈ B ∧ xy.2 ∈ B ∧ xy.1 ≠ xy.2) =
      (B ∩ C).offDiag := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_inter]
    tauto
  rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, ← Nat.mul_sub_one]
  by_cases hb : (B ∩ C).card = 0
  · simp [hb]
  · rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    ring

omit [Fintype P] in
lemma sum_outside_cell (B C : Finset P) :
    (∑ y ∈ C, if y ∈ B then (0 : ℝ) else 1) =
      (C.card : ℝ) - (B ∩ C).card := by
  have he : ∀ y, (if y ∈ B then (0 : ℝ) else 1) =
      if y ∉ B then 1 else 0 := by intro y; split_ifs <;> rfl
  simp_rw [he]
  rw [← Finset.sum_filter]
  rw [show C.filter (fun y => y ∉ B) = C \ B by ext y; simp]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff,
    Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)]

lemma mixedCell_formula (B C : Finset P) (hB : 2 ≤ B.card) :
    mixedCell B C = (B.card : ℝ) / Fintype.card P * pairCell B C +
      cellProb B C / Fintype.card P * ((C.card : ℝ) - (B ∩ C).card) := by
  unfold mixedCell
  simp_rw [mixedProb_decompose B hB, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_outside_cell B C, ← Finset.sum_mul, ← Finset.sum_div, sum_prob_cell B C]
  rfl

omit [Fintype P] in
lemma cellProb_nonneg (B C : Finset P) : 0 ≤ cellProb B C := by
  unfold cellProb
  positivity

omit [Fintype P] in
lemma cellProb_le_one (B C : Finset P) : cellProb B C ≤ 1 := by
  unfold cellProb
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₂ := C))
  · positivity

omit [Fintype P] in
lemma pairCell_nonneg (B C : Finset P) : 0 ≤ pairCell B C := by
  unfold pairCell pairProb
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split_ifs with h
  · have : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨x,h.1,y,h.2.1,h.2.2⟩
    have : (2 : ℝ) ≤ B.card := by exact_mod_cast this
    have : 0 ≤ (B.card : ℝ) - 1 := by linarith
    positivity
  · rfl

private lemma pair_fraction (k b : ℝ) (hk : k ≠ 0) (hk1 : k - 1 ≠ 0) :
    b * (b-1) / (k*(k-1)) = (b/k)^2 - (b/k)*(1-b/k)/(k-1) := by
  field_simp
  ring

omit [Fintype P] in
lemma pairCell_centered (B C : Finset P) (hB : 2 ≤ B.card) :
    pairCell B C = (cellProb B C)^2 - cellProb B C * (1-cellProb B C) /
      ((B.card : ℝ) - 1) := by
  have hk : (B.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : B.card ≠ 0)
  have hk1 : (B.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
    linarith
  rw [pairCell_formula, cellProb, pair_fraction _ _ hk hk1]

lemma mixedCell_centered (B C : Finset P) (hB : 2 ≤ B.card) :
    mixedCell B C = cellProb Finset.univ C * cellProb B C -
      (B.card : ℝ) / Fintype.card P *
        (cellProb B C * (1-cellProb B C) / ((B.card : ℝ)-1)) := by
  have hk : (B.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : B.card ≠ 0)
  rw [mixedCell_formula B C hB, pairCell_centered B C hB]
  simp only [cellProb, Finset.univ_inter, Finset.card_univ]
  field_simp
  ring

lemma mixedCell_le_product (B C : Finset P) (hB : 2 ≤ B.card) :
    mixedCell B C ≤ cellProb Finset.univ C * cellProb B C := by
  rw [mixedCell_centered B C hB]
  have hp := cellProb_nonneg B C
  have hp1 := cellProb_le_one B C
  have hk : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
  have hk0 : 0 ≤ (B.card : ℝ) - 1 := by linarith
  have hp10 : 0 ≤ 1-cellProb B C := sub_nonneg.mpr hp1
  have hh : 0 ≤ (B.card : ℝ) / Fintype.card P *
      (cellProb B C * (1-cellProb B C) / ((B.card : ℝ)-1)) := by positivity
  linarith

lemma signedCell_formula (B C : Finset P) (hB : 2 ≤ B.card) :
    (∑ x ∈ C, ∑ y ∈ C, signedPair B x y) =
      (cellProb B C - cellProb Finset.univ C)^2 +
      (2 * (B.card : ℝ) / Fintype.card P - 1) *
        (cellProb B C * (1-cellProb B C) / ((B.card : ℝ)-1)) -
      cellProb Finset.univ C * (1-cellProb Finset.univ C) /
        ((Fintype.card P : ℝ)-1) := by
  have hP : 2 ≤ (Finset.univ : Finset P).card := ambient_card_ge_two B hB
  simp_rw [signedPair, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change pairCell B C - 2 * mixedCell B C + pairCell Finset.univ C = _
  rw [pairCell_centered B C hB, mixedCell_centered B C hB,
    pairCell_centered Finset.univ C hP]
  simp only [Finset.card_univ]
  ring

private lemma pair_fraction_bounds (n m : ℝ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (1/2) * (m/n)^2 ≤ m*(m-1)/(n*(n-1)) ∧
      m*(m-1)/(n*(n-1)) ≤ (m/n)^2 := by
  have hn : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hmn0 : 0 ≤ m/n := div_nonneg (by linarith) hn.le
  have hlow : m/(2*n) ≤ (m-1)/(n-1) := by
    apply (div_le_div_iff₀ (by positivity) hn1).mpr
    nlinarith [mul_nonneg hn.le (show 0 ≤ m-2 by linarith)]
  have hupp : (m-1)/(n-1) ≤ m/n := by
    apply (div_le_div_iff₀ hn1 hn).mpr
    nlinarith
  have he : m*(m-1)/(n*(n-1)) = (m/n)*((m-1)/(n-1)) := by
    field_simp
  rw [he]
  constructor
  · calc
      (1/2) * (m/n)^2 = (m/n)*(m/(2*n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hmn0
  · simpa only [sq] using mul_le_mul_of_nonneg_left hupp hmn0

lemma uniform_pair_comparison (C : Finset P) (hC : 2 ≤ C.card) :
    (1/2) * (cellProb Finset.univ C)^2 ≤ pairCell Finset.univ C ∧
      pairCell Finset.univ C ≤ (cellProb Finset.univ C)^2 := by
  rw [pairCell_formula]
  simp only [cellProb, Finset.univ_inter, Finset.card_univ]
  apply pair_fraction_bounds
  · exact_mod_cast hC
  · exact_mod_cast Finset.card_le_univ C

omit [Fintype P] in
lemma fiber_pair_lower (B C : Finset P) (hB : 2 ≤ B.card) :
    (1/2) * (if 2 / (B.card : ℝ) ≤ cellProb B C then (cellProb B C)^2 else 0) ≤
      pairCell B C := by
  split_ifs with hp
  · have hk : 0 < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
    have hb : (2 : ℝ) ≤ (B ∩ C).card :=
      (div_le_div_iff_of_pos_right hk).mp hp
    rw [pairCell_formula, cellProb]
    exact (pair_fraction_bounds _ _ hb
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₂ := C)))).1
  · simpa only [mul_zero] using pairCell_nonneg B C

omit [Fintype P] in
lemma singleton_pairCell (B C : Finset P) (hC : C.card ≤ 1) : pairCell B C = 0 := by
  unfold pairCell
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  have : x = y := Finset.card_le_one.mp hC x hx y hy
  subst y
  exact pairProb_diag B x

lemma singleton_mixedCell (B C : Finset P) (hC : C.card ≤ 1) : mixedCell B C = 0 := by
  unfold mixedCell
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  have : x = y := Finset.card_le_one.mp hC x hx y hy
  subst y
  exact mixedProb_diag B x

omit [Fintype P] in
lemma singleton_fiber_term (B C : Finset P) (hB : 2 ≤ B.card) (hC : C.card ≤ 1) :
    (if 2 / (B.card : ℝ) ≤ cellProb B C then (cellProb B C)^2 else 0) = 0 := by
  have hk : 0 < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
  have hi : (B ∩ C).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans hC
  have hiR : ((B ∩ C).card : ℝ) < 2 := by exact_mod_cast (by omega : (B ∩ C).card < 2)
  have hp : cellProb B C < 2 / (B.card : ℝ) :=
    (div_lt_div_iff_of_pos_right hk).mpr hiR
  simp only [not_le.mpr hp, reduceIte]

def signedCell (B C : Finset P) : ℝ := pairCell B C - 2 * mixedCell B C +
    pairCell Finset.univ C

lemma signedCell_eq (B C : Finset P) :
    signedCell B C = ∑ x ∈ C, ∑ y ∈ C, signedPair B x y := by
  simp only [signedCell, pairCell, mixedCell, signedPair,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

lemma singleton_signedCell (B C : Finset P) (hC : C.card ≤ 1) : signedCell B C = 0 := by
  simp [signedCell, singleton_pairCell _ _ hC, singleton_mixedCell _ _ hC]

private lemma correction_bound (p k ε : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : 0 < k-1) (he : 1/(k-1) ≤ ε) :
    0 ≤ p*(1-p)/(k-1) ∧ p*(1-p)/(k-1) ≤ ε*p := by
  have hε : 0 ≤ ε := (by positivity : 0 ≤ 1/(k-1)).trans he
  constructor
  · exact div_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) hk.le
  · calc
      p*(1-p)/(k-1) ≤ p/(k-1) := by
        apply div_le_div_of_nonneg_right _ hk.le
        nlinarith [sq_nonneg p]
      _ = p * (1/(k-1)) := by ring
      _ ≤ p*ε := mul_le_mul_of_nonneg_left he hp
      _ = _ := mul_comm _ _

/-- The finite large-cell estimate before converting a to pair mass. -/
lemma signedCell_lower (B C : Finset P) (hB : 2 ≤ B.card) (ε : ℝ)
    (hk : 1 / ((B.card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card P : ℝ)-1) ≤ ε) :
    (cellProb B C - cellProb Finset.univ C)^2 -
      ε * (cellProb B C + cellProb Finset.univ C) ≤ signedCell B C := by
  have hkr : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
  have hnr : (2 : ℝ) ≤ Fintype.card P := by exact_mod_cast ambient_card_ge_two B hB
  have hp := correction_bound (cellProb B C) (B.card : ℝ) ε
    (cellProb_nonneg B C) (cellProb_le_one B C) (by linarith) hk
  have ha := correction_bound (cellProb Finset.univ C) (Fintype.card P : ℝ) ε
    (cellProb_nonneg _ C) (cellProb_le_one _ C) (by linarith) hn
  rw [signedCell_eq, signedCell_formula B C hB]
  have hc : 0 ≤ 2 * (B.card : ℝ) / Fintype.card P := by positivity
  nlinarith [mul_nonneg hc hp.1]

section Family
variable {I : Type u2} [Fintype I]
variable (w : I → ℝ) (B : I → Finset P)

lemma mean_cell_bound (C : Finset P) (M : ℝ)
    (hdom : ∀ x, (∑ i, w i * prob (B i) x) ≤ M * prob Finset.univ x) :
    (∑ i, w i * cellProb (B i) C) ≤ M * cellProb Finset.univ C := by
  simp_rw [← sum_prob_cell, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => hdom x

lemma family_large_raw (C : Finset P) (M ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1) (hε : 0 ≤ ε)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card P : ℝ)-1) ≤ ε)
    (hmean : (∑ i, w i * cellProb (B i) C) ≤ M * cellProb Finset.univ C) :
    (∑ i, w i * (cellProb (B i) C - cellProb Finset.univ C)^2) -
      ε*(M+1)*cellProb Finset.univ C ≤ (∑ i, w i * signedCell (B i) C) := by
  let a := cellProb Finset.univ C
  have ha : 0 ≤ a := cellProb_nonneg _ _
  have hc : (∑ i, w i * cellProb (B i) C) + (∑ i, w i)*a ≤ (M+1)*a := by
    have := mul_le_mul_of_nonneg_right hW ha
    dsimp [a] at *
    linarith
  calc
    _ ≤ (∑ i, w i * (cellProb (B i) C - a)^2) -
        ε*((∑ i, w i * cellProb (B i) C)+(∑ i, w i)*a) := by
      have := mul_le_mul_of_nonneg_left hc hε
      dsimp [a] at *
      nlinarith
    _ = ∑ i, w i * ((cellProb (B i) C - a)^2 - ε*(cellProb (B i) C+a)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
      rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (signedCell_lower (B i) C (hB i) ε (hk i) hn) (hw i)

lemma family_large (C : Finset P) (M ε τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hτ : 0 < τ) (hC : 2 ≤ C.card) (ha : τ ≤ cellProb Finset.univ C)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card P : ℝ)-1) ≤ ε)
    (hmean : (∑ i, w i * cellProb (B i) C) ≤ M * cellProb Finset.univ C) :
    (∑ i, w i * (cellProb (B i) C - cellProb Finset.univ C)^2) -
      (2*ε*(M+1)/τ)*pairCell Finset.univ C ≤ (∑ i, w i * signedCell (B i) C) := by
  have hcomp := (uniform_pair_comparison C hC).1
  have ha0 := cellProb_nonneg (Finset.univ : Finset P) C
  have hmass : cellProb Finset.univ C ≤ 2*pairCell Finset.univ C/τ := by
    apply (le_div_iff₀ hτ).mpr
    nlinarith [mul_le_mul_of_nonneg_right ha ha0]
  have herr := mul_le_mul_of_nonneg_left hmass (show 0 ≤ ε*(M+1) by positivity)
  have h := family_large_raw w B C M ε hw hW hε hB hk hn hmean
  have he : ε*(M+1)*(2*pairCell Finset.univ C/τ) =
      (2*ε*(M+1)/τ)*pairCell Finset.univ C := by ring
  rw [he] at herr
  linarith

lemma family_small (C : Finset P) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : 0 ≤ M) (hC : 2 ≤ C.card)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hmean : (∑ i, w i * cellProb (B i) C) ≤ M * cellProb Finset.univ C) :
    (1/2) * (∑ i, w i * (if 2 / ((B i).card : ℝ) ≤ cellProb (B i) C then
      (cellProb (B i) C)^2 else 0)) - 4*M*pairCell Finset.univ C ≤
      (∑ i, w i * signedCell (B i) C) := by
  let a := cellProb Finset.univ C
  have ha0 : 0 ≤ a := cellProb_nonneg _ _
  have hp0 := pairCell_nonneg (Finset.univ : Finset P) C
  have hc := (uniform_pair_comparison C hC).1
  have hterm (i : I) :
      (1/2)*(if 2 / ((B i).card : ℝ) ≤ cellProb (B i) C then
        (cellProb (B i) C)^2 else 0) - 2*a*cellProb (B i) C ≤ signedCell (B i) C := by
    have h₁ := fiber_pair_lower (B i) C (hB i)
    have h₂ := mixedCell_le_product (B i) C (hB i)
    dsimp [signedCell, a] at *
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hterm i) (hw i))
  have he : (∑ i, w i * ((1/2)*(if 2 / ((B i).card : ℝ) ≤ cellProb (B i) C then
        (cellProb (B i) C)^2 else 0) - 2*a*cellProb (B i) C)) =
      (1/2)*(∑ i, w i * (if 2 / ((B i).card : ℝ) ≤ cellProb (B i) C then
        (cellProb (B i) C)^2 else 0)) - 2*a*(∑ i, w i * cellProb (B i) C) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hs
  have hmean' := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2*a by positivity)
  have hcomp := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*M by positivity)
  dsimp [a] at *
  nlinarith

end Family

/-- Zero pair overlap is precisely an empty or singleton occurrence. -/
lemma zero_uniform_pair_iff (C : Finset P) :
    pairCell Finset.univ C = 0 ↔ C.card ≤ 1 := by
  refine ⟨?_, singleton_pairCell _ _⟩
  intro h
  by_contra! hc
  have hc2 : 2 ≤ C.card := hc
  have hn : 0 < (Fintype.card P : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card P by have := Finset.card_le_univ C; omega)
  have hm : 0 < (C.card : ℝ) := by exact_mod_cast (by omega : 0 < C.card)
  have ha : 0 < cellProb Finset.univ C := by
    simpa only [cellProb, Finset.univ_inter, Finset.card_univ] using div_pos hm hn
  have hh := (uniform_pair_comparison C hc2).1
  rw [h] at hh
  have : 0 < (1/2 : ℝ)*(cellProb Finset.univ C)^2 := by positivity
  linarith

section CellIntegral
variable {Ω : Type u3} [MeasurableSpace Ω]
-- A finite set of vertex labels is discrete. No condition is imposed on the
-- underlying cell-occurrence measure, which may have infinite singleton tails.
local instance : MeasurableSpace (Finset P) := ⊤
local instance : DiscreteMeasurableSpace (Finset P) := ⟨fun _ => trivial⟩

private lemma finite_weighted_bound {T : Type u4} [Fintype T]
    (f q : T → ℝ) (hq : ∀ t, 0 ≤ q t) (hf : ∀ t, q t = 0 → f t = 0) :
    ∃ K : ℝ, ∀ t, |f t| ≤ K*q t := by
  classical
  refine ⟨∑ t, |f t / q t|, ?_⟩
  intro t
  by_cases ht : q t = 0
  · simp [ht, hf t ht]
  · calc
      |f t| = |f t / q t| * q t := by
        rw [abs_div, abs_of_nonneg (hq t), div_mul_cancel₀ _ ht]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (s := Finset.univ) (f := fun t => |f t / q t|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ t)) (hq t)

/-- The only integrability input needed for any fixed finite cell function
    vanishing on singletons is integrability of the off-diagonal pair mass. -/
lemma integrable_cell_function (C : Ω → Finset P) (μ : Measure Ω)
    (hC : Measurable C) (hq : Integrable (fun ω => pairCell Finset.univ (C ω)) μ)
    (f : Finset P → ℝ) (hf : ∀ D, D.card ≤ 1 → f D = 0) :
    Integrable (fun ω => f (C ω)) μ := by
  obtain ⟨K,hK⟩ := finite_weighted_bound f (pairCell Finset.univ)
    (pairCell_nonneg _) (fun D hd => hf D ((zero_uniform_pair_iff D).mp hd))
  apply (hq.const_mul K).mono' ((measurable_of_finite f).comp hC).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hK (C ω)

def offDiagonalCell (C : Finset P) (x y : P) : ℝ :=
  if x ≠ y ∧ x ∈ C ∧ y ∈ C then 1 else 0

omit [Fintype P] in
lemma offDiagonalCell_singleton (C : Finset P) (x y : P) (hC : C.card ≤ 1) :
    offDiagonalCell C x y = 0 := by
  unfold offDiagonalCell
  split_ifs with h
  · exact False.elim (h.1 (Finset.card_le_one.mp hC x h.2.1 y h.2.2))
  · rfl

def overlap (C : Ω → Finset P) (μ : Measure Ω) (x y : P) : ℝ :=
  ∫ ω, offDiagonalCell (C ω) x y ∂μ

lemma cell_sum_eq (H : P → P → ℝ) (hdiag : ∀ x, H x x = 0) (C : Finset P) :
    (∑ x ∈ C, ∑ y ∈ C, H x y) = ∑ x, ∑ y, H x y * offDiagonalCell C x y := by
  have he (x y : P) : H x y * offDiagonalCell C x y =
      if x ∈ C then if y ∈ C then H x y else 0 else 0 := by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> by_cases hxy : x = y
    all_goals simp_all [offDiagonalCell]
  simp_rw [he]
  simp

lemma integral_signedCell (C : Ω → Finset P) (μ : Measure Ω)
    (hC : Measurable C) (hq : Integrable (fun ω => pairCell Finset.univ (C ω)) μ)
    (B : Finset P) :
    (∫ ω, signedCell B (C ω) ∂μ) = ∑ x, ∑ y, signedPair B x y * overlap C μ x y := by
  have hi (x y : P) : Integrable (fun ω => signedPair B x y * offDiagonalCell (C ω) x y) μ :=
    (integrable_cell_function C μ hC hq (fun D => offDiagonalCell D x y)
      (fun D hD => offDiagonalCell_singleton D x y hD)).const_mul _
  calc
    _ = ∫ ω, ∑ x, ∑ y, signedPair B x y * offDiagonalCell (C ω) x y ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        change signedCell B (C ω) = _
        rw [signedCell_eq, cell_sum_eq _ (signedPair_diag B)]
    _ = ∑ x, ∑ y, ∫ ω, signedPair B x y * offDiagonalCell (C ω) x y ∂μ := by
      rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
      apply Finset.sum_congr rfl
      intro x _
      exact integral_finsetSum _ (fun y _ => hi x y)
    _ = _ := by simp only [overlap, integral_const_mul]

lemma integrated_cancel (C : Ω → Finset P) (μ : Measure Ω)
    (hC : Measurable C) (hq : Integrable (fun ω => pairCell Finset.univ (C ω)) μ)
    (b : ℝ) (S : P → ℝ)
    (hL : ∀ x y, x ≠ y → overlap C μ x y = b + S x + S y)
    (B : Finset P) (hB : 2 ≤ B.card) :
    (∫ ω, signedCell B (C ω) ∂μ) = 0 := by
  rw [integral_signedCell C μ hC hq]
  exact variance_cancel B hB _ b S hL

section Quantitative
variable {I : Type u5} [Fintype I]

def varianceCell (w : I → ℝ) (B : I → Finset P) (T : ℝ) (D : Finset P) : ℝ :=
  if T < D.card then
    ∑ i, w i * (cellProb (B i) D - cellProb Finset.univ D)^2
  else (1/2) * ∑ i, w i *
    (if 2 / ((B i).card : ℝ) ≤ cellProb (B i) D then (cellProb (B i) D)^2 else 0)

lemma varianceCell_singleton (w : I → ℝ) (B : I → Finset P) (T : ℝ)
    (hT : 1 ≤ T) (hB : ∀ i, 2 ≤ (B i).card) (D : Finset P) (hD : D.card ≤ 1) :
    varianceCell w B T D = 0 := by
  have hd : (D.card : ℝ) ≤ T := (by exact_mod_cast hD : (D.card : ℝ) ≤ 1).trans hT
  simp [varianceCell, not_lt.mpr hd, singleton_fiber_term _ _ (hB _) hD]

lemma varianceCell_bound (w : I → ℝ) (B : I → Finset P) (T M ε τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hscale : τ * Fintype.card P ≤ T)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card P : ℝ)-1) ≤ ε)
    (hdom : ∀ x, (∑ i, w i * prob (B i) x) ≤ M * prob Finset.univ x)
    (D : Finset P) :
    varianceCell w B T D ≤ (∑ i, w i * signedCell (B i) D) +
      (2*ε*(M+1)/τ)*pairCell Finset.univ D +
      4*M*(if (D.card : ℝ) ≤ T then pairCell Finset.univ D else 0) := by
  have hmean := mean_cell_bound w B D M hdom
  have herr : 0 ≤ (2*ε*(M+1)/τ)*pairCell Finset.univ D := by
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε)
      (by linarith)) hτ.le) (pairCell_nonneg _ _)
  by_cases hD : T < (D.card : ℝ)
  · have hd2 : 2 ≤ D.card := by
      have : (1 : ℝ) < D.card := hT.trans_lt hD
      exact_mod_cast (show 1 < D.card by exact_mod_cast this)
    have hnp : 0 < (Fintype.card P : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card P by have := Finset.card_le_univ D; omega)
    have ha : τ ≤ cellProb Finset.univ D := by
      simp only [cellProb, Finset.univ_inter, Finset.card_univ]
      exact (le_div_iff₀ hnp).mpr (hscale.trans hD.le)
    have hh := family_large w B D M ε τ hw hW hM hε hτ hd2 ha hB hk hn hmean
    simp only [varianceCell, hD, reduceIte, not_le.mpr hD, mul_zero, add_zero]
    linarith
  · simp only [varianceCell, hD, reduceIte, not_lt.mp hD]
    by_cases hd2 : 2 ≤ D.card
    · have hh := family_small w B D M hw hM hd2 hB hmean
      linarith
    · have hd1 : D.card ≤ 1 := by omega
      simp [singleton_fiber_term _ _ (hB _) hd1, singleton_signedCell _ _ hd1,
        singleton_pairCell _ _ hd1]

/-- The integrated off-diagonal variance estimate before specializing the
    threshold and denominator errors to powers of n. The pair overlap may
    have infinite singleton tails; no diagonal integral is used. -/
theorem integrated_variance (C : Ω → Finset P) (μ : Measure Ω)
    (hC : Measurable C) (hq : Integrable (fun ω => pairCell Finset.univ (C ω)) μ)
    (b : ℝ) (S : P → ℝ)
    (hL : ∀ x y, x ≠ y → overlap C μ x y = b + S x + S y)
    (w : I → ℝ) (B : I → Finset P) (T M ε τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hscale : τ * Fintype.card P ≤ T)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card P : ℝ)-1) ≤ ε)
    (hdom : ∀ x, (∑ i, w i * prob (B i) x) ≤ M * prob Finset.univ x) :
    (∫ ω, varianceCell w B T (C ω) ∂μ) ≤
      (2*ε*(M+1)/τ)*(∫ ω, pairCell Finset.univ (C ω) ∂μ) +
      4*M*(∫ ω, if ((C ω).card : ℝ) ≤ T then pairCell Finset.univ (C ω) else 0 ∂μ) := by
  have hv : Integrable (fun ω => varianceCell w B T (C ω)) μ :=
    integrable_cell_function C μ hC hq _ (varianceCell_singleton w B T hT hB)
  have hs (i : I) : Integrable (fun ω => signedCell (B i) (C ω)) μ :=
    integrable_cell_function C μ hC hq _ (singleton_signedCell _)
  have hsmall : Integrable (fun ω =>
      if ((C ω).card : ℝ) ≤ T then pairCell Finset.univ (C ω) else 0) μ := by
    apply integrable_cell_function C μ hC hq
      (fun D => if (D.card : ℝ) ≤ T then pairCell Finset.univ D else 0)
    intro D hD
    simp [singleton_pairCell _ _ hD]
  have hsum : Integrable (fun ω => ∑ i, w i * signedCell (B i) (C ω)) μ :=
    integrable_finsetSum _ fun i _ => (hs i).const_mul _
  have hzero : (∫ ω, ∑ i, w i * signedCell (B i) (C ω) ∂μ) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hs i).const_mul _]
    simp only [integral_const_mul,
      integrated_cancel C μ hC hq b S hL _ (hB _), mul_zero, Finset.sum_const_zero]
  have hh := integral_mono hv
    ((hsum.add (hq.const_mul _)).add (hsmall.const_mul _))
    (fun ω => varianceCell_bound w B T M ε τ hw hW hT hM hε hτ hscale hB hk hn hdom (C ω))
  simp only [Pi.add_apply] at hh
  have h₁ := integral_add (hsum.add (hq.const_mul (2*ε*(M+1)/τ))) (hsmall.const_mul (4*M))
  have h₂ := integral_add hsum (hq.const_mul (2*ε*(M+1)/τ))
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁, h₂, hzero, zero_add, integral_const_mul, integral_const_mul] at hh
  exact hh

end Quantitative

end CellIntegral

end WeakPinned.Variance

end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/ArithmeticVariance.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ArithmeticVariance.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: direct import of the previous local module for the isolated arithmetic argument.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.Global
open Hierarchy
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable {K : Type u2} [Field K] [NumberField K]
variable (Z : P → K) (hZ : Function.Injective Z)

def cellMass (C : Finset P) : ℝ :=
  (∑ v : InfinitePlace K, Arithmetic.archWeight v * ∫ ω, (arch Z v ω).mass C ∂Grid.fullLaw) +
    (Module.finrank ℚ K : ℝ)⁻¹ * ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).mass C

lemma cellMass_nonneg (C : Finset P) : 0 ≤ cellMass Z hZ C := by
  exact add_nonneg
    (Finset.sum_nonneg (fun v _ => mul_nonneg (Arithmetic.archWeight_nonneg v)
      (integral_nonneg (fun ω => (arch Z v ω).mass_nonneg C))))
    (mul_nonneg (by positivity) (Finset.sum_nonneg (fun v _ => (finite Z hZ v).mass_nonneg C)))

lemma cellMass_singleton (C : Finset P) (hC : C.card ≤ 1) : cellMass Z hZ C = 0 := by
  simp only [cellMass, Depth.mass_singleton _ C hC, integral_zero, mul_zero, Finset.sum_const_zero, add_zero]

lemma cellMass_overlap (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    (∑ C, cellMass Z hZ C * (if x ∈ C ∧ y ∈ C then (1 : ℝ) else 0)) = L Z hZ x y hxy := by
  simp only [cellMass, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    mul_assoc, L]
  rw [← Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.mul_sum, Depth.averaged_mass_overlap (arch Z v) (arch_measurable Z hZ v)
      (arch_integrable Z hZ v) hn x y hxy]
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact (finite Z hZ v).mass_overlap hn x y hxy

end WeakPinned.Global

namespace WeakPinned.Variance
variable {P : Type u3} [Fintype P] [DecidableEq P]

/-- Finite linear model of the actual occurrence integral on expressions
    vanishing on singleton and empty cells. Multiplicities are in m. -/
def weightedIntegral (m : Finset P → ℝ) (f : Finset P → ℝ) : ℝ := ∑ C, m C * f C

def weightedOverlap (m : Finset P → ℝ) (x y : P) : ℝ :=
  weightedIntegral m (fun C => if x ∈ C ∧ y ∈ C then 1 else 0)

lemma weighted_cancel (m : Finset P → ℝ) (b : ℝ) (S : P → ℝ)
    (hL : ∀ x y, x ≠ y → weightedOverlap m x y = b+S x+S y)
    (B : Finset P) (hB : 2 ≤ B.card) : weightedIntegral m (signedCell B) = 0 := by
  have he : weightedIntegral m (signedCell B) =
      ∑ x, ∑ y, signedPair B x y * weightedOverlap m x y := by
    simp only [weightedIntegral, signedCell_eq]
    have hc (C : Finset P) : (∑ x ∈ C, ∑ y ∈ C, signedPair B x y) =
        ∑ x, ∑ y, signedPair B x y * (if x ∈ C ∧ y ∈ C then (1:ℝ) else 0) := by
      simp only [mul_ite, mul_one, mul_zero, ite_and]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [weightedOverlap, weightedIntegral, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rw [he]
  exact variance_cancel B hB _ b S hL

lemma weighted_variance {I : Type u4} [Fintype I]
    (m : Finset P → ℝ) (hm : ∀ C, 0 ≤ m C) (b : ℝ) (S : P → ℝ)
    (hL : ∀ x y, x ≠ y → weightedOverlap m x y = b+S x+S y)
    (w : I → ℝ) (B : I → Finset P) (T M ε τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hscale : τ * Fintype.card P ≤ T)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card P : ℝ)-1) ≤ ε)
    (hdom : ∀ x, (∑ i, w i * prob (B i) x) ≤ M * prob Finset.univ x) :
    weightedIntegral m (varianceCell w B T) ≤
      (2*ε*(M+1)/τ)*weightedIntegral m (pairCell Finset.univ) +
      4*M*weightedIntegral m (fun C => if (C.card : ℝ) ≤ T then pairCell Finset.univ C else 0) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun C _ =>
    mul_le_mul_of_nonneg_left
      (varianceCell_bound w B T M ε τ hw hW hT hM hε hτ hscale hB hk hn hdom C) (hm C))
  simp only [mul_add, Finset.sum_add_distrib] at hh
  have hz : (∑ C, m C * ∑ i, w i * signedCell (B i) C) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi (i : I) : (∑ C, m C * (w i * signedCell (B i) C)) = 0 := by
      calc
        _ = w i * weightedIntegral m (signedCell (B i)) := by
          simp only [weightedIntegral, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro C _
          ring
        _ = 0 := by rw [weighted_cancel m b S hL _ (hB i),mul_zero]
    simp_rw [hi]
    exact Finset.sum_const_zero
  rw [hz,zero_add] at hh
  simp only [← mul_add] at hh
  change weightedIntegral m (varianceCell w B T) ≤ _ at hh
  have he₁ : (∑ C, m C * (2*ε*(M+1)/τ * pairCell Finset.univ C)) =
      (2*ε*(M+1)/τ)*weightedIntegral m (pairCell Finset.univ) := by
    simp only [weightedIntegral, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  have he₂ : (∑ C, m C * (4*M*(if (C.card : ℝ) ≤ T then pairCell Finset.univ C else 0))) =
      4*M*weightedIntegral m (fun C => if (C.card : ℝ) ≤ T then pairCell Finset.univ C else 0) := by
    simp only [weightedIntegral, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rwa [he₁,he₂] at hh
end WeakPinned.Variance

namespace WeakPinned.Global
open Hierarchy Variance
variable {P : Type u5} [Fintype P] [DecidableEq P]
variable {K : Type u6} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

def totalMass (C : Finset P) : ℝ := cellMass Z₁ h₁ C + cellMass Z₂ h₂ C

def totalPotential (x : P) : ℝ := S Z₁ h₁ x + S Z₂ h₂ x

def baseConstant : ℝ := 2*Grid.kappa - M Z₁ h₁ - M Z₂ h₂

lemma totalMass_nonneg (C : Finset P) : 0 ≤ totalMass Z₁ Z₂ h₁ h₂ C :=
  add_nonneg (cellMass_nonneg Z₁ h₁ C) (cellMass_nonneg Z₂ h₂ C)

lemma totalPotential_nonneg (x : P) : 0 ≤ totalPotential Z₁ Z₂ h₁ h₂ x :=
  add_nonneg (S_nonneg Z₁ h₁ x) (S_nonneg Z₂ h₂ x)

lemma totalMass_overlap (hn : 2 ≤ Fintype.card P) (x y : P) (hxy : x ≠ y) :
    weightedOverlap (totalMass Z₁ Z₂ h₁ h₂) x y =
      baseConstant Z₁ Z₂ h₁ h₂ + totalPotential Z₁ Z₂ h₁ h₂ x + totalPotential Z₁ Z₂ h₁ h₂ y := by
  simp only [weightedOverlap,weightedIntegral,totalMass,add_mul,Finset.sum_add_distrib]
  rw [cellMass_overlap Z₁ h₁ hn x y hxy,cellMass_overlap Z₂ h₂ hn x y hxy,
    coordinate_overlap_identity Z₁ h₁ hn x y hxy,coordinate_overlap_identity Z₂ h₂ hn x y hxy]
  simp only [baseConstant,totalPotential]
  ring

/-- Unconditional arithmetic-hierarchy instance of the quantitative variance
    bound. The overlap identity follows from the product formula, and the
    family hypotheses are exactly finite sampling data. -/
theorem arithmetic_variance {I : Type u7} [Fintype I]
    (hnP : 2 ≤ Fintype.card P)
    (w : I → ℝ) (B : I → Finset P) (T M₀ ε τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M₀) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hscale : τ * Fintype.card P ≤ T)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card P : ℝ)-1) ≤ ε)
    (hdom : ∀ x, (∑ i, w i * prob (B i) x) ≤ M₀ * prob Finset.univ x) :
    weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (varianceCell w B T) ≤
      (2*ε*(M₀+1)/τ)*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (pairCell Finset.univ) +
      4*M₀*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂)
        (fun C => if (C.card : ℝ) ≤ T then pairCell Finset.univ C else 0) :=
  weighted_variance _ (totalMass_nonneg Z₁ Z₂ h₁ h₂) _ _
    (totalMass_overlap Z₁ Z₂ h₁ h₂ hnP) w B T M₀ ε τ hw hW hT hM hε hτ hscale hB hk hn hdom
end WeakPinned.Global

end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/SmallCells.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/SmallCells.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use the local arithmetic variance module.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable (d : Depth P)

def sourceGiant (x : P) (r : ℝ) : Prop := Fintype.card P < 2*(d.cell r x).card
instance (x : P) (r : ℝ) : Decidable (d.sourceGiant x r) := Classical.propDecidable _

omit [DecidableEq P] in
lemma sourceGiant_mono (x : P) {r t : ℝ} (htr : t ≤ r) (hr : d.sourceGiant x r) :
    d.sourceGiant x t := by
  classical
  have hc := Finset.card_le_card (d.cell_mono htr x)
  unfold sourceGiant at *
  omega

omit [DecidableEq P] in
lemma sourceGiant_iff (x : P) (r : ℝ) : d.sourceGiant x r ↔
    ∃ C : Finset P, Fintype.card P < 2*C.card ∧ ∀ y ∈ C, d.share r x y := by
  classical
  constructor
  · intro h; exact ⟨d.cell r x,h,fun y hy => (d.mem_cell r x y).mp hy⟩
  · rintro ⟨C,hc,hC⟩
    have hsub : C ⊆ d.cell r x := fun y hy => (d.mem_cell r x y).mpr (hC y hy)
    have := Finset.card_le_card hsub
    unfold sourceGiant
    omega

lemma isClosed_sourceGiant (x : P) : IsClosed {r : ℝ | d.sourceGiant x r} := by
  classical
  simp_rw [d.sourceGiant_iff, Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro C
  simp only [Set.ofPred_and]
  apply IsClosed.inter
  · by_cases h : Fintype.card P < 2*C.card <;> simp [h]
  · simp_rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    apply isClosed_iInter
    intro hy
    by_cases hxy : x = y
    · simp [share,hxy]
    · simp only [share,hxy,false_or]
      exact isClosed_le continuous_id continuous_const

def sourceM (x : P) : ℝ := sSup {r : ℝ | d.sourceGiant x r}

lemma sourceGiant_cutoff (hn : 2 ≤ Fintype.card P) (x : P) (r : ℝ) :
    d.sourceGiant x r ↔ r ≤ d.sourceM x := by
  classical
  have hlo : d.sourceGiant x (-d.radius) := by
    classical
    unfold sourceGiant
    rw [d.cell_of_low le_rfl,Finset.card_univ]
    omega
  have hle : ∀ t, d.sourceGiant x t → t ≤ d.radius := by
    classical
    intro t ht
    exact d.giants_le_radius hn ⟨d.cell t x, (d.mem_giants t _).mpr ⟨d.cell_mem_cells t x,ht⟩⟩
  have hne : Set.Nonempty {t : ℝ | d.sourceGiant x t} := ⟨-d.radius,hlo⟩
  have hbd : BddAbove {t : ℝ | d.sourceGiant x t} := ⟨d.radius, fun t ht => hle t ht⟩
  have hmem : d.sourceGiant x (d.sourceM x) := (d.isClosed_sourceGiant x).csSup_mem hne hbd
  exact ⟨fun hr => le_csSup hbd hr, fun hr => d.sourceGiant_mono x hr hmem⟩

lemma sourceM_le_M (hn : 2 ≤ Fintype.card P) (x : P) : d.sourceM x ≤ d.M := by
  classical
  apply (d.giants_cutoff hn _).mp
  exact ⟨d.cell (d.sourceM x) x, (d.mem_giants _ _).mpr
    ⟨d.cell_mem_cells _ x,(d.sourceGiant_cutoff hn x _).mpr le_rfl⟩⟩

lemma sourceGiant_mem_giant (x : P) (r : ℝ) :
    d.sourceGiant x r ↔ (d.giants r).Nonempty ∧ x ∈ d.giant r := by
  classical
  constructor
  · intro hs
    have hc : d.cell r x ∈ d.giants r := (d.mem_giants r _).mpr ⟨d.cell_mem_cells r x,hs⟩
    exact ⟨⟨_,hc⟩,by rw [d.giant_eq hc]; exact d.self_mem_cell r x⟩
  · rintro ⟨⟨G,hG⟩,hx⟩
    rw [d.giant_eq hG] at hx
    obtain ⟨hGc,hGm⟩ := (d.mem_giants r G).mp hG
    rwa [d.cell_of_mem hGc hx] at hGm

lemma outsideIndicator_source (hn : 2 ≤ Fintype.card P) (x : P) (r : ℝ) :
    d.outsideIndicator r x = if d.sourceM x < r ∧ r ≤ d.M then 1 else 0 := by
  classical
  have he : ((d.giants r).Nonempty ∧ x ∉ d.giant r) ↔ d.sourceM x < r ∧ r ≤ d.M := by
    classical
    rw [← not_le, ← d.sourceGiant_cutoff hn x r, d.sourceGiant_mem_giant,
      ← d.giants_cutoff hn r]
    tauto
  simp only [outsideIndicator,he]

lemma potential_source (hn : 2 ≤ Fintype.card P) (x : P) :
    d.potential x = d.M - d.sourceM x := by
  classical
  have he : (fun r => d.outsideIndicator r x) =
      (Set.Ioc (d.sourceM x) d.M).indicator (fun _ : ℝ => (1:ℝ)) := by
    classical
    funext r
    simp only [d.outsideIndicator_source hn, Set.indicator_apply, Set.mem_Ioc]
  rw [potential,he,integral_indicator measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le (d.sourceM_le_M hn x), intervalIntegral.integral_const]
  simp

/-- The level set is an interval of length 2H, regardless of the fiber center-level h. -/

lemma straddle_integral (hn : 2 ≤ Fintype.card P) (x : P) (h H : ℝ) (hH : 0 ≤ H) :
    (∫ r : ℝ, if d.sourceGiant x (h-r-H) ∧ ¬d.sourceGiant x (h-r+H) then (1:ℝ) else 0) = 2*H := by
  classical
  have he : (fun r : ℝ => if d.sourceGiant x (h-r-H) ∧ ¬d.sourceGiant x (h-r+H) then (1:ℝ) else 0) =
      (Set.Ico (h-H-d.sourceM x) (h+H-d.sourceM x)).indicator (fun _ => (1:ℝ)) := by
    classical
    funext r
    simp only [d.sourceGiant_cutoff hn, not_le,Set.indicator_apply,Set.mem_Ico]
    congr 1
    apply propext
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he,integral_indicator measurableSet_Ico]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : h-H-d.sourceM x ≤ h+H-d.sourceM x), intervalIntegral.integral_const]
  simp
  ring

def smallCells (y : P) (T : ℝ) : Finset (Finset P) := by
  classical
  exact Finset.univ.filter (fun C => ∃ r : ℝ, C = d.cell r y ∧ (C.card : ℝ) < T)

def smallNeighbors (y : P) (T : ℝ) : Finset P := (d.smallCells y T).biUnion id

omit [DecidableEq P] in
lemma smallCells_chain (y : P) (T : ℝ) {C E : Finset P}
    (hC : C ∈ d.smallCells y T) (hE : E ∈ d.smallCells y T) : C ⊆ E ∨ E ⊆ C := by
  classical
  obtain ⟨r,rfl,hr⟩ := (Finset.mem_filter.mp hC).2
  obtain ⟨t,rfl,ht⟩ := (Finset.mem_filter.mp hE).2
  rcases le_total t r with h | h
  · exact Or.inl (d.cell_mono h y)
  · exact Or.inr (d.cell_mono h y)

lemma smallNeighbors_card (y : P) (T : ℝ) (hT : 0 < T) :
    ((d.smallNeighbors y T).card : ℝ) < T := by
  classical
  by_cases hne : (d.smallCells y T).Nonempty
  · obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image (d.smallCells y T) Finset.card hne
    have he : d.smallNeighbors y T = C := by
      classical
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨E,hE,hx⟩ := Finset.mem_biUnion.mp hx
        change x ∈ E at hx
        rcases d.smallCells_chain y T hE hC with h | h
        · exact h hx
        · have he : C = E := Finset.eq_of_subset_of_card_le h (hmax E hE)
          simpa only [he] using hx
      · intro x hx
        exact Finset.mem_biUnion.mpr ⟨C,hC,hx⟩
    rw [he]
    obtain ⟨r,hr,ht⟩ := (Finset.mem_filter.mp hC).2
    exact ht
  · rw [smallNeighbors,Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa using hT

lemma source_mem_smallNeighbors (y x : P) (r T : ℝ)
    (hxy : y ∈ d.cell r x) (hT : ((d.cell r x).card : ℝ) < T) :
    x ∈ d.smallNeighbors y T := by
  classical
  have he := d.cell_eq_of_share ((d.mem_cell r x y).mp hxy)
  apply Finset.mem_biUnion.mpr
  refine ⟨d.cell r y, ?_, (d.mem_cell r y x).mpr (d.share_symm ((d.mem_cell r x y).mp hxy))⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,r,rfl,by rwa [← he]⟩
end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u2} [Fintype P] [DecidableEq P]
variable (d : Depth P)

lemma smallNeighbors_self (y : P) (T : ℝ) (hne : (d.smallNeighbors y T).Nonempty) :
    y ∈ d.smallNeighbors y T := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨r,rfl,hr⟩ := (Finset.mem_filter.mp hC).2
  apply Finset.mem_biUnion.mpr
  exact ⟨d.cell r y,hC,d.self_mem_cell r y⟩

lemma smallNeighbors_erase_bound (hn : 2 ≤ Fintype.card P) (y : P)
    (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ((d.smallNeighbors y (τ*Fintype.card P)).erase y).card ≤ τ*((Fintype.card P : ℝ)-1) := by
  classical
  have hn0 : 0 < (Fintype.card P : ℝ) := by exact_mod_cast (show 0 < Fintype.card P by omega)
  have hn1 : 0 ≤ (Fintype.card P : ℝ)-1 := by
    have : (2:ℝ) ≤ Fintype.card P := by exact_mod_cast hn
    linarith
  by_cases hne : (d.smallNeighbors y (τ*Fintype.card P)).Nonempty
  · have hy := d.smallNeighbors_self y _ hne
    have hc := d.smallNeighbors_card y (τ*Fintype.card P) (mul_pos hτ hn0)
    rw [Finset.card_erase_of_mem hy,Nat.cast_sub (Finset.one_le_card.mpr hne),Nat.cast_one]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.erase_empty,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg hτ.le hn1

/-- All candidate sources for each target lie in one small neighborhood,
    allowing a level-dependent fiber reparametrization. -/

lemma smallNeighbors_pair_bound (hn : 2 ≤ Fintype.card P)
    (q : P → P → ℝ) (B τ : ℝ) (hB : 0 ≤ B) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hq : ∀ x y, x ≠ y → q x y ≤ B / ((Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1)))
    (C : Finset P) :
    (∑ y ∈ C, ∑ x ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y, q x y) ≤
      B*τ*((C.card : ℝ)/Fintype.card P) := by
  classical
  have hn0 : 0 < (Fintype.card P : ℝ) := by exact_mod_cast (show 0 < Fintype.card P by omega)
  have hn1 : 0 < (Fintype.card P : ℝ)-1 := by
    have : (2:ℝ) ≤ Fintype.card P := by exact_mod_cast hn
    linarith
  have hden : 0 ≤ B / ((Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1)) :=
    div_nonneg hB (mul_pos hn0 hn1).le
  have hy (y : P) : (∑ x ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y, q x y) ≤
      B*τ/Fintype.card P := by
    classical
    calc
      _ ≤ ∑ x ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y,
          B / ((Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1)) :=
        Finset.sum_le_sum (fun x hx => hq x y (Finset.ne_of_mem_erase hx))
      _ = (((d.smallNeighbors y (τ*Fintype.card P)).erase y).card : ℝ) *
          (B / ((Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1))) := by simp
      _ ≤ (τ*((Fintype.card P : ℝ)-1)) *
          (B / ((Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1))) :=
        mul_le_mul_of_nonneg_right (d.smallNeighbors_erase_bound hn y τ hτ hτ1) hden
      _ = B*τ/Fintype.card P := by field_simp
  calc
    _ ≤ ∑ y ∈ C, B*τ/Fintype.card P := Finset.sum_le_sum (fun y _ => hy y)
    _ = _ := by simp; ring

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.SmallFiber
open MeasureTheory
variable {P : Type u3} [Fintype P] [DecidableEq P]

/-- Probability of a finite subset; the fiber weights used below will be the
    exact uniform probabilities on the original retained distance fibers. -/
def mass (p : P → ℝ) (C : Finset P) : ℝ := ∑ y ∈ C, p y

omit [Fintype P] [DecidableEq P] in
lemma mass_nonneg {p : P → ℝ} (hp : ∀ y, 0 ≤ p y) (C : Finset P) : 0 ≤ mass p C :=
  Finset.sum_nonneg (fun y _ => hp y)

omit [Fintype P] [DecidableEq P] in
lemma mass_mono {p : P → ℝ} (hp : ∀ y, 0 ≤ p y) {C D : Finset P} (h : C ⊆ D) :
    mass p C ≤ mass p D := Finset.sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hp y)

omit [DecidableEq P] in
lemma mass_le_one {p : P → ℝ} (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) (C : Finset P) :
    mass p C ≤ 1 := by rw [← h1]; exact mass_mono hp (Finset.subset_univ C)

omit [Fintype P] in
lemma mass_diff_inter (p : P → ℝ) (C D : Finset P) :
    mass p C = mass p (C \ D) + mass p (C ∩ D) := by
  classical
  symm
  have hh := Finset.sum_sdiff (f:=p) (Finset.inter_subset_left (s₁:=C) (s₂:=D))
  have he : C \ (C ∩ D) = C \ D := by ext y; simp
  rw [he] at hh
  exact hh

lemma mass_cover (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (C D : Finset P) : 1 ≤ mass p C + mass p D + mass p (C ∪ D)ᶜ := by
  classical
  rw [← h1]
  have he := Finset.sum_compl_add_sum (C ∪ D) p
  have hu := (Finset.sum_union_inter (s₁:=C) (s₂:=D) (f:=p))
  have hn := mass_nonneg hp (C ∩ D)
  unfold mass at *
  linarith

lemma small_case_one (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (C D : Finset P) (lam : ℝ) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hC : mass p C ≤ lam) :
    mass p C ≤ 2*lam*mass p D + mass p (C ∪ D)ᶜ := by
  classical
  have hc := mass_cover p hp h1 C D
  have hnC := mass_nonneg hp C
  have hnD := mass_nonneg hp D
  have hnE := mass_nonneg hp (C∪D)ᶜ
  have hp2 : mass p C ≤ 1/2 := hC.trans hlam2
  nlinarith

end WeakPinned.SmallFiber

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u4} [Fintype P] [DecidableEq P]
variable (d : Depth P)

lemma nongiant_share_overlap {r : ℝ} {x y : P} (hg : ¬ d.sourceGiant x r)
    (hy : y ∈ d.cell r x) : 1 ≤ d.pairOverlap r x y := by
  classical
  have hs := (d.mem_cell r x y).mp hy
  rw [d.pairOverlap_formula, if_pos hs]
  by_cases he : (d.giants r).Nonempty
  · have hx : x ∉ d.giant r := by
      intro hx
      exact hg ((d.sourceGiant_mem_giant x r).mpr ⟨he,hx⟩)
    have hy' : y ∉ d.giant r := by
      intro hy'
      have hgy := (d.sourceGiant_mem_giant y r).mpr ⟨he,hy'⟩
      exact hg (by simpa only [sourceGiant, d.cell_eq_of_share hs] using hgy)
    simp [giantIndicator,outsideIndicator,he,hx,hy']
  · simp [giantIndicator,outsideIndicator,he]

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.SmallFiber
open MeasureTheory Hierarchy
variable {P : Type u5} [Fintype P] [DecidableEq P]

lemma mass_as_sum (p : P → ℝ) (C : Finset P) :
    mass p C = ∑ y, if y ∈ C then p y else 0 := by
  classical
  simp [mass]

lemma mass_as_sum_off (p : P → ℝ) (x : P) (hx : p x = 0) (C : Finset P) :
    mass p C = ∑ y, if x ≠ y ∧ y ∈ C then p y else 0 := by
  classical
  rw [mass_as_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : x = y
  · subst y; simp [hx]
  · simp [hxy]

lemma nongiant_mass_bound (d : Depth P) (p : P → ℝ) (hp : ∀ y, 0 ≤ p y)
    (x : P) (r : ℝ) :
    (if ¬d.sourceGiant x r then mass p (d.cell r x) else 0) ≤
      ∑ y, p y * d.pairOverlap r x y := by
  classical
  by_cases hg : d.sourceGiant x r
  · simp only [hg,not_true_eq_false,ite_false]
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (hp y) (d.pairOverlap_bounds r x y).1)
  · simp only [hg,not_false_eq_true,ite_true]
    rw [mass_as_sum]
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : y ∈ d.cell r x
    · simp only [hy,ite_true]
      nlinarith [d.nongiant_share_overlap hg hy, hp y]
    · simpa only [hy,ite_false] using mul_nonneg (hp y) (d.pairOverlap_bounds r x y).1

lemma integral_open_interval (a b : ℝ) :
    (∫ r : ℝ, if a < r ∧ r < b then (1:ℝ) else 0) = max (b-a) 0 := by
  have he : (fun r : ℝ => if a < r ∧ r < b then (1:ℝ) else 0) =
      (Set.Ioo a b).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext r; simp [Set.indicator_apply]
  rw [he, integral_indicator measurableSet_Ioo]
  simp [integral_const,measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal']

lemma integral_closed_interval (a b : ℝ) :
    (∫ r : ℝ, if a ≤ r ∧ r ≤ b then (1:ℝ) else 0) = max (b-a) 0 := by
  have he : (fun r : ℝ => if a ≤ r ∧ r ≤ b then (1:ℝ) else 0) =
      (Set.Icc a b).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext r; simp [Set.indicator_apply]
  rw [he, integral_indicator measurableSet_Icc]
  simp [integral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal']

lemma integrable_open_interval (a b : ℝ) :
    Integrable (fun r : ℝ => if a < r ∧ r < b then (1:ℝ) else 0) := by
  have he : (fun r : ℝ => if a < r ∧ r < b then (1:ℝ) else 0) =
      (Set.Ioo a b).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext r; simp [Set.indicator_apply]
  rw [he, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

lemma integrable_closed_interval (a b : ℝ) :
    Integrable (fun r : ℝ => if a ≤ r ∧ r ≤ b then (1:ℝ) else 0) := by
  have he : (fun r : ℝ => if a ≤ r ∧ r ≤ b then (1:ℝ) else 0) =
      (Set.Icc a b).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext r; simp [Set.indicator_apply]
  rw [he, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

def minusError (d d' : Depth P) (p : P → ℝ) (x : P) (h H r : ℝ) : ℝ :=
  mass p (d.cell r x ∪ d'.cell (h-r-H) x)ᶜ

def plusError (d d' : Depth P) (p : P → ℝ) (x : P) (h H r : ℝ) : ℝ :=
  mass p (d.cell r x ∩ d'.cell (h-r+H) x)

lemma minusError_formula (d d' : Depth P) (p : P → ℝ) (x : P) (hx : p x = 0)
    (h H r : ℝ) :
    minusError d d' p x h H r = ∑ y, p y *
      (if d.value x y < r ∧ r < h-H-d'.value x y then (1:ℝ) else 0) := by
  classical
  rw [minusError,mass_as_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : x = y
  · subst y; simp [hx]
  · simp only [Finset.mem_compl,Finset.mem_union,Depth.mem_cell,Depth.share,hxy,false_or,not_or,not_le]
    have he : (d.value x y < r ∧ d'.value x y < h-r-H) ↔
        d.value x y < r ∧ r < h-H-d'.value x y := by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    simp only [he]
    split_ifs <;> simp

lemma plusError_formula (d d' : Depth P) (p : P → ℝ) (x : P) (hx : p x = 0)
    (h H r : ℝ) :
    plusError d d' p x h H r = ∑ y, p y *
      (if h+H-d'.value x y ≤ r ∧ r ≤ d.value x y then (1:ℝ) else 0) := by
  classical
  rw [plusError,mass_as_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : x = y
  · subst y; simp [hx]
  · simp only [Finset.mem_inter,Depth.mem_cell,Depth.share,hxy,false_or]
    have he : (r ≤ d.value x y ∧ h-r+H ≤ d'.value x y) ↔
        h+H-d'.value x y ≤ r ∧ r ≤ d.value x y := by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    simp only [he]
    split_ifs <;> simp

lemma minusError_integrable (d d' : Depth P) (p : P → ℝ) (x : P) (hx : p x = 0)
    (h H : ℝ) : Integrable (minusError d d' p x h H) := by
  change Integrable (fun r => minusError d d' p x h H r)
  simp_rw [minusError_formula d d' p x hx]
  exact integrable_finsetSum _ (fun y _ => (integrable_open_interval _ _).const_mul (p y))

lemma plusError_integrable (d d' : Depth P) (p : P → ℝ) (x : P) (hx : p x = 0)
    (h H : ℝ) : Integrable (plusError d d' p x h H) := by
  change Integrable (fun r => plusError d d' p x h H r)
  simp_rw [plusError_formula d d' p x hx]
  exact integrable_finsetSum _ (fun y _ => (integrable_closed_interval _ _).const_mul (p y))

lemma minusError_integral (d d' : Depth P) (p : P → ℝ) (x : P) (hx : p x = 0)
    (h H : ℝ) : (∫ r, minusError d d' p x h H r) =
      ∑ y, p y * max (h-d.value x y-d'.value x y-H) 0 := by
  simp_rw [minusError_formula d d' p x hx]
  rw [integral_finsetSum _ (fun y _ => (integrable_open_interval _ _).const_mul (p y))]
  simp_rw [integral_const_mul,integral_open_interval]
  apply Finset.sum_congr rfl
  intro y _
  congr 2; ring

lemma plusError_integral (d d' : Depth P) (p : P → ℝ) (x : P) (hx : p x = 0)
    (h H : ℝ) : (∫ r, plusError d d' p x h H r) =
      ∑ y, p y * max (d.value x y+d'.value x y-h-H) 0 := by
  simp_rw [plusError_formula d d' p x hx]
  rw [integral_finsetSum _ (fun y _ => (integrable_closed_interval _ _).const_mul (p y))]
  simp_rw [integral_const_mul,integral_closed_interval]
  apply Finset.sum_congr rfl
  intro y _
  congr 2; ring

lemma two_truncations (a H : ℝ) (hH : 0 ≤ H) :
    max (-a-H) 0 + max (a-H) 0 = max (|a|-H) 0 := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha,max_eq_right (by linarith : -a-H ≤ 0),zero_add]
  · rw [abs_of_nonpos ha,max_eq_right (by linarith : a-H ≤ 0),add_zero]

lemma errors_integral (d d' : Depth P) (p : P → ℝ) (x : P) (hx : p x = 0)
    (h H : ℝ) (hH : 0 ≤ H) :
    (∫ r, minusError d d' p x h H r + plusError d d' p x h H r) =
      ∑ y, p y * max (|d.value x y+d'.value x y-h|-H) 0 := by
  rw [integral_add (minusError_integrable d d' p x hx h H) (plusError_integrable d d' p x hx h H),
    minusError_integral d d' p x hx, plusError_integral d d' p x hx,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have he : h-d.value x y-d'.value x y-H = -(d.value x y+d'.value x y-h)-H := by ring
  rw [he,← mul_add,two_truncations _ H hH]

end WeakPinned.SmallFiber

namespace WeakPinned.SmallFiber
open MeasureTheory Hierarchy
variable {P : Type u6} [Fintype P] [DecidableEq P]

/-- Actual source cell, not a giant-complement occurrence. -/
def activeMass (d : Depth P) (p : P → ℝ) (x : P) (T lam r : ℝ) : ℝ := by
  classical
  exact if ¬d.sourceGiant x r ∧ ((d.cell r x).card : ℝ) < T ∧ mass p (d.cell r x) < lam
    then mass p (d.cell r x) else 0

def nongiantMass (d : Depth P) (p : P → ℝ) (x : P) (r : ℝ) : ℝ :=
  if ¬d.sourceGiant x r then mass p (d.cell r x) else 0

def straddle (d : Depth P) (x : P) (h H r : ℝ) : ℝ :=
  if d.sourceGiant x (h-r-H) ∧ ¬d.sourceGiant x (h-r+H) then 1 else 0

def neighborMass (d d' : Depth P) (p : P → ℝ) (x : P) (T t : ℝ) : ℝ := by
  classical
  exact ∑ y, p y * (if x ∈ (d.smallNeighbors y T).erase y then d'.outsideIndicator t y else 0)

lemma neighborMass_nonneg (d d' : Depth P) (p : P → ℝ) (hp : ∀ y, 0 ≤ p y)
    (x : P) (T t : ℝ) : 0 ≤ neighborMass d d' p x T t := by
  classical
  exact Finset.sum_nonneg (fun y _ => mul_nonneg (hp y) (by split_ifs; exact (d'.outsideIndicator_bounds t y).1; rfl))

omit [DecidableEq P] in
lemma nongiantMass_nonneg (d : Depth P) (p : P → ℝ) (hp : ∀ y, 0 ≤ p y)
    (x : P) (r : ℝ) : 0 ≤ nongiantMass d p x r := by
  unfold nongiantMass
  split_ifs <;> first | exact mass_nonneg hp _ | rfl

lemma case_three_bound (d d' : Depth P) (p : P → ℝ) (hp : ∀ y, 0 ≤ p y)
    (x : P) (hx : p x = 0) (r t T : ℝ)
    (hT : ((d.cell r x).card : ℝ) < T) (hg : d'.sourceGiant x t) :
    mass p (d.cell r x \ d'.cell t x) ≤ neighborMass d d' p x T t := by
  classical
  rw [mass_as_sum_off p x hx]
  unfold neighborMass
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : x ≠ y ∧ y ∈ d.cell r x \ d'.cell t x
  · obtain ⟨hxy,hyD⟩ := hy
    obtain ⟨hyU,hyV⟩ := Finset.mem_sdiff.mp hyD
    have hn : x ∈ (d.smallNeighbors y T).erase y :=
      Finset.mem_erase.mpr ⟨hxy, d.source_mem_smallNeighbors y x r T hyU hT⟩
    have hG : d'.cell t x ∈ d'.giants t := (d'.mem_giants t _).mpr ⟨d'.cell_mem_cells t x,hg⟩
    have he : (d'.giants t).Nonempty := ⟨_,hG⟩
    have hyo : y ∉ d'.giant t := by rwa [d'.giant_eq hG]
    simp [hxy,hyD,hn,Depth.outsideIndicator,he,hyo]
  · simp only [hy,ite_false]
    exact mul_nonneg (hp y) (by split_ifs; exact (d'.outsideIndicator_bounds t y).1; rfl)

/-- The pointwise small-fiber bound. The only independent error is the exact
    pair of intervals already evaluated. -/
lemma active_pointwise (d d' : Depth P) (p : P → ℝ) (hp : ∀ y, 0 ≤ p y)
    (h1 : ∑ y, p y = 1) (x : P) (hx : p x = 0) (h H T lam r : ℝ)
    (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2) :
    activeMass d p x T lam r ≤
      2*lam*nongiantMass d' p x (h-r-H) + lam*straddle d' x h H r +
      minusError d d' p x h H r + plusError d d' p x h H r +
      neighborMass d d' p x T (h-r+H) := by
  classical
  have hminus : 0 ≤ minusError d d' p x h H r := mass_nonneg hp _
  have hplus : 0 ≤ plusError d d' p x h H r := mass_nonneg hp _
  have hnbr := neighborMass_nonneg d d' p hp x T (h-r+H)
  have hng := nongiantMass_nonneg d' p hp x (h-r-H)
  have hstr : 0 ≤ straddle d' x h H r := by unfold straddle; split_ifs <;> norm_num
  unfold activeMass
  split_ifs with ha
  · obtain ⟨haG,haT,haP⟩ := ha
    by_cases hg : d'.sourceGiant x (h-r-H)
    · by_cases hg' : d'.sourceGiant x (h-r+H)
      · have hthree := case_three_bound d d' p hp x hx r (h-r+H) T haT hg'
        have he := mass_diff_inter p (d.cell r x) (d'.cell (h-r+H) x)
        change mass p (d.cell r x) = _ + plusError d d' p x h H r at he
        nlinarith
      · have hs : straddle d' x h H r = 1 := by simp [straddle,hg,hg']
        rw [hs]
        nlinarith
    · have hone := small_case_one p hp h1 (d.cell r x) (d'.cell (h-r-H) x) lam hlam hlam2 haP.le
      have hnge : nongiantMass d' p x (h-r-H) = mass p (d'.cell (h-r-H) x) := by
        simp [nongiantMass,hg]
      rw [hnge]
      change mass p (d.cell r x) ≤ _ + minusError d d' p x h H r at hone
      nlinarith
  · positivity

omit [DecidableEq P] in
lemma nongiantMass_measurable (d : Depth P) (p : P → ℝ) (x : P) :
    Measurable (nongiantMass d p x) := by
  classical
  let f : Finset P → ℝ := fun C => if ¬Fintype.card P < 2*C.card then mass p C else 0
  have h := (measurable_of_finite f).comp (d.measurable_cell x)
  have he : nongiantMass d p x = f ∘ (fun r => d.cell r x) := by
    funext r
    by_cases hg : Fintype.card P < 2*(d.cell r x).card
    · simp [nongiantMass,f,Depth.sourceGiant,hg]
    · simp [nongiantMass,f,Depth.sourceGiant,hg]
  rw [he]
  exact h

omit [DecidableEq P] in
lemma activeMass_measurable (d : Depth P) (p : P → ℝ) (x : P) (T lam : ℝ) :
    Measurable (activeMass d p x T lam) := by
  classical
  let f : Finset P → ℝ := fun C => if ¬Fintype.card P < 2*C.card ∧ (C.card : ℝ) < T ∧ mass p C < lam
      then mass p C else 0
  have h := (measurable_of_finite f).comp (d.measurable_cell x)
  have he : activeMass d p x T lam = f ∘ (fun r => d.cell r x) := by
    funext r
    by_cases hg : Fintype.card P < 2*(d.cell r x).card
    · simp [activeMass,f,Depth.sourceGiant,hg]
    · simp [activeMass,f,Depth.sourceGiant,hg,Nat.not_lt.mp hg]
  rw [he]
  exact h

omit [DecidableEq P] in
lemma nongiantMass_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) (x : P) (hx : p x = 0) :
    Integrable (nongiantMass d p x) := by
  classical
  apply Depth.integrable_supported_Icc (nongiantMass_measurable d p x) (a:=-d.radius) (b:=d.radius) (C:=1)
  · intro r
    rw [Real.norm_eq_abs,abs_of_nonneg (nongiantMass_nonneg d p hp x r)]
    unfold nongiantMass
    split_ifs <;> first | exact mass_le_one hp h1 _ | norm_num
  · intro r hr
    by_cases hlo : r ≤ -d.radius
    · have hG : d.sourceGiant x r := by
        unfold Depth.sourceGiant
        rw [d.cell_of_low hlo x,Finset.card_univ]
        omega
      simp [nongiantMass,hG]
    · have hhi : d.radius < r := by
        by_contra! hhi
        exact hr ⟨(not_le.mp hlo).le,hhi⟩
      simp only [nongiantMass]
      rw [d.cell_of_high hhi x]
      have he : mass p {x} = 0 := by simp [mass,hx]
      split_ifs <;> simp [he]

omit [DecidableEq P] in
lemma activeMass_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) (x : P) (hx : p x = 0)
    (T lam : ℝ) : Integrable (activeMass d p x T lam) := by
  classical
  apply (nongiantMass_integrable d hn p hp h1 x hx).mono'
    (activeMass_measurable d p x T lam).aestronglyMeasurable
  filter_upwards with r
  unfold activeMass nongiantMass
  split_ifs <;> simp_all [abs_of_nonneg (mass_nonneg hp (d.cell r x)),mass_nonneg hp]

lemma straddle_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P) (x : P) (h H : ℝ) :
    Integrable (straddle d x h H) := by
  classical
  have he : straddle d x h H =
      (Set.Ico (h-H-d.sourceM x) (h+H-d.sourceM x)).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext r
    simp only [straddle,d.sourceGiant_cutoff hn,not_le,Set.indicator_apply,Set.mem_Ico]
    congr 1
    apply propext
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [he,integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

lemma neighborMass_integrable (d d' : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (x : P) (T : ℝ) : Integrable (neighborMass d d' p x T) := by
  classical
  unfold neighborMass
  apply integrable_finsetSum
  intro y _
  apply Integrable.const_mul
  by_cases h : x ∈ (d.smallNeighbors y T).erase y
  · simpa only [h,ite_true] using d'.integrable_outsideIndicator hn y
  · simp only [h,ite_false]
    exact integrable_zero _ _ _

lemma neighborMass_integral (d d' : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (x : P) (T : ℝ) :
    (∫ r, neighborMass d d' p x T r) =
      ∑ y, p y * (if x ∈ (d.smallNeighbors y T).erase y then d'.potential y else 0) := by
  classical
  unfold neighborMass
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [integral_const_mul]
    by_cases hh : x ∈ (d.smallNeighbors y T).erase y
    · simp only [hh,ite_true,Depth.potential]
    · simp only [hh,ite_false,integral_zero]
  · intro y _
    apply Integrable.const_mul
    by_cases hh : x ∈ (d.smallNeighbors y T).erase y
    · simpa only [hh,ite_true] using d'.integrable_outsideIndicator hn y
    · simp only [hh,ite_false]; exact integrable_zero _ _ _

end WeakPinned.SmallFiber

namespace WeakPinned.SmallFiber
open MeasureTheory Hierarchy
variable {P : Type u7} [Fintype P] [DecidableEq P]

lemma pairMass_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (x : P) (hx : p x = 0) :
    Integrable (fun r => ∑ y, p y * d.pairOverlap r x y) := by
  apply integrable_finsetSum
  intro y _
  by_cases hxy : x = y
  · subst y; simp only [hx,zero_mul]; exact integrable_zero _ _ _
  · exact (d.integrable_pairOverlap hn x y hxy).const_mul _

lemma integral_nongiantMass_bound (d : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) (x : P) (hx : p x = 0) :
    (∫ r, nongiantMass d p x r) ≤ ∑ y, p y * ∫ r, d.pairOverlap r x y := by
  calc
    _ ≤ ∫ r : ℝ, ∑ y, p y * d.pairOverlap r x y :=
      integral_mono (nongiantMass_integrable d hn p hp h1 x hx) (pairMass_integrable d hn p x hx)
        (fun r => nongiant_mass_bound d p hp x r)
    _ = _ := by
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl (fun y _ => integral_const_mul (p y) _)
      · intro y _
        by_cases hxy : x = y
        · subst y; simp only [hx,zero_mul]; exact integrable_zero _ _ _
        · exact (d.integrable_pairOverlap hn x y hxy).const_mul _

/-- The local small-fiber bound for two entire realized hierarchies. This
    includes the exact signed-depth error; it will vanish at finite places
    and have an exponentially small grid mean at archimedean places. -/
lemma active_integral (d d' : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (x : P) (hx : p x = 0) (h H T lam : ℝ)
    (hH : 0 ≤ H) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2) :
    (∫ r, activeMass d p x T lam r) ≤
      2*lam*(∑ y, p y * ∫ r, d'.pairOverlap r x y) + 2*lam*H +
      (∑ y, p y * max (|d.value x y+d'.value x y-h|-H) 0) +
      ∑ y, p y * (if x ∈ (d.smallNeighbors y T).erase y then d'.potential y else 0) := by
  classical
  have hshift₁ (r : ℝ) : h-r-H = (h-H)-r := by ring
  have hshift₂ (r : ℝ) : h-r+H = (h+H)-r := by ring
  have hi₁ : Integrable (fun r => 2*lam*nongiantMass d' p x (h-r-H)) := by
    simp_rw [hshift₁]
    exact ((integrable_comp_sub_left _ (h-H)).mpr (nongiantMass_integrable d' hn p hp h1 x hx)).const_mul _
  have hi₂ : Integrable (fun r => lam*straddle d' x h H r) :=
    (straddle_integrable d' hn x h H).const_mul _
  have hi₃ := (minusError_integrable d d' p x hx h H).add (plusError_integrable d d' p x hx h H)
  have hi₄ : Integrable (fun r => neighborMass d d' p x T (h-r+H)) := by
    simp_rw [hshift₂]
    exact (integrable_comp_sub_left _ (h+H)).mpr (neighborMass_integrable d d' hn p x T)
  have hb := integral_mono (activeMass_integrable d hn p hp h1 x hx T lam)
    (((hi₁.add hi₂).add hi₃).add hi₄) (fun r => by
      have hh := active_pointwise d d' p hp h1 x hx h H T lam r hlam hlam2
      dsimp only [Pi.add_apply]
      linarith)
  simp only [Pi.add_apply] at hb
  have he₁ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
  have he₂ := integral_add (hi₁.add hi₂) hi₃
  have he₃ := integral_add hi₁ hi₂
  simp only [Pi.add_apply] at he₁ he₂ he₃
  rw [he₁,he₂,he₃] at hb
  rw [integral_const_mul,integral_const_mul] at hb
  simp_rw [hshift₁,hshift₂] at hb
  rw [integral_sub_left_eq_self,integral_sub_left_eq_self,
    neighborMass_integral d d' hn p x T,errors_integral d d' p x hx h H hH] at hb
  have hs : (∫ r, straddle d' x h H r) = 2*H := d'.straddle_integral hn x h H hH
  rw [hs] at hb
  have hng := mul_le_mul_of_nonneg_left (integral_nongiantMass_bound d' hn p hp h1 x hx)
    (show 0 ≤ 2*lam by positivity)
  linarith

/-- Exact edge law induced by fiber sampling; no independence of fiber
    labels or levels is postulated. -/
def edgeLaw {I : Type u8} [Fintype I] (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (a b : P) : ℝ :=
  ∑ i, if x i = a then w i * p i b else 0

lemma fiber_neighbor_bound {I : Type u9} [Fintype I]
    (d d' : Depth P) (hn : 2 ≤ Fintype.card P)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (B τ : ℝ) (hB : 0 ≤ B) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ i, w i * ∑ y, p i y *
      (if x i ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y then d'.potential y else 0)) ≤
      B*τ/Fintype.card P * ∑ y, d'.potential y := by
  classical
  have hn0 : 0 < (Fintype.card P:ℝ) := by exact_mod_cast (show 0 < Fintype.card P by omega)
  have hn1 : 0 < (Fintype.card P:ℝ)-1 := by
    have : (2:ℝ) ≤ Fintype.card P := by exact_mod_cast hn
    linarith
  have hid (y : P) :
      (∑ i, w i * (p i y * (if x i ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y then d'.potential y else 0))) =
      (∑ a ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y, edgeLaw w p x a y) * d'.potential y := by
    rw [Finset.sum_mul]
    simp only [edgeLaw,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    have he : (∑ a ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y,
        if x i = a then w i*p i y else 0) =
        if x i ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y then w i*p i y else 0 := by
      simp [eq_comm]
    rw [he]
    split_ifs <;> ring
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hid]
  have hb (y : P) : (∑ a ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y, edgeLaw w p x a y) ≤ B*τ/Fintype.card P := by
    calc
      _ ≤ ((d.smallNeighbors y (τ*Fintype.card P)).erase y).card *
          (B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) := by
        calc
          _ ≤ ∑ a ∈ (d.smallNeighbors y (τ*Fintype.card P)).erase y,
              B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1)) :=
            Finset.sum_le_sum (fun a ha => hdom a y (Finset.ne_of_mem_erase ha))
          _ = _ := by simp
      _ ≤ (τ*((Fintype.card P:ℝ)-1)) * (B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :=
        mul_le_mul_of_nonneg_right (d.smallNeighbors_erase_bound hn y τ hτ hτ1) (by positivity)
      _ = _ := by field_simp
  exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hb y) (d'.potential_nonneg y))

end WeakPinned.SmallFiber

end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/FiberOverlap.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/FiberOverlap.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.SmallFiber
open MeasureTheory Hierarchy Variance
variable {P : Type u1} {I : Type u2} [Fintype P] [DecidableEq P] [Fintype I]

def slice (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (lam : ℝ) (C : Finset P) : ℝ :=
  ∑ i, w i * (if x i ∈ C ∧ mass (p i) C < lam then mass (p i) C else 0)

def edgeCell (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (C : Finset P) : ℝ :=
  ∑ a ∈ C, ∑ b ∈ C, edgeLaw w p x a b

omit [Fintype P] in
lemma edgeCell_formula (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (C : Finset P) :
    edgeCell w p x C = ∑ i, w i * (if x i ∈ C then mass (p i) C else 0) := by
  classical
  unfold edgeCell edgeLaw
  calc
    _ = ∑ a ∈ C, ∑ i, ∑ b ∈ C, if x i = a then w i * p i b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ i, ∑ a ∈ C, ∑ b ∈ C, if x i = a then w i * p i b else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he (a : P) : (∑ b ∈ C, if x i = a then w i*p i b else 0) =
          if x i = a then w i*mass (p i) C else 0 := by
        by_cases h : x i = a <;> simp [h,mass,Finset.mul_sum]
      simp_rw [he]
      by_cases h : x i ∈ C <;> simp [h,eq_comm]

omit [Fintype P] in
lemma slice_nonneg (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i y, 0 ≤ p i y) (lam : ℝ) (C : Finset P) :
    0 ≤ slice w p x lam C := by
  classical
  unfold slice
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by split_ifs; exact mass_nonneg (hp i) _; rfl))

omit [Fintype P] in
lemma slice_le_edgeCell (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i y, 0 ≤ p i y) (lam : ℝ) (C : Finset P) :
    slice w p x lam C ≤ edgeCell w p x C := by
  rw [edgeCell_formula]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  split_ifs <;> simp_all [mass_nonneg (hp i)]

omit [Fintype P] in
lemma slice_le_lam (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (lam : ℝ) (hlam : 0 ≤ lam) (C : Finset P) :
    slice w p x lam C ≤ lam := by
  calc
    _ ≤ ∑ i, w i * lam := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      split_ifs with h
      · exact h.2.le
      · exact hlam
    _ = _ := by rw [← Finset.sum_mul,hW,one_mul]

omit [Fintype P] in
lemma edgeLaw_diag (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hx : ∀ i, p i (x i) = 0) (a : P) : edgeLaw w p x a a = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : x i = a
  · rw [if_pos h,← h,hx i,mul_zero]
  · simp [h]

lemma edgeCell_dom (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hx : ∀ i, p i (x i) = 0) (B : ℝ)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1)))
    (C : Finset P) : edgeCell w p x C ≤ B*pairCell Finset.univ C := by
  classical
  simp only [pairCell,Finset.mul_sum,edgeCell]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases hab : a = b
  · subst b; simp [edgeLaw_diag w p x hx,pairProb_diag]
  · simpa [pairProb,hab,div_eq_mul_inv] using hdom a b hab

omit [Fintype P] in
lemma slice_singleton (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hx : ∀ i, p i (x i) = 0) (lam : ℝ) (C : Finset P) (hC : C.card ≤ 1) :
    slice w p x lam C = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x i ∈ C
  · have he : C = {x i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun y hy => (Finset.card_le_one.mp hC y hy (x i) hi)⟩
    simp [he,mass,hx]
  · simp [hi]

lemma large_slice_bound (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hn : 2 ≤ Fintype.card P)
    (lam τ : ℝ) (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (C : Finset P)
    (hC : τ*(Fintype.card P:ℝ) ≤ C.card) :
    slice w p x lam C ≤ (2*lam/τ^2)*pairCell Finset.univ C := by
  have hn0 : 0 < (Fintype.card P:ℝ) := by exact_mod_cast (show 0 < Fintype.card P by omega)
  have hm : 2 ≤ C.card := by exact_mod_cast hτn.trans hC
  have hcomp := (uniform_pair_comparison C hm).1
  have ha : τ ≤ cellProb Finset.univ C := by
    simpa [cellProb] using (le_div_iff₀ hn0).mpr hC
  have hτsq : τ^2 ≤ (cellProb Finset.univ C)^2 := sq_le_sq₀ hτ.le (hτ.le.trans ha) |>.mpr ha
  have hlow : τ^2 ≤ 2*pairCell Finset.univ C := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlow hlam
  have he : lam ≤ (2*lam/τ^2)*pairCell Finset.univ C := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hτ)).mpr
    nlinarith
  exact (slice_le_lam w p x hw hW lam hlam C).trans he

lemma small_slice_bound (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i y, 0 ≤ p i y) (hx : ∀ i, p i (x i) = 0)
    (B τ lam : ℝ) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1)))
    (C : Finset P) (hC : (C.card:ℝ) < τ*Fintype.card P) :
    slice w p x lam C ≤ B*τ*cellProb Finset.univ C := by
  by_cases hm : 2 ≤ C.card
  · have hn : 0 < (Fintype.card P:ℝ) := by exact_mod_cast (show 0 < Fintype.card P from lt_of_lt_of_le (by omega) (Finset.card_le_univ C))
    have ha : cellProb Finset.univ C ≤ τ := by
      simpa [cellProb] using (div_le_iff₀ hn).mpr hC.le
    have ha0 : 0 ≤ cellProb (Finset.univ : Finset P) C := cellProb_nonneg _ _
    calc
      _ ≤ B*pairCell Finset.univ C := (slice_le_edgeCell w p x hw hp lam C).trans (edgeCell_dom w p x hx B hdom C)
      _ ≤ B*(cellProb Finset.univ C)^2 := mul_le_mul_of_nonneg_left (uniform_pair_comparison C hm).2 hB
      _ ≤ B*τ*cellProb Finset.univ C := by nlinarith [mul_nonneg hB (mul_nonneg ha0 (sub_nonneg.mpr ha))]
  · rw [slice_singleton w p x hx lam C (by omega)]
    exact mul_nonneg (mul_nonneg hB hτ) (cellProb_nonneg _ _)

end WeakPinned.SmallFiber

namespace WeakPinned.Hierarchy.Depth
variable {P : Type u3} [Fintype P] [DecidableEq P]
variable (d : Depth P)
lemma sum_source_cell (f : Finset P → ℝ) (r : ℝ) (x : P) :
    (∑ C ∈ d.cells r, if x ∈ C then f C else 0) = f (d.cell r x) := by
  classical
  have he : ∀ C ∈ d.cells r, (if x ∈ C then f C else 0) =
      if C = d.cell r x then f (d.cell r x) else 0 := by
    intro C hC
    by_cases hx : x ∈ C
    · rw [d.cell_of_mem hC hx]; simp [d.share_refl]
    · have hn : C ≠ d.cell r x := by intro h; apply hx; rw [h]; exact d.self_mem_cell r x
      simp [hx,hn]
  rw [Finset.sum_congr rfl he]
  simp [d.cell_mem_cells r x]

lemma sumCells_split (f : Finset P → ℝ) (r : ℝ) :
    d.sumCells f r =
      (∑ C ∈ d.cells r, if ¬Fintype.card P < 2*C.card then f C else 0) +
      ∑ C ∈ d.giants r, f Cᶜ := by
  classical
  simp only [sumCells,transformed,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,Function.comp_def]
  change (∑ C ∈ (d.cells r).filter (fun C => ¬Fintype.card P < 2*C.card), f C) + _ = _
  rw [Finset.sum_filter]
  rfl

lemma sum_complement_prob (r : ℝ) :
    (∑ C ∈ d.giants r, Variance.cellProb Finset.univ Cᶜ) =
      (∑ y, d.outsideIndicator r y)/(Fintype.card P:ℝ) := by
  classical
  by_cases hg : (d.giants r).Nonempty
  · obtain ⟨G,hG⟩ := hg
    have hs : d.giants r = {G} := Finset.ext fun C => by
      simp only [Finset.mem_singleton]
      exact ⟨fun hC => d.giants_unique hC hG,fun h => h ▸ hG⟩
    have hne : (d.giants r).Nonempty := ⟨G,hG⟩
    have hi (y : P) : d.outsideIndicator r y = if y ∈ Gᶜ then 1 else 0 := by
      simp [outsideIndicator,hne,d.giant_eq hG]
    simp_rw [hi]
    rw [Finset.sum_ite_mem]
    simp only [Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
    simp [hs,Variance.cellProb]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hg,outsideIndicator]
end WeakPinned.Hierarchy.Depth

namespace WeakPinned.SmallFiber
open MeasureTheory Hierarchy Variance
variable {P : Type u4} {I : Type u5} [Fintype P] [DecidableEq P] [Fintype I]

lemma nongiant_small_slice (d : Depth P) (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (T lam r : ℝ) :
    (∑ C ∈ d.cells r, if ¬Fintype.card P < 2*C.card ∧ (C.card:ℝ) < T then slice w p x lam C else 0) =
      ∑ i, w i * activeMass d (p i) (x i) T lam r := by
  classical
  have he (C : Finset P) :
      (if ¬Fintype.card P < 2*C.card ∧ (C.card:ℝ) < T then slice w p x lam C else 0) =
      ∑ i, w i * (if x i ∈ C then
        (if ¬Fintype.card P < 2*C.card ∧ (C.card:ℝ) < T ∧ mass (p i) C < lam then mass (p i) C else 0) else 0) := by
    by_cases h : ¬Fintype.card P < 2*C.card ∧ (C.card:ℝ) < T
    · simp only [h,slice]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hx : x i ∈ C <;> simp [hx]
    · simp only [h,ite_false]
      symm
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hx hh
      · exact False.elim (h ⟨hh.1,hh.2.1⟩)
      · exact mul_zero _
      · exact mul_zero _
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,d.sum_source_cell]
  congr 1
  unfold activeMass Depth.sourceGiant
  split_ifs <;> rfl

lemma pointwise_split (d : Depth P) (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hp : ∀ i y, 0 ≤ p i y)
    (hx : ∀ i, p i (x i) = 0) (hn : 2 ≤ Fintype.card P)
    (B τ lam r : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (hτn : 2 ≤ τ*(Fintype.card P:ℝ))
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    d.sumCells (slice w p x lam) r ≤
      (2*lam/τ^2)*d.sumCells (pairCell Finset.univ) r +
      B*τ/(Fintype.card P:ℝ)*(∑ y, d.outsideIndicator r y) +
      ∑ i, w i*activeMass d (p i) (x i) (τ*Fintype.card P) lam r := by
  classical
  have hcoef : 0 ≤ 2*lam/τ^2 := by positivity
  have hnng : ∀ C : Finset P, 0 ≤ (2*lam/τ^2)*pairCell Finset.univ C :=
    fun C => mul_nonneg hcoef (pairCell_nonneg _ _)
  have hactual :
      (∑ C ∈ d.cells r, if ¬Fintype.card P < 2*C.card then slice w p x lam C else 0) ≤
      (2*lam/τ^2)*(∑ C ∈ d.cells r, if ¬Fintype.card P < 2*C.card then pairCell Finset.univ C else 0) +
      ∑ i, w i*activeMass d (p i) (x i) (τ*Fintype.card P) lam r := by
    rw [←nongiant_small_slice,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro C _
    by_cases hg : ¬Fintype.card P < 2*C.card
    · by_cases hc : (C.card:ℝ) < τ*Fintype.card P
      · simp only [hg,hc,not_false_eq_true,true_and,ite_true]
        linarith [hnng C]
      · simp only [hg,hc,not_false_eq_true,true_and,ite_true,ite_false,add_zero]
        exact large_slice_bound w p x hw hW hn lam τ hlam hτ hτn C (le_of_not_gt hc)
    · simp [hg]
  have hgiant : (∑ C ∈ d.giants r, slice w p x lam Cᶜ) ≤
      (2*lam/τ^2)*(∑ C ∈ d.giants r, pairCell Finset.univ Cᶜ) +
      B*τ*(∑ C ∈ d.giants r, cellProb Finset.univ Cᶜ) := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro C _
    by_cases hc : (Cᶜ.card:ℝ) < τ*Fintype.card P
    · exact (small_slice_bound w p x hw hp hx B τ lam hB hτ.le hdom Cᶜ hc).trans (le_add_of_nonneg_left (hnng Cᶜ))
    · exact (large_slice_bound w p x hw hW hn lam τ hlam hτ hτn Cᶜ (le_of_not_gt hc)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB hτ.le) (cellProb_nonneg _ _)))
  rw [d.sum_complement_prob] at hgiant
  rw [d.sumCells_split,d.sumCells_split]
  have he : B*τ*((∑ y, d.outsideIndicator r y)/(Fintype.card P:ℝ)) =
      B*τ/(Fintype.card P:ℝ)*(∑ y, d.outsideIndicator r y) := by ring
  rw [he] at hgiant
  linarith

end WeakPinned.SmallFiber

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u6} [Fintype P] [DecidableEq P]
variable (d : Depth P)
lemma integrable_sumCells (hn : 2 ≤ Fintype.card P) (f : Finset P → ℝ)
    (hf : ∀ C, C.card ≤ 1 → f C = 0) : Integrable (d.sumCells f) := by
  change Integrable (fun r => d.sumCells f r)
  simp_rw [d.sumCells_count]
  apply integrable_finsetSum
  intro C _
  by_cases hC : 2 ≤ C.card
  · exact (d.integrable_count hn C hC).mul_const _
  · simp only [hf C (by omega),mul_zero]
    exact integrable_zero _ _ _
end WeakPinned.Hierarchy.Depth

namespace WeakPinned.SmallFiber
open MeasureTheory Hierarchy Variance
variable {P : Type u7} {I : Type u8} [Fintype P] [DecidableEq P] [Fintype I]

lemma integral_split (d : Depth P) (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y = 1) (hx : ∀ i, p i (x i) = 0) (hn : 2 ≤ Fintype.card P)
    (B τ lam : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (hτn : 2 ≤ τ*(Fintype.card P:ℝ))
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ C, d.mass C * slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, d.mass C*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*(∑ y, d.potential y) +
      ∑ i, w i*(∫ r, activeMass d (p i) (x i) (τ*Fintype.card P) lam r) := by
  classical
  have hi₁ := (d.integrable_sumCells hn (pairCell Finset.univ) (singleton_pairCell _)).const_mul (2*lam/τ^2)
  have hi₂ := (integrable_finsetSum (s:=Finset.univ) (fun y _ => d.integrable_outsideIndicator hn y)).const_mul (B*τ/Fintype.card P)
  have hi₃ := integrable_finsetSum (s:=Finset.univ) (fun i _ =>
    (activeMass_integrable d hn (p i) (hp i) (hp1 i) (x i) (hx i) (τ*Fintype.card P) lam).const_mul (w i))
  have hb := integral_mono (d.integrable_sumCells hn _ (slice_singleton w p x hx lam))
    ((hi₁.add hi₂).add hi₃) (fun r => pointwise_split d w p x hw hW hp hx hn B τ lam r hB hlam hτ hτn hdom)
  have ha := integral_add (hi₁.add hi₂) hi₃
  have hb' := integral_add hi₁ hi₂
  simp only [Pi.add_apply] at hb ha hb'
  rw [ha,hb',integral_const_mul,integral_const_mul,
    d.integral_sumCells hn _ (singleton_pairCell _),
    d.integral_sumCells hn _ (slice_singleton w p x hx lam),
    integral_finsetSum _ (fun y _ => d.integrable_outsideIndicator hn y),
    integral_finsetSum _ (fun i _ =>
      (activeMass_integrable d hn (p i) (hp i) (hp1 i) (x i) (hx i) (τ*Fintype.card P) lam).const_mul (w i))] at hb
  simpa only [integral_const_mul,Depth.potential] using hb

lemma local_small_fiber (d d' : Depth P) (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y = 1) (hx : ∀ i, p i (x i) = 0) (hn : 2 ≤ Fintype.card P)
    (h : I → ℝ) (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ C, d.mass C * slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, d.mass C*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, d.potential y)+(∑ y, d'.potential y)) +
      2*lam*(∑ i, w i*∑ y, p i y*∫ r, d'.pairOverlap r (x i) y) + 2*lam*H +
      ∑ i, w i*∑ y, p i y*max (|d.value (x i) y+d'.value (x i) y-h i|-H) 0 := by
  have hb := integral_split d w p x hw hW hp hp1 hx hn B τ lam hB hlam hτ hτn hdom
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    (active_integral d d' hn (p i) (hp i) (hp1 i) (x i) (hx i) (h i) H (τ*Fintype.card P) lam hH hlam hlam2) (hw i))
  have hnbr := fiber_neighbor_bound d d' hn w p x B τ hB hτ hτ1 hdom
  simp only [mul_add,Finset.sum_add_distrib] at ha
  have hc : (∑ i, w i*(2*lam*H)) = 2*lam*H := by rw [←Finset.sum_mul,hW,one_mul]
  have hi : (∑ i, w i*(2*lam*(∑ y, p i y*∫ r, d'.pairOverlap r (x i) y))) =
      2*lam*(∑ i, w i*(∑ y, p i y*∫ r, d'.pairOverlap r (x i) y)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hc,hi] at ha
  linarith

end WeakPinned.SmallFiber

namespace WeakPinned.SmallFiber
open MeasureTheory Hierarchy Variance
variable {P : Type u9} {I : Type u10} [Fintype P] [DecidableEq P] [Fintype I]

lemma pair_integral_edgeCell (d : Depth P) (hn : 2 ≤ Fintype.card P)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (hx : ∀ i, p i (x i) = 0) :
    (∑ i, w i*∑ y, p i y * ∫ r, d.pairOverlap r (x i) y) =
      ∑ C, d.mass C * edgeCell w p x C := by
  classical
  have hpair (i : I) (y : P) :
      p i y * (∫ r, d.pairOverlap r (x i) y) =
      ∑ C, d.mass C * (if x i ∈ C ∧ y ∈ C then p i y else 0) := by
    by_cases hxy : x i = y
    · subst y; simp [hx]
    · have h := d.mass_overlap hn (x i) y hxy
      dsimp [Depth.overlapLength] at h
      rw [← h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      split_ifs <;> ring
  simp_rw [hpair,Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  rw [edgeCell_formula,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ C
  · simp only [hi,true_and,ite_true,mass_as_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  · simp [hi]

lemma local_small_fiber_reduced (d d' : Depth P) (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y = 1) (hx : ∀ i, p i (x i) = 0) (hn : 2 ≤ Fintype.card P)
    (h : I → ℝ) (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ C, d.mass C * slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, d.mass C*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, d.potential y)+(∑ y, d'.potential y)) +
      2*lam*B*(∑ C, d'.mass C*pairCell Finset.univ C) + 2*lam*H +
      ∑ i, w i*∑ y, p i y*max (|d.value (x i) y+d'.value (x i) y-h i|-H) 0 := by
  have hb := local_small_fiber d d' w p x hw hW hp hp1 hx hn h B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  rw [pair_integral_edgeCell d' hn w p x hx] at hb
  have hd : (∑ C, d'.mass C*edgeCell w p x C) ≤ B*∑ C, d'.mass C*pairCell Finset.univ C := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro C _
    calc
      _ ≤ d'.mass C*(B*pairCell Finset.univ C) := mul_le_mul_of_nonneg_left (edgeCell_dom w p x hx B hdom C) (d'.mass_nonneg C)
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*lam by positivity)
  nlinarith
end WeakPinned.SmallFiber

end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/GlobalOverlap.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/GlobalOverlap.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.Grid
open MeasureTheory

lemma truncated_error_integrable {z w : ℂ} (hne : z ≠ w) (t : ℝ) :
    Integrable (fun ω => max (|error ω z w|-t) 0) fullLaw :=
  (((error_integrable_full hne).abs.sub (integrable_const t)).sup (integrable_zero _ _ _))

lemma truncated_error_mean {z w : ℂ} (hne : z ≠ w) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, max (|error ω z w|-t) 0 ∂fullLaw) ≤ 4*Real.exp (-t) := by
  have hm : Measurable (fun ω => max (|error ω z w|-t) 0) :=
    ((measurable_error hne).abs.sub_const t).max measurable_const
  have hn (ω : FullSample) : 0 ≤ max (|error ω z w|-t) 0 := le_max_right _ _
  have hi := truncated_error_integrable hne t
  have he : IntegrableOn (fun u : ℝ => (4*Real.exp (-t))*Real.exp (-u)) (Set.Ioi 0) volume := by
    simpa only [neg_one_mul, IntegrableOn] using
      (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).const_mul (4*Real.exp (-t))
  have hb : (∫⁻ ω, ENNReal.ofReal (max (|error ω z w|-t) 0) ∂fullLaw) ≤
      ENNReal.ofReal (4*Real.exp (-t)) := by
    rw [lintegral_eq_lintegral_meas_lt fullLaw
      (Filter.Eventually.of_forall hn) hm.aemeasurable]
    calc
      _ ≤ ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal ((4*Real.exp (-t))*Real.exp (-u)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        have hs : {ω : FullSample | u < max (|error ω z w|-t) 0} =
            {ω : FullSample | u+t < |error ω z w|} := by
          ext ω
          simp only [Set.mem_ofPred_eq,lt_max_iff]
          constructor
          · rintro (h | h) <;> linarith
          · intro h; exact Or.inl (by linarith)
        rw [hs, ← ENNReal.ofReal_toReal (measure_ne_top fullLaw _)]
        have hh := abs_error_tail_full hne (add_nonneg hu.le ht)
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ 4*Real.exp (-(u+t)) := hh
          _ = _ := by rw [neg_add,Real.exp_add]; ring
      _ = ENNReal.ofReal (4*Real.exp (-t)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal he (by filter_upwards with u; positivity)]
        congr 1
        rw [integral_const_mul]
        have hz := integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) (0:ℝ)
        simp only [neg_one_mul,mul_zero,Real.exp_zero,neg_div_neg_eq,div_one] at hz
        rw [hz,mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

lemma truncated_sum_bound (a b H : ℝ) :
    max (|a+b|-H) 0 ≤ 2*max (|a|-H/2) 0 + 2*max (|b|-H/2) 0 := by
  apply max_le
  · have ht := abs_add_le a b
    have h₁ := le_max_left (|a|-H/2) 0
    have h₂ := le_max_left (|b|-H/2) 0
    have h₃ := le_max_right (|a|-H/2) 0
    have h₄ := le_max_right (|b|-H/2) 0
    linarith
  · positivity

lemma paired_error_mean {z₁ w₁ z₂ w₂ : ℂ} (h₁ : z₁ ≠ w₁) (h₂ : z₂ ≠ w₂)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫ ω, max (|error ω z₁ w₁ + error ω z₂ w₂|-H) 0 ∂fullLaw) ≤
      16*Real.exp (-H/2) := by
  have hi : Integrable (fun ω => max (|error ω z₁ w₁ + error ω z₂ w₂|-H) 0) fullLaw := by
    exact Integrable.sup (((error_integrable_full h₁).add (error_integrable_full h₂)).abs.sub
      (integrable_const H)) (integrable_zero _ _ _)
  have hia := truncated_error_integrable h₁ (H/2)
  have hib := truncated_error_integrable h₂ (H/2)
  have hh := integral_mono hi ((hia.const_mul 2).add (hib.const_mul 2))
    (fun ω => truncated_sum_bound (error ω z₁ w₁) (error ω z₂ w₂) H)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hia.const_mul 2) (hib.const_mul 2)] at hh
  simp only [integral_const_mul] at hh
  have hta := truncated_error_mean h₁ (div_nonneg hH (by norm_num : (0:ℝ)≤2))
  have htb := truncated_error_mean h₂ (div_nonneg hH (by norm_num : (0:ℝ)≤2))
  rw [neg_div'] at hta htb
  linarith

end WeakPinned.Grid

namespace WeakPinned.Global
open Hierarchy Variance SmallFiber
variable {P : Type u1} {I : Type u2} [Fintype P] [DecidableEq P] [Fintype I]
variable {K : Type u3} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
include h₁ h₂

lemma arch_fiber_defect (v : InfinitePlace K) (a b : P) (hab : a ≠ b) (t : K)
    (ht : (Z₁ a-Z₁ b)*(Z₂ a-Z₂ b)=t) :
    (fun ω => (arch Z₁ v ω).value a b+(arch Z₂ v ω).value a b+Real.log (v t)) =ᵐ[Grid.fullLaw]
      (fun ω => Grid.error ω (v.embedding (Z₁ a)) (v.embedding (Z₁ b))+
        Grid.error ω (v.embedding (Z₂ a)) (v.embedding (Z₂ b))) := by
  have he := Arithmetic.raw_fiber_identity v.val (Z₁ a-Z₁ b) (Z₂ a-Z₂ b)
    (sub_ne_zero.mpr (h₁.ne hab)) (sub_ne_zero.mpr (h₂.ne hab))
  rw [ht] at he
  change -Real.log (v (Z₁ a-Z₁ b)) + -Real.log (v (Z₂ a-Z₂ b)) = -Real.log (v t) at he
  filter_upwards [arch_value_ae Z₁ h₁ v hab,arch_value_ae Z₂ h₂ v hab] with ω hA hB
  rw [hA,hB]
  simp only [Grid.error,← map_sub,InfinitePlace.norm_embedding_eq]
  linarith

lemma arch_defect_mean (v : InfinitePlace K) (a b : P) (hab : a ≠ b) (t : K)
    (ht : (Z₁ a-Z₁ b)*(Z₂ a-Z₂ b)=t) (H : ℝ) (hH : 0 ≤ H) :
    (∫ ω, max (|(arch Z₁ v ω).value a b+(arch Z₂ v ω).value a b+Real.log (v t)|-H) 0 ∂Grid.fullLaw) ≤
      16*Real.exp (-H/2) := by
  have he := arch_fiber_defect Z₁ Z₂ h₁ h₂ v a b hab t ht
  have he' : (fun ω => max (|(arch Z₁ v ω).value a b+(arch Z₂ v ω).value a b+Real.log (v t)|-H) 0) =ᵐ[Grid.fullLaw]
      (fun ω => max (|Grid.error ω (v.embedding (Z₁ a)) (v.embedding (Z₁ b))+
        Grid.error ω (v.embedding (Z₂ a)) (v.embedding (Z₂ b))|-H) 0) := by
    filter_upwards [he] with ω hh
    rw [hh]
  rw [integral_congr_ae he']
  exact Grid.paired_error_mean (embedding_ne Z₁ h₁ v hab) (embedding_ne Z₂ h₂ v hab) hH

lemma arch_weighted_defect (v : InfinitePlace K) (w : I → ℝ) (p : I → P → ℝ)
    (x : I → P) (t : I → K) (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1)
    (hp : ∀ i y, 0 ≤ p i y) (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (H : ℝ) (hH : 0 ≤ H) :
    (∫ ω, ∑ i, w i*∑ y, p i y*max (|(arch Z₁ v ω).value (x i) y+
      (arch Z₂ v ω).value (x i) y+Real.log (v (t i))|-H) 0 ∂Grid.fullLaw) ≤ 16*Real.exp (-H/2) := by
  have hi (i : I) (y : P) : Integrable (fun ω => max (|(arch Z₁ v ω).value (x i) y+
      (arch Z₂ v ω).value (x i) y+Real.log (v (t i))|-H) 0) Grid.fullLaw :=
    ((((arch_integrable Z₁ h₁ v _ _).add (arch_integrable Z₂ h₂ v _ _)).add (integrable_const _)).abs.sub
      (integrable_const H)).sup (integrable_zero _ _ _)
  rw [integral_finsetSum _ (fun i _ => (integrable_finsetSum (s:=Finset.univ)
    (fun y _ => (hi i y).const_mul _)).const_mul _)]
  simp_rw [integral_const_mul,integral_finsetSum _ (fun y _ => (hi _ y).const_mul _),integral_const_mul]
  calc
    _ ≤ ∑ i, w i * ∑ y, p i y*(16*Real.exp (-H/2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : p i y=0
      · simp [hy]
      · have hxy : x i ≠ y := by intro he; rw [← he,hx i] at hy; exact hy rfl
        exact mul_le_mul_of_nonneg_left (arch_defect_mean Z₁ Z₂ h₁ h₂ v _ _ hxy _ (ht i y hy) H hH) (hp i y)
    _ = _ := by simp only [← Finset.sum_mul,hp1,one_mul,hW]

lemma arch_small_fiber (hn : 2 ≤ Fintype.card P) (v : InfinitePlace K)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ C, (∫ ω, (arch Z₁ v ω).mass C ∂Grid.fullLaw)*slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (∫ ω, (arch Z₁ v ω).mass C ∂Grid.fullLaw)*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, ∫ ω, (arch Z₁ v ω).potential y ∂Grid.fullLaw)+
        (∑ y, ∫ ω, (arch Z₂ v ω).potential y ∂Grid.fullLaw)) +
      2*lam*B*(∑ C, (∫ ω, (arch Z₂ v ω).mass C ∂Grid.fullLaw)*pairCell Finset.univ C) + 2*lam*H +
      16*Real.exp (-H/2) := by
  have hiM₁ (C : Finset P) := Depth.integrable_mass_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn C
  have hiM₂ (C : Finset P) := Depth.integrable_mass_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn C
  have hiS₁ (y : P) := Depth.integrable_potential_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn y
  have hiS₂ (y : P) := Depth.integrable_potential_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn y
  have hiE (i : I) (y : P) : Integrable (fun ω => max (|(arch Z₁ v ω).value (x i) y+
      (arch Z₂ v ω).value (x i) y+Real.log (v (t i))|-H) 0) Grid.fullLaw := by
    have hd := ((arch_integrable Z₁ h₁ v (x i) y).add (arch_integrable Z₂ h₂ v (x i) y)).add
      (integrable_const (Real.log (v (t i))))
    exact (hd.abs.sub (integrable_const H)).sup (integrable_zero _ _ _)
  have hA := (integrable_finsetSum (s:=Finset.univ) (fun C _ => (hiM₁ C).mul_const (pairCell Finset.univ C))).const_mul (2*lam/τ^2)
  have hS := ((integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₁ y)).add
    (integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₂ y))).const_mul (B*τ/Fintype.card P)
  have hA' := (integrable_finsetSum (s:=Finset.univ) (fun C _ => (hiM₂ C).mul_const (pairCell Finset.univ C))).const_mul (2*lam*B)
  have hE := integrable_finsetSum (s:=Finset.univ) (fun i _ =>
    (integrable_finsetSum (s:=Finset.univ) (fun y _ => (hiE i y).const_mul (p i y))).const_mul (w i))
  have hb := integral_mono (integrable_finsetSum (s:=Finset.univ) (fun C _ => (hiM₁ C).mul_const (slice w p x lam C)))
    ((((hA.add hS).add hA').add (integrable_const (2*lam*H))).add hE)
    (fun ω => by
      simpa only [Pi.add_apply,sub_neg_eq_add] using
        (local_small_fiber_reduced (arch Z₁ v ω) (arch Z₂ v ω) w p x hw hW hp hp1 hx hn
          (fun i => -Real.log (v (t i))) B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom))
  have hI₁ := integral_add (((hA.add hS).add hA').add (integrable_const (2*lam*H))) hE
  have hI₂ := integral_add ((hA.add hS).add hA') (integrable_const (2*lam*H))
  have hI₃ := integral_add (hA.add hS) hA'
  have hI₄ := integral_add hA hS
  have hI₅ := integral_add (integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₁ y))
    (integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₂ y))
  simp only [Pi.add_apply] at hb hI₁ hI₂ hI₃ hI₄ hI₅
  rw [hI₁,hI₂,hI₃,hI₄] at hb
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul] at hb
  rw [hI₅] at hb
  rw [integral_finsetSum _ (fun C _ => (hiM₁ C).mul_const (slice w p x lam C)),
    integral_finsetSum _ (fun C _ => (hiM₁ C).mul_const (pairCell Finset.univ C)),
    integral_finsetSum _ (fun C _ => (hiM₂ C).mul_const (pairCell Finset.univ C)),
    integral_finsetSum _ (fun y _ => hiS₁ y),integral_finsetSum _ (fun y _ => hiS₂ y)] at hb
  simp only [integral_mul_const] at hb
  have he := arch_weighted_defect Z₁ Z₂ h₁ h₂ v w p x t hw hW hp hp1 hx ht H hH
  linarith

lemma finite_small_fiber (hn : 2 ≤ Fintype.card P) (v : FinitePlace K)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ))
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ C, (finite Z₁ h₁ v).mass C*slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (finite Z₁ h₁ v).mass C*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, (finite Z₁ h₁ v).potential y)+(∑ y, (finite Z₂ h₂ v).potential y)) +
      2*lam*B*(∑ C, (finite Z₂ h₂ v).mass C*pairCell Finset.univ C) := by
  have hb := local_small_fiber_reduced (finite Z₁ h₁ v) (finite Z₂ h₂ v) w p x hw hW hp hp1 hx hn
    (fun i => -Real.log (v (t i))) B τ lam 0 hB hlam hlam2 hτ hτ1 hτn (le_refl _) hdom
  have he (i : I) (y : P) : p i y * max (|(finite Z₁ h₁ v).value (x i) y+
      (finite Z₂ h₂ v).value (x i) y- -Real.log (v (t i))|-0) 0=0 := by
    by_cases hy : p i y=0
    · simp [hy]
    · have hxy : x i ≠ y := by intro he; rw [← he,hx i] at hy; exact hy rfl
      have hh := Arithmetic.raw_fiber_identity v.val (Z₁ (x i)-Z₁ y) (Z₂ (x i)-Z₂ y)
        (sub_ne_zero.mpr (h₁.ne hxy)) (sub_ne_zero.mpr (h₂.ne hxy))
      change -Real.log (v (Z₁ (x i)-Z₁ y)) + -Real.log (v (Z₂ (x i)-Z₂ y)) =
        -Real.log (v ((Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y))) at hh
      rw [ht i y hy] at hh
      simp only [finite,hxy,reduceIte,hh,sub_self,abs_zero,max_self,mul_zero]
  simpa only [he,Finset.sum_const_zero,mul_zero,add_zero] using hb

omit h₁ h₂ in
lemma finite_zero_outside {Z : P → K} (hZ : Function.Injective Z) (v : FinitePlace K)
    (hv : v ∉ badPlaces Z hZ) : ∀ a b, (finite Z hZ v).value a b=0 := by
  intro a b
  by_cases hab : a=b
  · simp [finite,hab]
  · have hunit : v (Z a-Z b)=1 := by
      by_contra h
      exact hv ((badPlaces_mem Z hZ v).mpr ⟨a,b,hab,h⟩)
    simp [finite,hab,hunit]

omit h₁ h₂ in
lemma finite_mass_zero {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (v : FinitePlace K) (hv : v ∉ badPlaces Z hZ) (C : Finset P) : (finite Z hZ v).mass C=0 := by
  have hz := (finite Z hZ v).zero_values hn (finite_zero_outside hZ v hv)
  by_cases hC : C.card ≤ 1
  · exact (finite Z hZ v).mass_singleton C hC
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1<C.card)
    have hl := (finite Z hZ v).mass_le_overlap hn C a b hab ha hb
    rw [hz.2.2 a b hab] at hl
    exact le_antisymm hl ((finite Z hZ v).mass_nonneg C)

omit h₁ h₂ in
lemma sum_finite_mass {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) (C : Finset P) :
    (∑ v ∈ V, (finite Z hZ v).mass C) = ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).mass C := by
  symm
  exact Finset.sum_subset hV (fun v _ hv => finite_mass_zero hZ hn v hv C)

omit h₁ h₂ in
lemma sum_finite_potential {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) (a : P) :
    (∑ v ∈ V, (finite Z hZ v).potential a) = ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).potential a := by
  symm
  exact Finset.sum_subset hV (fun v _ hv =>
    ((finite Z hZ v).zero_values hn (finite_zero_outside hZ v hv)).2.1 a)

omit h₁ h₂ in
def placeAverage (V : Finset (FinitePlace K)) (A : InfinitePlace K → ℝ) (F : FinitePlace K → ℝ) : ℝ :=
  (∑ v, Arithmetic.archWeight v * A v) + (Module.finrank ℚ K:ℝ)⁻¹ * ∑ v ∈ V, F v

omit h₁ h₂ in
lemma placeAverage_mono (V : Finset (FinitePlace K)) {A A' : InfinitePlace K → ℝ} {F F' : FinitePlace K → ℝ}
    (hA : ∀ v, A v ≤ A' v) (hF : ∀ v ∈ V, F v ≤ F' v) : placeAverage V A F ≤ placeAverage V A' F' := by
  apply add_le_add
  · exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hA v) (Arithmetic.archWeight_nonneg v))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF) (by positivity)

omit h₁ h₂ in
lemma placeAverage_add (V : Finset (FinitePlace K)) (A A' : InfinitePlace K → ℝ) (F F' : FinitePlace K → ℝ) :
    placeAverage V (fun v => A v+A' v) (fun v => F v+F' v) = placeAverage V A F + placeAverage V A' F' := by
  simp only [placeAverage,mul_add,Finset.sum_add_distrib]
  ring

omit h₁ h₂ in
lemma placeAverage_mul (V : Finset (FinitePlace K)) (a : ℝ) (A : InfinitePlace K → ℝ) (F : FinitePlace K → ℝ) :
    placeAverage V (fun v => a*A v) (fun v => a*F v) = a*placeAverage V A F := by
  simp only [placeAverage,Finset.mul_sum,mul_add]
  congr 1
  · exact Finset.sum_congr rfl (fun v _ => by ring)
  · exact Finset.sum_congr rfl (fun v _ => by ring)

omit h₁ h₂ in
lemma placeAverage_arch_const (V : Finset (FinitePlace K)) (a : ℝ) :
    placeAverage V (fun _ => a) (fun _ => 0) = a := by
  simp only [placeAverage,Finset.sum_const_zero,mul_zero,add_zero,← Finset.sum_mul,Arithmetic.sum_archWeight,one_mul]

omit h₁ h₂ in
lemma cellIntegral_placeAverage {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) (f : Finset P → ℝ) :
    weightedIntegral (cellMass Z hZ) f = placeAverage V
      (fun v => ∑ C, (∫ ω, (arch Z v ω).mass C ∂Grid.fullLaw)*f C)
      (fun v => ∑ C, (finite Z hZ v).mass C*f C) := by
  simp only [weightedIntegral,cellMass,placeAverage,add_mul,Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_congr rfl (fun C _ => by ring)
  · rw [Finset.sum_comm (s:=V)]
    simp_rw [← Finset.sum_mul, sum_finite_mass hZ hn V hV,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun C _ => by rw [← Finset.mul_sum]; ring)

omit h₁ h₂ in
lemma potentialIntegral_placeAverage {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) :
    (∑ y, S Z hZ y) = placeAverage V
      (fun v => ∑ y, ∫ ω, (arch Z v ω).potential y ∂Grid.fullLaw)
      (fun v => ∑ y, (finite Z hZ v).potential y) := by
  simp only [S,placeAverage,Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm (s:=V)]
    simp_rw [sum_finite_potential hZ hn V hV,Finset.mul_sum]

lemma arithmetic_small_fiber_one (hn : 2 ≤ Fintype.card P)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    weightedIntegral (cellMass Z₁ h₁) (slice w p x lam) ≤
      (2*lam/τ^2)*weightedIntegral (cellMass Z₁ h₁) (pairCell Finset.univ) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, S Z₁ h₁ y)+(∑ y, S Z₂ h₂ y)) +
      2*lam*B*weightedIntegral (cellMass Z₂ h₂) (pairCell Finset.univ) + 2*lam*H +
      16*Real.exp (-H/2) := by
  classical
  let V := badPlaces Z₁ h₁ ∪ badPlaces Z₂ h₂
  have hV₁ : badPlaces Z₁ h₁ ⊆ V := Finset.subset_union_left
  have hV₂ : badPlaces Z₂ h₂ ⊆ V := Finset.subset_union_right
  have hf (v : FinitePlace K) : (∑ C, (finite Z₁ h₁ v).mass C*slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (finite Z₁ h₁ v).mass C*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, (finite Z₁ h₁ v).potential y)+(∑ y, (finite Z₂ h₂ v).potential y)) +
      2*lam*B*(∑ C, (finite Z₂ h₂ v).mass C*pairCell Finset.univ C) + 0 + 0 := by
    simpa only [add_zero] using finite_small_fiber Z₁ Z₂ h₁ h₂ hn v w p x t hw hW hp hp1 hx ht B τ lam hB hlam hlam2 hτ hτ1 hτn hdom
  have hb := placeAverage_mono V
    (fun v => arch_small_fiber Z₁ Z₂ h₁ h₂ hn v w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom)
    (fun v _ => hf v)
  simp only [placeAverage_add,placeAverage_mul,placeAverage_arch_const] at hb
  rw [← cellIntegral_placeAverage h₁ hn V hV₁,← cellIntegral_placeAverage h₁ hn V hV₁,
    ← cellIntegral_placeAverage h₂ hn V hV₂,← potentialIntegral_placeAverage h₁ hn V hV₁,
    ← potentialIntegral_placeAverage h₂ hn V hV₂] at hb
  exact hb

/-- The global small-fiber estimate, uniformly over number fields, places and configurations. -/

lemma arithmetic_small_fiber (hn : 2 ≤ Fintype.card P)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (slice w p x lam) ≤
      (2*lam/τ^2+2*lam*B)*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (pairCell Finset.univ) +
      2*B*τ/(Fintype.card P:ℝ)*(∑ y, totalPotential Z₁ Z₂ h₁ h₂ y) + 4*lam*H +
      32*Real.exp (-H/2) := by
  have hA := arithmetic_small_fiber_one Z₁ Z₂ h₁ h₂ hn w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  have ht' : ∀ i y, p i y ≠ 0 → (Z₂ (x i)-Z₂ y)*(Z₁ (x i)-Z₁ y)=t i := by
    intro i y hy
    rw [mul_comm]
    exact ht i y hy
  have hB' := arithmetic_small_fiber_one Z₂ Z₁ h₂ h₁ hn w p x t hw hW hp hp1 hx ht' B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  simp only [weightedIntegral,totalMass,totalPotential,add_mul,Finset.sum_add_distrib] at hA hB' ⊢
  linear_combination hA+hB'

end WeakPinned.Global

noncomputable section
open Filter
open scoped Topology

end
end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/Walk.lean
section

/-! A reversible walk written using its symmetric joint law. -/
open Finset
namespace Erdos1087
noncomputable section

variable {V : Type*} [Fintype V]

def dens (S : Finset V) : ℝ := (#S : ℝ) / Fintype.card V

def box (p : V → V → ℝ) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, p x y

def row (p : V → V → ℝ) (x : V) := ∑ y, p x y

theorem dens_nonneg (S : Finset V) : 0 ≤ dens S := by unfold dens; positivity

theorem dens_le_one (S : Finset V) : dens S ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h|h
  · simp [dens,h]
  exact (div_le_one (show (0:ℝ) < Fintype.card V by exact_mod_cast h)).mpr
    (by exact_mod_cast card_le_univ S)

variable [DecidableEq V]

lemma dens_union_le (S T : Finset V) : dens (S ∪ T) ≤ dens S + dens T := by
  unfold dens
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le S T) (by positivity)

lemma dens_compl [Nonempty V] (S : Finset V) : dens Sᶜ = 1 - dens S := by
  unfold dens
  rw [card_compl, Nat.cast_sub (card_le_univ _), sub_div,
    div_self (by exact_mod_cast (Fintype.card_pos (α:=V)).ne')]

/-- Symmetric joint distribution. The constants absorb normalization losses. -/
structure Walk (V : Type*) [Fintype V] [DecidableEq V] (d M : ℝ) where
  joint : V → V → ℝ
  nonneg : ∀ x y, 0 ≤ joint x y
  symm : ∀ x y, joint x y = joint y x
  total : ∑ x, row joint x = 1
  lower : ∀ x, 1 / (Fintype.card V : ℝ) ≤ M * row joint x
  upper : ∀ x, row joint x ≤ M / Fintype.card V
  sparse : ∀ S, box joint S S ≤ M * dens S ^ (1 + d)
  expansion : ∀ S, dens S * (1 - dens S) ≤ M * box joint S Sᶜ
  dpos : 0 < d
  dsmall : d ≤ 1
  Mbig : 1 ≤ M

end
end Erdos1087

end

-- Adapted from Erdos1087/WalkBasic.lean
section

open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)

abbrev π := row G.joint

def step (f : V → ℝ) (x : V) : ℝ :=
  (∑ y, G.joint x y * f y) / G.π x

def move (k : ℕ) (f : V → ℝ) := G.step^[k] f

def dot (f g : V → ℝ) : ℝ := ∑ x, G.π x * (f x * g x)

def norm₁ (f : V → ℝ) := ∑ x, G.π x * |f x|

def form (g f : V → ℝ) := ∑ x, ∑ y, G.joint x y * g x * (f x - f y)

include G in
lemma pos : 0 < M := zero_lt_one.trans_le G.Mbig

lemma π_nonneg (x : V) : 0 ≤ G.π x := sum_nonneg fun y _ => G.nonneg x y

lemma π_pos (x : V) : 0 < G.π x := by
  let _ : Nonempty V := ⟨x⟩
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hm := G.pos
  by_contra! h
  have : 1 / (Fintype.card V : ℝ) ≤ 0 :=
    (G.lower x).trans (mul_nonpos_of_nonneg_of_nonpos hm.le h)
  exact (not_le.mpr (by positivity)) this

lemma π_sum : ∑ x, G.π x = 1 := G.total

lemma π_upper (S : Finset V) : ∑ x ∈ S, G.π x ≤ M * dens S := by
  calc
    _ ≤ ∑ _ ∈ S, M / (Fintype.card V : ℝ) := sum_le_sum fun x _ => G.upper x
    _ = _ := by rw [sum_const,nsmul_eq_mul,dens]; ring

lemma π_lower (S : Finset V) : dens S ≤ M * ∑ x ∈ S, G.π x := by
  rw [mul_sum]
  have h := sum_le_sum (s := S) (fun x _ => G.lower x)
  simpa only [sum_const,nsmul_eq_mul,mul_one_div,dens] using h

lemma col (x : V) : ∑ y, G.joint y x = G.π x :=
  sum_congr rfl fun y _ => G.symm y x

lemma step_mul (f : V → ℝ) (x : V) :
    G.π x * G.step f x = ∑ y, G.joint x y * f y :=
  mul_div_cancel₀ _ (G.π_pos x).ne'

lemma norm₁_nonneg (f : V → ℝ) : 0 ≤ G.norm₁ f :=
  sum_nonneg fun x _ => mul_nonneg (G.π_nonneg x) (abs_nonneg _)

lemma step_abs (f : V → ℝ) (x : V) :
    G.π x * |G.step f x| ≤ ∑ y, G.joint x y * |f y| := by
  rw [← abs_of_nonneg (G.π_nonneg x),← abs_mul,G.step_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_of_nonneg (G.nonneg x y)]

lemma step_contract (f : V → ℝ) : G.norm₁ (G.step f) ≤ G.norm₁ f := by
  unfold norm₁
  refine le_trans (sum_le_sum (fun x _ => G.step_abs f x)) ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun y _ => by rw [← sum_mul,G.col])

lemma step_max {B : ℝ} {f : V → ℝ} (hf : ∀ x, |f x| ≤ B) (x : V) :
    |G.step f x| ≤ B := by
  apply le_of_mul_le_mul_left _ (G.π_pos x)
  exact (G.step_abs f x).trans (by
    rw [show G.π x = ∑ y, G.joint x y from rfl,sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (G.nonneg _ _))

lemma adjoint_step (f g : V → ℝ) : G.dot (G.step f) g = G.dot f (G.step g) := by
  unfold dot
  simp only [← mul_assoc, step_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_right_comm, G.step_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [G.symm x y]
  ring

@[simp] lemma move_zero (f : V → ℝ) : G.move 0 f = f := rfl

lemma move_succ (k : ℕ) (f : V → ℝ) :
    G.move (k+1) f = G.step (G.move k f) := Function.iterate_succ_apply' _ _ _

lemma move_add (j k : ℕ) (f : V → ℝ) :
    G.move (j+k) f = G.move j (G.move k f) := Function.iterate_add_apply _ _ _ _

lemma move_contract (k : ℕ) (f : V → ℝ) : G.norm₁ (G.move k f) ≤ G.norm₁ f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [G.move_succ]
    exact (G.step_contract _).trans ih

lemma move_max (k : ℕ) {B : ℝ} {f : V → ℝ} (hf : ∀ x, |f x| ≤ B) :
    ∀ x, |G.move k f x| ≤ B := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [G.move_succ]
    exact G.step_max ih

lemma adjoint (k : ℕ) (f g : V → ℝ) :
    G.dot (G.move k f) g = G.dot f (G.move k g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [G.move_succ, G.adjoint_step, ih]
    rfl

lemma double (k : ℕ) (f : V → ℝ) :
    G.dot f (G.move (2*k) f) = ∑ x, G.π x * (G.move k f x)^2 := by
  rw [two_mul, G.move_add, ← G.adjoint]
  simp only [dot,sq]

lemma move_linear {I : Type*} (C : Finset I) (a : I → ℝ) (f : I → V → ℝ)
    (k : ℕ) (x : V) :
    G.move k (fun y => ∑ i ∈ C, a i * f i y) x =
      ∑ i ∈ C, a i * G.move k (f i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [G.move_succ,step,ih, mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_div_assoc, mul_sum]
    exact congrArg (· / G.π x) (sum_congr rfl (fun y _ => by ring))

end
end Erdos1087.Walk

end

-- Adapted from Erdos1087/Coarea.lean
section

/-! A finite coarea argument for the L¹ inequality. No eigenvectors
or interpolation are needed to turn uniform cut tests into mixing. -/
open Finset
namespace Erdos1087
noncomputable section

theorem weighted_cauchy {I : Type*} (S : Finset I) (w f g : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * (f i * g i)) ^ 2 ≤
      (∑ i ∈ S, w i * (f i)^2) * (∑ i ∈ S, w i * (g i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i) * f i)
    (fun i => Real.sqrt (w i) * g i)
  have he (a b : I → ℝ) :
      (∑ i ∈ S, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i)) =
      ∑ i ∈ S, w i * (a i * b i) :=
    sum_congr rfl fun i hi => by rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw i hi)]
  simp only [sq] at h ⊢
  rwa [he f g, he f f, he g g] at h

theorem weighted_square {I : Type*} (S : Finset I) (w f : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤ (∑ i ∈ S, w i) * (∑ i ∈ S, w i * (f i)^2) := by
  simpa only [one_mul,one_pow,mul_one] using weighted_cauchy S w (fun _ => 1) f hw

variable {V : Type*} [Fintype V]

def variation (p : V → V → ℝ) (f : V → ℝ) := ∑ x, ∑ y, p x y * |f x - f y|

variable [DecidableEq V]

lemma variation_layer (p : V → V → ℝ) (f g : V → ℝ) (S : Finset V) (h : ℝ)
    (he : ∀ x y, |f x - f y| =
      |g x - g y| + h * ((if x ∈ S ∧ y ∈ Sᶜ then 1 else 0) +
        (if x ∈ Sᶜ ∧ y ∈ S then 1 else 0))) :
    variation p f = variation p g + h * (box p S Sᶜ + box p Sᶜ S) := by
  have hs (A B : Finset V) :
      (∑ x, ∑ y, p x y * (h * if x ∈ A ∧ y ∈ B then 1 else 0)) = h * box p A B := by
    simp only [← sum_mul,ite_and,mul_ite,mul_zero,mul_one,
      sum_ite_irrel,sum_const_zero,sum_ite_mem,univ_inter,box]
    rw [mul_comm]
  simp only [variation,he,mul_add,sum_add_distrib,hs]

theorem variation_compare [Nonempty V] {p q : V → V → ℝ} {K : ℝ}
    (hc : ∀ S, box p S Sᶜ ≤ K * box q S Sᶜ) (f : V → ℝ) :
    variation p f ≤ K * variation q f := by
  suffices H : ∀ A : Finset ℝ, ∀ g : V → ℝ, (∀ x, g x ∈ A) → variation p g ≤ K * variation q g from
    H (univ.image f) f (fun _ => mem_image_of_mem _ (mem_univ _))
  intro A
  induction A using Finset.induction_on_max with
  | empty =>
    intro g hg
    exact False.elim (notMem_empty _ (hg (Classical.arbitrary V)))
  | insert a A hlt ih =>
    intro g hg
    rcases eq_empty_or_nonempty A with ha | ha
    · have hconst : ∀ x, g x = a := by simpa [ha] using hg
      simp [variation,hconst]
    let b := A.max' ha
    let S := univ.filter fun x => g x = a
    let u := fun x => min (g x) b
    have hb : b < a := hlt b (max'_mem A ha)
    have hx (x : V) : g x = a ∨ (g x ∈ A ∧ g x ≤ b) := by
      rcases mem_insert.mp (hg x) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h,le_max' A _ h⟩
    have hu : ∀ x, u x ∈ A := by
      intro x
      rcases hx x with h | ⟨h,h'⟩
      · simpa only [u,h,min_eq_right hb.le] using (show b ∈ A from max'_mem _ _)
      · simpa only [u,min_eq_left h'] using h
    have he : ∀ x y, |g x - g y| =
        |u x - u y| + (a-b) * ((if x ∈ S ∧ y ∈ Sᶜ then 1 else 0) +
          (if x ∈ Sᶜ ∧ y ∈ S then 1 else 0)) := by
      intro x y
      simp only [S,u,mem_compl,mem_filter,mem_univ,true_and]
      rcases hx x with h | ⟨_,h⟩ <;> rcases hx y with k | ⟨_,k⟩
      · simp [h,k]
      · simp [h, (k.trans_lt hb).ne,min_eq_right hb.le,min_eq_left k,
          abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonneg (sub_nonneg.mpr (k.trans hb.le))]
      · simp [k, (h.trans_lt hb).ne,min_eq_right hb.le,min_eq_left h,
          abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h.trans hb.le))]
      · simp [min_eq_left h,min_eq_left k,(h.trans_lt hb).ne,(k.trans_lt hb).ne]
    have hr := hc Sᶜ
    rw [compl_compl] at hr
    rw [variation_layer p g u S _ he, variation_layer q g u S _ he]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add (hc S) hr) (sub_nonneg.mpr hb.le)
    linarith [ih u hu]

end
end Erdos1087

end

-- Adapted from Erdos1087/WalkEnergy.lean
section

open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)

lemma independent_cuts [Nonempty V] (C : Finset V) :
    box (fun x y => G.π x * G.π y) C Cᶜ ≤ M^3 * box G.joint C Cᶜ := by
  have hm := G.pos
  have he : box (fun x y => G.π x * G.π y) C Cᶜ =
      (∑ x ∈ C, G.π x) * ∑ y ∈ Cᶜ, G.π y := by simp only [box, ← mul_sum, ← sum_mul]
  rw [he]
  calc
    _ ≤ M * dens C * (M * dens Cᶜ) := mul_le_mul (G.π_upper C) (G.π_upper _)
      (sum_nonneg (fun x _ => G.π_nonneg x)) (mul_nonneg hm.le (dens_nonneg _))
    _ = M^2 * (dens C * (1 - dens C)) := by rw [dens_compl]; ring
    _ ≤ M^2 * (M * box G.joint C Cᶜ) := mul_le_mul_of_nonneg_left (G.expansion C) (by positivity)
    _ = _ := by ring

theorem norm₁_le_variation [Nonempty V] {f : V → ℝ} (h : ∑ x, G.π x * f x = 0) :
    G.norm₁ f ≤ M^3 * variation G.joint f := by
  refine le_trans ?_ (variation_compare G.independent_cuts f)
  refine sum_le_sum fun x _ => ?_
  have hh : (∑ y, G.π y * (f x - f y)) = f x := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, G.π_sum,h,one_mul,sub_zero]
  have heq : |f x| ≤ ∑ y, G.π y * |f x - f y| := by
    refine le_trans (le_of_eq (congrArg abs hh.symm)) ((abs_sum_le_sum_abs _ _).trans ?_)
    exact le_of_eq (sum_congr rfl fun y _ => by rw [abs_mul,abs_of_nonneg (G.π_nonneg y)])
  simpa only [mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left heq (G.π_nonneg x)

theorem variation_square (f : V → ℝ) : variation G.joint f ^ 2 ≤ 2 * G.form f f := by
  have hs := weighted_square (univ ×ˢ univ : Finset (V × V))
    (fun p => G.joint p.1 p.2) (fun p => |f p.1 - f p.2|) (fun p _ => G.nonneg _ _)
  have ht : ∑ x, ∑ y, G.joint x y = 1 := G.total
  simp only [sum_product, ht, one_mul,sq_abs] at hs
  refine le_trans hs ?_
  have hswap : G.form f f =
      ∑ x, ∑ y, G.joint x y * f y * (f y - f x) := by
    unfold form
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.symm y x]
  rw [two_mul,hswap]
  conv_rhs =>
    lhs
    rw [← hswap,form]
  simp only [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)

theorem norm₁_square [Nonempty V] {f : V → ℝ} (h : ∑ x, G.π x * f x = 0) :
    G.norm₁ f ^ 2 ≤ M^6 * (2 * G.form f f) := by
  have hM := G.pos
  have h1 := pow_le_pow_left₀ (G.norm₁_nonneg f) (G.norm₁_le_variation h) 2
  rw [mul_pow, ← pow_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (G.variation_square f) (by positivity))

end
end Erdos1087.Walk

end

-- Adapted from Erdos1087/Spreading.lean
section

/-! Polynomial spreading from the rectangle bound. The sizes of successive
superlevel sets obey a superlinear recurrence, uniformly over the starting test. -/
open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)

def above (f : V → ℝ) (u : ℝ) := univ.filter fun x => u ≤ |f x|

lemma above_bound (f : V → ℝ) (u : ℝ) (hu : 0 ≤ u) :
    u * dens (above f u) ≤ M * G.norm₁ f := by
  have hm := G.pos
  let S := above f u
  calc
    _ ≤ u * (M * ∑ x ∈ S, G.π x) := mul_le_mul_of_nonneg_left (G.π_lower S) hu
    _ = M * ∑ x ∈ S, G.π x * u := by rw [← sum_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      refine le_trans (sum_le_sum (g := fun x => G.π x * |f x|) ?_) ?_
      · exact fun x hx => mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (G.π_nonneg x)
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => mul_nonneg (G.π_nonneg x) (abs_nonneg _)

lemma above_row {B a u : ℝ} {f : V → ℝ} (hb : ∀ y, |f y| ≤ B)
    (ha : 0 ≤ a) {x : V} (hx : x ∈ above (G.step f) (a+u)) :
    u * G.π x ≤ B * ∑ y ∈ above f a, G.joint x y := by
  have h : G.π x * (a+u) ≤ G.π x * a + B * ∑ y ∈ above f a, G.joint x y := by
    refine le_trans (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (G.π_nonneg x))
      ((G.step_abs f x).trans ?_)
    rw [show G.π x = ∑ y, G.joint x y from rfl,sum_mul, above,sum_filter,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hy := G.nonneg x y
    split
    · linarith [mul_le_mul_of_nonneg_left (hb y) hy, mul_nonneg hy ha]
    · rename_i h
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hy]
  linarith

lemma box_bound (S T : Finset V) :
    box G.joint S T ≤ 4 * M * (max (dens S) (dens T)) ^ (1+d) := by
  let a := max (dens S) (dens T)
  have h0 : 0 ≤ a := le_trans (dens_nonneg S) (le_max_left _ _)
  have hu : dens (S ∪ T) ≤ 2*a :=
    (dens_union_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have hh : box G.joint S T ≤ box G.joint (S ∪ T) (S ∪ T) := by
    unfold box
    refine le_trans (sum_le_sum (g := fun x => ∑ y ∈ S ∪ T, G.joint x y) ?_) ?_
    · exact fun x _ => sum_le_sum_of_subset_of_nonneg subset_union_right fun y _ _ => G.nonneg x y
    · exact sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ =>
        sum_nonneg fun y _ => G.nonneg x y
  have hm := G.pos
  have hd := G.dpos
  refine (hh.trans (G.sparse _)).trans ?_
  calc
    _ ≤ M * (2*a)^(1+d) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dens_nonneg _) hu (by positivity)) hm.le
    _ = M * ((2:ℝ)^(1+d) * a^(1+d)) := by rw [Real.mul_rpow (by norm_num) h0]
    _ ≤ M * (4 * a^(1+d)) := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show 1+d ≤ (2:ℝ) by linarith [G.dsmall])
      norm_num at h
      gcongr
    _ = _ := by unfold a; ring

lemma above_step {B a u : ℝ} {f : V → ℝ} (hb : ∀ y, |f y| ≤ B) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hu : 0 < u) :
    u * dens (above (G.step f) (a+u)) ≤
    4*M^2*B * (max (dens (above (G.step f) (a+u))) (dens (above f a))) ^ (1+d) := by
  let S := above (G.step f) (a+u)
  let T := above f a
  have hm := G.pos
  calc
    _ ≤ u * (M * ∑ x ∈ S, G.π x) := mul_le_mul_of_nonneg_left (G.π_lower S) hu.le
    _ = M * ∑ x ∈ S, u * G.π x := by rw [← mul_sum,mul_left_comm]
    _ ≤ M * ∑ x ∈ S, B * ∑ y ∈ T, G.joint x y :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ hx => G.above_row hb ha hx) hm.le
    _ = M * B * box G.joint S T := by rw [← mul_sum,box, mul_assoc]
    _ ≤ M * B * (4*M * (max (dens S) (dens T)) ^ (1+d)) :=
      mul_le_mul_of_nonneg_left (G.box_bound S T) (by positivity)
    _ = _ := by unfold S T; ring

lemma tail_recurrence {u a b z D : ℝ} (hu : 0 < u) (hd : 0 < d) (hD : 0 < D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haz : a ≤ z) (hbz : b ≤ z) (hz : z ≤ 1)
    (he : D * z^(d/2) < u)
    (h : u*b ≤ D * (max b a)^(1+d)) :
    b ≤ a^(1+d/2) := by
  have h0 : 0 ≤ max b a := hb.trans (le_max_left _ _)
  have h' : D * (max b a)^(d/2) < u :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h0 (max_le hbz haz) (by positivity)) hD.le) he
  rw [show (1:ℝ) + d = d/2 + (1+d/2) by ring,
    Real.rpow_add_of_nonneg h0 (by positivity) (by positivity),← mul_assoc] at h
  have hm : b ≤ (max b a)^(1+d/2) :=
    le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right h'.le (by positivity))) hu
  rcases le_total b a with hba | hab
  · rw [max_eq_right hba] at hm
    exact hm
  rw [max_eq_left hab] at h hm h'
  have hb' : b^(1+d/2) ≤ b := by
    calc
      _ ≤ b^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge_of_imp hb (hbz.trans hz)
        (by linarith) (by intros; linarith)
      _ = b := Real.rpow_one _
  rcases hb.eq_or_lt with heq | hpos
  · rw [← heq]
    positivity
  exact False.elim ((not_lt.mpr h) ((mul_lt_mul_of_pos_right h' (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left hb' hu.le)))

theorem spreading {B u z : ℝ} (hB : 0 < B) (hu : 0 < u)
    (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    {f : V → ℝ} (hf : ∀ y, |f y| ≤ B) (h1 : M * G.norm₁ f ≤ u*z) (k : ℕ) :
    dens (above (G.move k f) ((k+1 : ℝ)*u)) ≤ z ^ ((1+d/2)^k) := by
  have hM := G.pos
  let a (i : ℕ) := dens (above (G.move i f) ((i+1 : ℝ)*u))
  have haz (i : ℕ) : a i ≤ z := by
    have hle : u ≤ (i+1 : ℝ)*u := le_mul_of_one_le_left hu.le (by simp)
    apply le_of_mul_le_mul_left _ hu
    exact (mul_le_mul_of_nonneg_right hle (dens_nonneg _)).trans
      ((G.above_bound _ _ (hu.le.trans hle)).trans
        ((mul_le_mul_of_nonneg_left (G.move_contract i f) hM.le).trans h1))
  change a k ≤ _
  induction k with
  | zero => simpa using haz 0
  | succ k ih =>
    have hstep : u*a (k+1) ≤ 4*M^2*B*(max (a (k+1)) (a k))^(1+d) := by
      unfold a
      rw [G.move_succ,Nat.cast_add,Nat.cast_one,add_mul (_+1),one_mul]
      exact G.above_step (G.move_max k hf) hB.le (by positivity) hu
    have hd := G.dpos
    refine (tail_recurrence hu hd (by positivity) (dens_nonneg _) (dens_nonneg _)
      (haz k) (haz (k+1)) hz' he hstep).trans ?_
    rw [pow_succ, Real.rpow_mul hz.le]
    exact Real.rpow_le_rpow (dens_nonneg _) ih (by positivity)

/-- Once the support estimate drops below one atom, every starting vertex satisfies
the bound, simultaneously for every function with the stated L¹ and L∞ estimates. -/
theorem uniform_after {B u z : ℝ} (hB : 0 < B) (hu : 0 < u)
    (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    {k : ℕ} (hk : z ^ ((1+d/2)^k) < 1 / (Fintype.card V : ℝ))
    {f : V → ℝ} (hf : ∀ y, |f y| ≤ B) (h1 : M * G.norm₁ f ≤ u*z) (x : V) :
    |G.move k f x| ≤ (k+1 : ℝ)*u := by
  have ht := (G.spreading hB hu hz hz' he hf h1 k).trans_lt hk
  by_contra! h
  have hx : x ∈ above (G.move k f) ((k+1:ℝ)*u) :=
    mem_filter.mpr ⟨mem_univ _,h.le⟩
  have hc : 1 ≤ #(above (G.move k f) ((k+1:ℝ)*u)) := card_pos.mpr ⟨x,hx⟩
  exact (not_le.mpr ht) (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end
end Erdos1087.Walk

end

-- Adapted from Erdos1087/KernelTest.lean
section

/-! Passing from the linear tilt tests to small L¹ norm after averaging
centered indicator functions with arbitrary bounded coefficients. -/
open Finset
namespace Erdos1087
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def bit (C : Finset V) (x : V) : ℝ := if x ∈ C then 1 else 0

omit [Fintype V] in
lemma bit_bounds (C : Finset V) (x : V) : 0 ≤ bit C x ∧ bit C x ≤ 1 := by
  unfold bit
  split <;> norm_num

lemma sum_bit (C : Finset V) (f : V → ℝ) :
    ∑ x, f x * bit C x = ∑ x ∈ C, f x := by
  simp only [bit,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]

end
end Erdos1087

open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)

def center (C : Finset V) (x : V) := bit C x - ∑ z ∈ C, G.π z
def average (γ a : Finset V → ℝ) (x : V) :=
  ∑ C, (γ C * a C) * G.center C x

def Tests (γ : Finset V → ℝ) (e : ℝ) : Prop :=
  ∀ g : V → ℝ, (∀ x, |g x| ≤ 1) → ∑ C, γ C * |G.form g (bit C)| ≤ e

lemma center_bound (C : Finset V) (x : V) : |G.center C x| ≤ 1 := by
  have hlo : 0 ≤ ∑ z ∈ C, G.π z := sum_nonneg fun z _ => G.π_nonneg z
  have hhi : ∑ z ∈ C, G.π z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => G.π_nonneg z)).trans G.π_sum.le
  unfold center
  rw [abs_le]
  constructor <;> linarith [bit_bounds C x]

lemma center_zero (C : Finset V) : ∑ x, G.π x * G.center C x = 0 := by
  simp only [center,mul_sub,sum_sub_distrib,sum_bit,← sum_mul,G.π_sum,one_mul,sub_self]

variable {γ a : Finset V → ℝ} {B e : ℝ}

lemma average_bound (hw : ∀ C, 0 ≤ γ C) (hB : ∑ C, γ C ≤ B)
    (ha : ∀ C, |a C| ≤ 1) (x : V) :
    |G.average γ a x| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hB)
  intro C _
  rw [abs_mul,abs_mul,abs_of_nonneg (hw C)]
  exact (mul_le_of_le_one_right (mul_nonneg (hw C) (abs_nonneg _)) (G.center_bound C x)).trans
    (mul_le_of_le_one_right (hw C) (ha C))

lemma average_zero (γ a : Finset V → ℝ) : ∑ x, G.π x * G.average γ a x = 0 := by
  simp only [average,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun C _ => ?_
  simp_rw [mul_left_comm (G.π _) (γ C * a C),← mul_sum,G.center_zero,mul_zero]

lemma average_form (γ a : Finset V → ℝ) (g : V → ℝ) :
    G.form g (G.average γ a) = ∑ C, γ C * a C * G.form g (bit C) := by
  simp only [form,average,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s := univ (α:=Finset V))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := univ (α:=Finset V))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun C _ => ?_
  unfold center
  ring

lemma test_bound (h : G.Tests γ e) (hb : 0 < B)
    {f : V → ℝ} (hf : ∀ x, |f x| ≤ B) :
    ∑ C, γ C * |G.form f (bit C)| ≤ B * e := by
  have ht := h (fun x => f x / B) (fun x => by
    rw [abs_div,abs_of_pos hb, div_le_iff₀ hb,one_mul]
    exact hf x)
  have he (g : V → ℝ) : G.form (fun x => f x / B) g = G.form f g / B := by
    simp only [form, sum_div]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [he,abs_div,abs_of_pos hb, ← mul_div_assoc,← sum_div] at ht
  rw [mul_comm]
  exact (div_le_iff₀ hb).mp ht

lemma average_energy (h : G.Tests γ e) (hw : ∀ C, 0 ≤ γ C)
    (hB : ∑ C, γ C ≤ B) (hb : 0 < B) (ha : ∀ C, |a C| ≤ 1) :
    G.form (G.average γ a) (G.average γ a) ≤ B * e := by
  rw [G.average_form]
  refine (sum_le_sum ?_).trans (G.test_bound h hb (G.average_bound hw hB ha))
  intro C _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw C)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha C)

theorem average_small [Nonempty V] {u z : ℝ} (hu : 0 < u) (hz : 0 < z)
    (h : G.Tests γ e) (hw : ∀ C, 0 ≤ γ C) (hB : ∑ C, γ C ≤ B)
    (hb : 0 < B) (ha : ∀ C, |a C| ≤ 1)
    (he : M^8 * (2 * B * e) ≤ (u*z)^2) :
    M * G.norm₁ (G.average γ a) ≤ u*z := by
  have hm := G.pos
  have hsq := (G.norm₁_square (G.average_zero γ a)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (G.average_energy h hw hB hb ha) (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg M)) ?_
  linarith

end
end Erdos1087.Walk

end

-- Adapted from Erdos1087/WalkMoment.lean
section

open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)

def moment (γ : Finset V → ℝ) (k : ℕ) :=
  ∑ C, γ C * G.dot (G.center C) (G.move k (G.center C))

lemma dot_one (f : V → ℝ) :
    G.dot f (G.move 1 f) = ∑ x, ∑ y, G.joint x y * (f x * f y) := by
  have h : G.move 1 f = G.step f := rfl
  rw [h,dot]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,G.step_mul,mul_sum]
  exact sum_congr rfl fun y _ => by ring

lemma dot_center (C : Finset V) :
    G.dot (G.center C) (G.move 1 (G.center C)) =
      box G.joint C C - (∑ x ∈ C, G.π x)^2 := by
  let a := ∑ x ∈ C, G.π x
  have hx : (∑ x, ∑ y, G.joint x y * bit C x) = a := by
    simp only [← sum_mul]
    exact sum_bit C G.π
  have hy : (∑ x, ∑ y, G.joint x y * bit C y) = a := by
    rw [sum_comm]
    simp only [← sum_mul, G.col,sum_bit,a]
  have hxy : (∑ x, ∑ y, G.joint x y * bit C y * bit C x) = box G.joint C C := by
    simp only [← sum_mul,sum_bit,box]
  have ht : (∑ x, ∑ y, G.joint x y) = 1 := G.total
  rw [G.dot_one]
  calc
    _ = ∑ x, ∑ y, (G.joint x y * bit C y * bit C x - (G.joint x y * bit C x) * a -
        (G.joint x y * bit C y) * a + G.joint x y * a ^ 2) :=
          sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold center a; ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul]
      simp only [← sum_mul] at hx hy hxy
      rw [hxy,hx,hy,ht]
      unfold a
      ring

lemma moment_one (γ : Finset V → ℝ) : G.moment γ 1 =
    ∑ C, γ C * (box G.joint C C - (∑ x ∈ C, G.π x)^2) := by
  simp only [moment,G.dot_center]

lemma moment_double {γ : Finset V → ℝ} (hw : ∀ C, 0 ≤ γ C) {B : ℝ}
    (hB : ∑ C, γ C ≤ B) (k : ℕ) :
    G.moment γ k ^ 2 ≤ B * G.moment γ (2*k) := by
  have hcs := weighted_cauchy (univ ×ˢ univ : Finset (Finset V × V))
    (fun q => γ q.1 * G.π q.2) (fun q => G.center q.1 q.2)
    (fun q => G.move k (G.center q.1) q.2)
    (fun q _ => mul_nonneg (hw q.1) (G.π_nonneg q.2))
  simp only [sum_product, mul_assoc, ← mul_sum] at hcs
  have h1 : (∑ C, γ C * (∑ x, G.π x * G.center C x ^ 2)) ≤ B := by
    refine le_trans (sum_le_sum ?_) hB
    intro C _
    apply mul_le_of_le_one_right (hw C)
    refine le_trans (sum_le_sum ?_) G.π_sum.le
    intro x _
    apply mul_le_of_le_one_right (G.π_nonneg x)
    simpa only [sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (G.center_bound C x) 2
  have h2 : (0:ℝ) ≤ ∑ C, γ C * (∑ x, G.π x * G.move k (G.center C) x ^ 2) :=
    sum_nonneg fun C _ => mul_nonneg (hw C)
      (sum_nonneg fun x _ => mul_nonneg (G.π_nonneg x) (sq_nonneg _))
  have h := hcs.trans (mul_le_mul_of_nonneg_right h1 h2)
  simp only [moment,G.double]
  exact h

lemma moment_growth {γ : Finset V → ℝ} (hw : ∀ C, 0 ≤ γ C) {B : ℝ}
    (hB : ∑ C, γ C ≤ B) (hb : 0 < B) {r : ℝ} (hr : 0 < r)
    (h : B * r ≤ |G.moment γ 1|) (j : ℕ) :
    B * r^(2^j : ℕ) ≤ |G.moment γ (2^j)| := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hh := pow_le_pow_left₀ (by positivity) ih 2
    rw [sq_abs] at hh
    rw [pow_succ',mul_comm 2,pow_mul]
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,← sq,← mul_pow]
    have h' := hh.trans (G.moment_double hw hB (2^j))
    rw [mul_comm (2^j : ℕ) 2]
    exact h'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le)

lemma moment_rows (γ : Finset V → ℝ) (k : ℕ) :
    G.moment γ k = ∑ x, G.π x * G.move k (G.average γ (fun C => G.center C x)) x := by
  unfold moment dot average
  simp only [G.move_linear,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun C _ => by ring

theorem mixing_bound [Nonempty V] {γ : Finset V → ℝ} {B u z e : ℝ}
    (hB : ∑ C, γ C ≤ B) (hw : ∀ C, 0 ≤ γ C)
    (hb : 0 < B) (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    (ht : G.Tests γ e) (ht' : M^8 * (2 * B * e) ≤ (u*z)^2)
    {k : ℕ} (hk : z ^ ((1+d/2)^k) < 1 / (Fintype.card V : ℝ)) :
    |G.moment γ k| ≤ (k+1 : ℝ) * u := by
  rw [G.moment_rows]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, G.π x * ((k+1 : ℝ)*u) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul,abs_of_nonneg (G.π_nonneg x)]
      exact mul_le_mul_of_nonneg_left (G.uniform_after hb hu hz hz' he hk
        (G.average_bound hw hB (fun C => G.center_bound C x))
        (G.average_small hu hz ht hw hB hb (fun C => G.center_bound C x) ht') x) (G.π_nonneg x)
    _ = _ := by rw [← sum_mul,G.π_sum,one_mul]

/-- Finite substitute for the spectral part of the proof. The number of
walk steps depends only on the exponents, and not on the population. -/
theorem transfer [Nonempty V] {γ : Finset V → ℝ} {B u z e ε : ℝ}
    (hB : ∑ C, γ C ≤ B) (hw : ∀ C, 0 ≤ γ C)
    (hb : 0 < B) (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    (ht : G.Tests γ e) (ht' : M^8 * (2 * B * e) ≤ (u*z)^2)
    {j : ℕ} (hk : z ^ ((1+d/2)^(2^j : ℕ)) < 1 / (Fintype.card V : ℝ))
    (hε : 0 < ε) (hu' : (((2^j:ℕ) : ℝ) + 1)*u < B * (ε / B)^(2^j : ℕ)) :
    |∑ C, γ C * (box G.joint C C - (∑ x ∈ C, G.π x)^2)| < ε := by
  rw [← G.moment_one]
  by_contra! h
  have h1 : B * (ε/B) ≤ |G.moment γ 1| := by rw [mul_div_cancel₀ _ hb.ne']; exact h
  have h2 := G.moment_growth hw hB hb (by positivity) h1 j
  exact not_lt.mpr (h2.trans (G.mixing_bound hB hw hb hu hz hz' he ht ht' hk)) hu'

end
end Erdos1087.Walk

end

-- Adapted from Erdos1087/WalkRate.lean
section

open Filter Finset
open scoped Topology
namespace Erdos1087
noncomputable section

lemma tendsto_power_decay {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (-r)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop

theorem eventual_walk_transfer {d B ω ε : ℝ} (M K : ℝ)
    (hd : 0 < d) (hB : 0 < B) (hω : 0 < ω) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : Walk V d M) (γ : Finset V → ℝ), Fintype.card V = n →
        (∀ C, 0 ≤ γ C) → (∑ C, γ C) ≤ B →
        G.Tests γ (K * (n : ℝ) ^ (-ω)) →
        |∑ C, γ C * (box G.joint C C - (∑ x ∈ C, G.π x)^2)| < ε := by
  let r := ω / 4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/r) (show 1 < 1+d/2 by linarith)
  let k : ℕ := 2^j
  have hk : 1 < r * (1+d/2)^k := by
    rw [mul_comm, ← div_lt_iff₀ hr]
    exact hj.trans_le (pow_le_pow_right₀ (by linarith) Nat.lt_two_pow_self.le)
  let c := B * (ε / B)^k
  let u := c / ((k:ℝ)+1) / 2
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < u := by unfold u; positivity
  have hu' : ((k : ℝ) + 1)*u < c := by
    unfold u
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
    linarith
  let z := fun n : ℕ => (n:ℝ) ^ (-r)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_power_decay hr
  have h₁ : ∀ᶠ n in atTop, 4*M^2*B * (z n)^(d/2) < u := by
    have hh := (tendsto_power_decay (show 0 < r * (d/2) by positivity)).const_mul (4*M^2*B)
    rw [mul_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hu)] with n hn
    change 4*M^2*B * (n:ℝ)^(-(r * (d/2))) < u at hn
    rwa [← neg_mul, Real.rpow_mul (Nat.cast_nonneg _)] at hn
  have h₂ : ∀ᶠ n in atTop, M^8*(2*B*K)*(z n)^2 < u^2 := by
    have hh := (hz.pow 2).const_mul (M^8*(2*B*K))
    norm_num at hh
    exact hh.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h₁,h₂,eventually_gt_atTop 1] with n h1 h2 hn
  intro V iV iD iN G γ hcard hw hmass htest
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := zero_lt_one.trans hn1
  have hz0 : 0 < z n := by unfold z; positivity
  have hz1 : z n ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hn1.le
    (show -r ≤ 0 by linarith)).trans (Real.rpow_zero _).le
  have h3 : M^8 * (2 * B * (K * (n:ℝ)^(-ω))) ≤ (u * z n)^2 := by
    have heq : (n:ℝ)^(-ω) = z n ^ 4 := by
      unfold z
      rw [← Real.rpow_mul_natCast hn'.le]
      congr 1
      unfold r
      push_cast
      ring
    rw [heq]
    linarith [mul_le_mul_of_nonneg_right h2.le (sq_nonneg (z n))]
  have h4 : z n ^ ((1+d/2)^k) < 1 / (Fintype.card V : ℝ) := by
    unfold z
    rw [← Real.rpow_mul hn'.le, hcard,one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  exact G.transfer hmass hw hB hu hz0 hz1 h1 htest h3 (j := j) h4 hε hu'

end
end Erdos1087

end

-- Adapted from Erdos1087/Classical.lean
section

/-
Adapted for Lean 4.34.1 from ChironTheCentaur/formal-conjectures-proofs,
FormalConjecturesProofs/Erdos1087QuadruplesFC.lean at 3ebbe229c6da72563ddc994daf507a32dc972271.
Apache-2.0, see LICENSE. Original problem definitions from the Formal Conjectures Authors.
Changes: local notation replaces the project-specific geometry import.
-/
open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos1087

open scoped Finset

section Upper

open Finset

/-- `#{(x, y) ∈ X × Y | R x y} = ∑_{x ∈ X} #{y ∈ Y | R x y}`. -/
lemma card_filter_product {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    #((X ×ˢ Y).filter fun p => R p.1 p.2) = ∑ x ∈ X, #(Y.filter fun y => R x y) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

/-- The isosceles triples `((b, c), a)` with `b ≠ c` and `|ab| = |ac|`. -/
noncomputable def isoTriples (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × ℝ²) :=
  ((P ×ˢ P) ×ˢ P).filter fun q => q.1.1 ≠ q.1.2 ∧ dist q.2 q.1.1 = dist q.2 q.1.2

/-- The pairs of pairs at equal distance. -/
noncomputable def eqPairs (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2

/-- The quadruples `(((b, c), a), e)` with an isosceles triple and a free fourth point. -/
noncomputable def isoQuads (P : Finset ℝ²) : Finset (((ℝ² × ℝ²) × ℝ²) × ℝ²) :=
  isoTriples P ×ˢ P

/-- At most `5` distinct values among `5`. -/
lemma card_five_le {α : Type*} [DecidableEq α] (a b c d e : α) : #({a, b, c, d, e} : Finset α) ≤ 5 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- The distances of a `4`-point set are among its six pairwise distances. -/
lemma distanceSet_four_subset (p q r s : ℝ²) :
    distanceSet ({p, q, r, s} : Finset ℝ²) ⊆
      {dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} := by
  intro t ht
  simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton] at ht
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := ht
  simp only at hx hy hxy ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [dist_comm] <;> exact absurd rfl hxy

/-- Six pairwise distinct values give `6` distinct distances. -/
lemma six_le_distinctDistances (p q r s : ℝ²)
    (h : ({dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} : Finset ℝ).card = 6)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    6 ≤ distinctDistances ({p, q, r, s} : Finset ℝ²) := by
  rw [← h, distinctDistances]
  apply card_le_card
  intro t ht
  simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton]
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(p, q), by simp [hpq]⟩
  · exact ⟨(p, r), by simp [hpr]⟩
  · exact ⟨(p, s), by simp [hps]⟩
  · exact ⟨(q, r), by simp [hqr]⟩
  · exact ⟨(q, s), by simp [hqs]⟩
  · exact ⟨(r, s), by simp [hrs]⟩

open scoped Classical in
/-- Every degenerate `4`-subset of `P` is the point set of an equal-distance pair of pairs or of
an isosceles triple with a fourth point. -/
lemma degenerate_subset (P : Finset ℝ²) :
    (P.powersetCard 4).filter HasRepeatedDistance ⊆
      (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℝ²)) ∪
      (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset ℝ²)) := by
  intro S hS
  simp only [mem_filter, mem_powersetCard] at hS
  obtain ⟨⟨hSP, hS4⟩, hrep⟩ := hS
  obtain ⟨p, t1, hpt, rfl, ht1⟩ := card_eq_succ.1 hS4
  obtain ⟨q, t2, hqt, rfl, ht2⟩ := card_eq_succ.1 ht1
  obtain ⟨r, t3, hrt, rfl, ht3⟩ := card_eq_succ.1 ht2
  obtain ⟨s, rfl⟩ := card_eq_one.1 ht3
  simp only [mem_insert, mem_singleton, not_or] at hpt hqt hrt
  obtain ⟨hpq, hpr, hps⟩ := hpt
  obtain ⟨hqr, hqs⟩ := hqt
  have hrs := hrt
  have hP : p ∈ P ∧ q ∈ P ∧ r ∈ P ∧ s ∈ P := by
    refine ⟨hSP ?_, hSP ?_, hSP ?_, hSP ?_⟩ <;> simp
  obtain ⟨hp, hq, hr, hs⟩ := hP
  -- the two kinds of witnesses
  have caseA : ∀ x y z w : ℝ², x ∈ P → y ∈ P → z ∈ P → w ∈ P → dist x y = dist z w →
      ({x, y, z, w} : Finset ℝ²) = {p, q, r, s} →
      ({p, q, r, s} : Finset ℝ²) ∈
        (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℝ²)) ∪
        (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset ℝ²)) := by
    intro x y z w hx hy hz hw hd he
    refine mem_union_left _ (mem_image.2 ⟨((x, y), (z, w)), ?_, he⟩)
    simp [eqPairs, hx, hy, hz, hw, hd]
  have caseB : ∀ a b c e : ℝ², a ∈ P → b ∈ P → c ∈ P → e ∈ P → b ≠ c → dist a b = dist a c →
      ({a, b, c, e} : Finset ℝ²) = {p, q, r, s} →
      ({p, q, r, s} : Finset ℝ²) ∈
        (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℝ²)) ∪
        (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset ℝ²)) := by
    intro a b c e ha hb hc he hbc hd hS
    refine mem_union_right _ (mem_image.2 ⟨(((b, c), a), e), ?_, hS⟩)
    simp [isoQuads, isoTriples, ha, hb, hc, he, hbc, hd]
  by_contra hG
  have n1 : dist p q ≠ dist p r := fun h =>
    hG (caseB p q r s hp hq hr hs hqr h (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n2 : dist p q ≠ dist p s := fun h =>
    hG (caseB p q s r hp hq hs hr hqs h (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n3 : dist p q ≠ dist q r := fun h =>
    hG (caseB q p r s hq hp hr hs hpr (by rw [dist_comm]; exact h) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n4 : dist p q ≠ dist q s := fun h =>
    hG (caseB q p s r hq hp hs hr hps (by rw [dist_comm]; exact h) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n5 : dist p q ≠ dist r s := fun h =>
    hG (caseA p q r s hp hq hr hs h (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n6 : dist p r ≠ dist p s := fun h =>
    hG (caseB p r s q hp hr hs hq hrs h (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n7 : dist p r ≠ dist q r := fun h =>
    hG (caseB r p q s hr hp hq hs hpq (by rw [dist_comm, h, dist_comm]) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n8 : dist p r ≠ dist q s := fun h =>
    hG (caseA p r q s hp hr hq hs h (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n9 : dist p r ≠ dist r s := fun h =>
    hG (caseB r p s q hr hp hs hq hps (by rw [dist_comm]; exact h) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n10 : dist p s ≠ dist q r := fun h =>
    hG (caseA p s q r hp hs hq hr h (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n11 : dist p s ≠ dist q s := fun h =>
    hG (caseB s p q r hs hp hq hr hpq (by rw [dist_comm, h, dist_comm]) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n12 : dist p s ≠ dist r s := fun h =>
    hG (caseB s p r q hs hp hr hq hpr (by rw [dist_comm, h, dist_comm]) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n13 : dist q r ≠ dist q s := fun h =>
    hG (caseB q r s p hq hr hs hp hrs h (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n14 : dist q r ≠ dist r s := fun h =>
    hG (caseB r q s p hr hq hs hp hqs (by rw [dist_comm]; exact h) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have n15 : dist q s ≠ dist r s := fun h =>
    hG (caseB s q r p hs hq hr hp hqr (by rw [dist_comm, h, dist_comm]) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))
  have h6 : ({dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} : Finset ℝ).card = 6 := by
    rw [card_insert_of_notMem (by simp [n1, n2, n3, n4, n5]),
      card_insert_of_notMem (by simp [n6, n7, n8, n9]),
      card_insert_of_notMem (by simp [n10, n11, n12]),
      card_insert_of_notMem (by simp [n13, n14]),
      card_insert_of_notMem (by simp [n15]), card_singleton]
  have := six_le_distinctDistances p q r s h6 hpq hpr hps hqr hqs hrs
  rw [HasRepeatedDistance, hS4] at hrep
  have h42 : Nat.choose 4 2 = 6 := by decide
  omega

/-- An isosceles triple plus a fourth point has a repeated distance. -/
lemma hasRepeatedDistance_of_iso {a b c e : ℝ²} (hd : dist a b = dist a c)
    (h4 : #({a, b, c, e} : Finset ℝ²) = 4) : HasRepeatedDistance {a, b, c, e} := by
  rw [HasRepeatedDistance, h4]
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42]
  have hsub := distanceSet_four_subset a b c e
  rw [hd, Finset.insert_idem] at hsub
  have := (card_le_card hsub).trans (card_five_le _ _ _ _ _)
  rw [distinctDistances]
  omega

end Upper
end Erdos1087

end

-- Adapted from Erdos1087/Energy.lean
section

/-! Finite reduction for Erdős 1087. The directed count includes both orders
of a wedge base and allows collinear triples. Zero distances are included
in the intermediate energies so the diagonal contribution is exactly n². -/

open Finset
open scoped EuclideanGeometry
namespace Erdos1087

theorem collision_count {α : Type*} (S : Finset α) (g : α → ℝ) (D : Finset ℝ)
    (hg : ∀ a ∈ S, g a ∈ D) :
    #((S ×ˢ S).filter fun q => g q.1 = g q.2) =
      ∑ d ∈ D, #(S.filter fun x => g x = d) ^ 2 := by
  classical
  let T := (S ×ˢ S).filter fun q => g q.1 = g q.2
  have hmap : ∀ q ∈ T, g q.1 ∈ D := fun q h =>
    hg _ (mem_product.mp (mem_filter.mp h).1).1
  have hs := sum_fiberwise_of_maps_to (g := fun q : α × α => g q.1) hmap (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hs
  refine hs.symm.trans (sum_congr rfl fun d _ => ?_)
  have he : T.filter (fun q => g q.1 = d) =
      (S.filter fun x => g x = d) ×ˢ (S.filter fun x => g x = d) := by
    ext ⟨x,y⟩
    simp only [T, mem_filter, mem_product]
    grind
  rw [he, card_product, sq]

theorem pinned_collision_count (P : Finset ℝ²) :
    (∑ x ∈ P, #((P ×ˢ P).filter fun q => dist x q.1 = dist x q.2)) =
      #(isoTriples P) + #P ^ 2 := by
  classical
  let A := fun x : ℝ² => (P ×ˢ P).filter fun q =>
    q.1 ≠ q.2 ∧ dist x q.1 = dist x q.2
  have hi : #(isoTriples P) = ∑ x ∈ P, #(A x) := by
    unfold isoTriples A
    simp only [card_filter]
    rw [sum_product, sum_comm]
  have hsplit (x : ℝ²) :
      #((P ×ˢ P).filter fun q => dist x q.1 = dist x q.2) = #(A x) + #P := by
    let T := (P ×ˢ P).filter fun q => dist x q.1 = dist x q.2
    have hd : T.filter (fun q => ¬ q.1 ≠ q.2) = P.diag := by
      ext ⟨a,b⟩
      simp only [T, mem_filter, mem_product, mem_diag]
      grind
    have ho : T.filter (fun q => q.1 ≠ q.2) = A x := by
      ext ⟨a,b⟩
      simp only [T, A, mem_filter, mem_product]
      tauto
    have h := card_filter_add_card_filter_not (s := T) (fun q => q.1 ≠ q.2)
    rw [ho, hd, diag_card] at h
    exact h.symm
  simp only [hsplit, sum_add_distrib, sum_const, smul_eq_mul, hi, sq]

theorem eqPairs_le_pinned (P : Finset ℝ²) :
    #(eqPairs P) ≤ #P * (#(isoTriples P) + #P ^ 2) := by
  classical
  let g : ℝ² × ℝ² → ℝ := fun q => dist q.1 q.2
  let D := (P ×ˢ P).image g
  let r := fun (x : ℝ²) (d : ℝ) => #(P.filter fun y => dist x y = d)
  have hdist : ∀ q ∈ P ×ˢ P, g q ∈ D := fun q h => mem_image_of_mem _ h
  have hsum : (∑ d ∈ D, ∑ x ∈ P, r x d ^ 2) = #(isoTriples P) + #P ^ 2 := by
    rw [sum_comm, ← pinned_collision_count]
    refine sum_congr rfl fun x hx => ?_
    exact (collision_count P (dist x) D fun y hy => hdist (x,y) (mem_product.mpr ⟨hx,hy⟩)).symm
  rw [← hsum, mul_sum]
  refine le_trans (collision_count _ g _ hdist).le (sum_le_sum fun d _ => ?_)
  have hdeg : #((P ×ˢ P).filter fun q => g q = d) = ∑ x ∈ P, r x d :=
    card_filter_product P P (fun x y => dist x y = d)
  rw [hdeg]
  simpa only [Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := P) (f := fun x => r x d))

theorem degenerateCount_le_pinned (P : Finset ℝ²) :
    degenerateCount P ≤ #P * (2 * #(isoTriples P) + #P ^ 2) := by
  classical
  have h : degenerateCount P ≤ #(eqPairs P) + #(isoQuads P) := by
    unfold degenerateCount
    refine (card_le_card (by convert degenerate_subset P)).trans ((card_union_le _ _).trans ?_)
    gcongr <;> exact card_image_le
  refine h.trans ((Nat.add_le_add_right (eqPairs_le_pinned P) _).trans ?_)
  rw [isoQuads, card_product]
  exact le_of_eq (by ring)

end Erdos1087

end

-- Adapted from Erdos1087/Extensions.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087

lemma vertices_separate {a b c : ℝ²} (h : b ≠ c) (hd : dist a b = dist a c) :
    a ≠ b ∧ a ≠ c := by
  constructor
  · rintro rfl
    rw [dist_self, eq_comm, dist_eq_zero] at hd
    exact h hd
  · rintro rfl
    rw [dist_self, dist_eq_zero] at hd
    exact h hd.symm

/-- The constant 256 deliberately counts all words on a four-set, including
words with repetitions. Each extension still yields four distinct points. -/
theorem pinned_le_degenerateCount (P : Finset ℝ²) :
    #(isoTriples P) * (#P - 3) ≤ 256 * degenerateCount P := by
  classical
  let D := (P.powersetCard 4).filter HasRepeatedDistance
  let U := ((isoTriples P) ×ˢ P).filter fun q =>
    q.2 ∉ ({q.1.2, q.1.1.1, q.1.1.2} : Finset ℝ²)
  let B := fun S : Finset ℝ² => ((S ×ˢ S) ×ˢ S) ×ˢ S
  have hlow : #(isoTriples P) * (#P - 3) ≤ #U := by
    unfold U
    rw [card_filter_product (isoTriples P) P
      (fun q e => e ∉ ({q.2, q.1.1, q.1.2} : Finset ℝ²))]
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ⟨⟨b,c⟩,a⟩ _ => ?_
    rw [← sdiff_eq_filter]
    have h3 : #({a,b,c} : Finset ℝ²) ≤ 3 := by
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      rw [card_singleton]
    exact (Nat.sub_le_sub_left h3 _).trans (le_card_sdiff _ _)
  have hcover : U ⊆ D.biUnion B := by
    rintro ⟨⟨⟨b,c⟩,a⟩,e⟩ hu
    simp only [U, isoTriples, mem_filter, mem_product, mem_insert, mem_singleton] at hu
    obtain ⟨⟨⟨⟨⟨hb,hc⟩,ha⟩,hbc,hd⟩,he⟩,hne⟩ := hu
    obtain ⟨hab,hac⟩ := vertices_separate hbc hd
    have hae : a ≠ e := by grind
    have hbe : b ≠ e := by grind
    have hce : c ≠ e := by grind
    have hcard : #({a,b,c,e} : Finset ℝ²) = 4 := by
      rw [card_insert_of_notMem (by simp [hab,hac,hae]),
        card_insert_of_notMem (by simp [hbc,hbe]),
        card_insert_of_notMem (by simp [hce]), card_singleton]
    refine mem_biUnion.mpr ⟨{a,b,c,e}, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨?_, hcard⟩, hasRepeatedDistance_of_iso hd hcard⟩, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · simp [B]
  refine hlow.trans ((card_le_card hcover).trans (card_biUnion_le.trans ?_))
  have hc : ∀ S ∈ D, #(B S) = 256 := by
    intro S hS
    have h4 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    simp [B, card_product, h4]
  rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm]
  rfl

end Erdos1087

end

-- Adapted from Erdos1087/Reduction.lean
section

open Finset Filter Asymptotics
open scoped EuclideanGeometry
namespace Erdos1087

/-- Main research question, with the quantifiers from Formal Conjectures. -/
def Target : Prop :=
  ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)

/-- Uniform bound on ordered isosceles triples of arbitrary planar sets. -/
def WedgeBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ P : Finset ℝ², N ≤ #P →
    (#(isoTriples P) : ℝ) ≤ C * (#P : ℝ) ^ (2 + ε)

lemma exponent_shift {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    x ^ (3 + ε) = x * x ^ (2 + ε) := by
  rw [show (3:ℝ) + ε = 1 + (2 + ε) by ring, Real.rpow_add hx, Real.rpow_one]

lemma f_le_of_pointwise {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ P : Finset ℝ², #P = n → (degenerateCount P : ℝ) ≤ a) : (f n : ℝ) ≤ a := by
  have hf : f n ≤ ⌊a⌋₊ := by
    apply csSup_le'
    rintro m ⟨P, hp, rfl⟩
    exact Nat.le_floor (h P hp)
  exact le_trans (Nat.cast_le.mpr hf) (Nat.floor_le ha)

theorem erdos_1087_of_wedgeBound (hw : WedgeBound) :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) := by
  intro ε hε
  obtain ⟨C,N,hC,h⟩ := hw ε hε
  refine IsBigO.of_bound (2 * C + 1) ?_
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp : (0:ℝ) < n := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), exponent_shift hp]
  apply f_le_of_pointwise (by positivity)
  intro P hP
  subst n
  have hs : (#P : ℝ) ^ 2 ≤ (#P : ℝ) ^ (2 + ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; linarith)
  have hf : (degenerateCount P : ℝ) ≤ (#P : ℝ) * (2 * #(isoTriples P) + (#P : ℝ) ^ 2) := by
    exact_mod_cast degenerateCount_le_pinned P
  refine hf.trans ?_
  calc
    _ ≤ (#P : ℝ) * (2 * (C * (#P : ℝ) ^ (2 + ε)) + (#P : ℝ) ^ (2 + ε)) := by
      have h' := h P hn
      gcongr
    _ = _ := by ring

theorem wedgeBound_of_target (ht : Target) : WedgeBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := isBigO_iff.mp (ht ε hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  refine ⟨512 * (|C| + 1), max N 6, by positivity, ?_⟩
  intro P hP
  obtain ⟨hn,h6⟩ := max_le_iff.mp hP
  have h6' : (6:ℝ) ≤ #P := by exact_mod_cast h6
  have hp : (0:ℝ) < #P := by linarith
  have hf := hN #P hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (by positivity :
    0 ≤ (#P : ℝ) ^ (3 + ε))] at hf
  have hg : (degenerateCount P : ℝ) ≤ (|C| + 1) * ((#P : ℝ) * (#P : ℝ) ^ (2 + ε)) := by
    rw [← exponent_shift hp]
    refine le_trans (Nat.cast_le.mpr (degenerateCount_le_f P)) (hf.trans ?_)
    gcongr
    linarith [le_abs_self C]
  have he := Nat.cast_le (α := ℝ) |>.mpr (pinned_le_degenerateCount P)
  rw [Nat.cast_mul, Nat.cast_sub (show 3 ≤ #P by omega), Nat.cast_mul] at he
  norm_num at he
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 2 * ((#(isoTriples P) : ℝ) * ((#P : ℝ) - 3)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h6') (Nat.cast_nonneg (α := ℝ) #(isoTriples P))]
    _ ≤ 2 * (256 * ((|C| + 1) * ((#P : ℝ) * (#P : ℝ) ^ (2 + ε)))) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hg (by norm_num))) (by norm_num)
    _ = _ := by ring

theorem target_iff_wedgeBound : Target ↔ WedgeBound :=
  ⟨wedgeBound_of_target, erdos_1087_of_wedgeBound⟩

end Erdos1087

end

-- Adapted from Erdos1087/Records.lean
section

open Finset Filter
open scoped EuclideanGeometry
namespace Erdos1087

/-- A record competes against all planar sets up to its size. -/
structure Record (δ : ℝ) (P : Finset ℝ²) : Prop where
  positive : 0 < #P
  above : (#P : ℝ) ^ (2 + δ) < (#(isoTriples P) : ℝ)
  extremal : ∀ Q : Finset ℝ², #Q ≤ #P →
    (#(isoTriples Q) : ℝ) ≤ #(isoTriples P) * ((#Q : ℝ) / #P) ^ (2 + δ)

lemma triples_cubic (P : Finset ℝ²) : #(isoTriples P) ≤ #P ^ 3 := by
  unfold isoTriples
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_product]
  exact le_of_eq (by ring)

lemma triples_zero {P : Finset ℝ²} (h : #P = 0) : #(isoTriples P) = 0 := by
  have h' := triples_cubic P
  rw [h] at h'
  exact Nat.eq_zero_of_le_zero h'

/-- Maximize a ratio over the finite set of attainable pairs of counts.
This avoids assuming any topological compactness of the point configurations. -/
theorem improve_to_record {δ C : ℝ} (hc : 1 ≤ C)
    {S : Finset ℝ²} (hs : 0 < #S)
    (h : C * (#S : ℝ) ^ (2 + δ) < (#(isoTriples S) : ℝ)) :
    ∃ P : Finset ℝ², Record δ P ∧ C * (#P : ℝ) ^ (2 + δ) < (#(isoTriples P) : ℝ) := by
  classical
  let score : ℕ × ℕ → ℝ := fun q => (q.2 : ℝ) / (q.1 : ℝ) ^ (2 + δ)
  let A : Finset (ℕ × ℕ) := (Icc 1 #S ×ˢ Iic (#S ^ 3)).filter
    fun q => ∃ Q : Finset ℝ², #Q = q.1 ∧ #(isoTriples Q) = q.2
  have mem (Q : Finset ℝ²) (hQ : 0 < #Q) (hq : #Q ≤ #S) :
      (#Q, #(isoTriples Q)) ∈ A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hQ,hq⟩,
      mem_Iic.mpr ((triples_cubic Q).trans (Nat.pow_le_pow_left hq 3))⟩, Q,rfl,rfl⟩
  have hm := mem S hs le_rfl
  obtain ⟨⟨n,k⟩,hm',hmax⟩ := exists_max_image A score ⟨_,hm⟩
  obtain ⟨hmem, P, hP, hk⟩ := mem_filter.mp hm'
  change #P = n at hP
  change #(isoTriples P) = k at hk
  subst n k
  obtain ⟨hp, hps⟩ := mem_Icc.mp (mem_product.mp hmem).1
  change 1 ≤ #P at hp
  change #P ≤ #S at hps
  have hp' : (0 : ℝ) < #P := by exact_mod_cast (show 0 < #P from hp)
  have hs' : (0 : ℝ) < #S := by exact_mod_cast hs
  have hratio : C < (#(isoTriples P) : ℝ) / (#P : ℝ) ^ (2 + δ) :=
    lt_of_lt_of_le ((lt_div_iff₀ (by positivity : (0:ℝ) < (#S : ℝ) ^ (2 + δ))).mpr h)
      (hmax _ hm)
  have hbig := (lt_div_iff₀ (by positivity)).mp hratio
  refine ⟨P, ⟨hp, (one_mul _).symm.le.trans_lt
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_lt hbig), ?_⟩, hbig⟩
  intro Q hq
  rcases (Nat.eq_zero_or_pos #Q) with h0 | hq'
  · rw [triples_zero h0, Nat.cast_zero]
    positivity
  have hq0 : (0:ℝ) < #Q := by exact_mod_cast hq'
  have hle : (#(isoTriples Q) : ℝ) / (#Q : ℝ) ^ (2 + δ) ≤
      (#(isoTriples P) : ℝ) / (#P : ℝ) ^ (2 + δ) :=
    hmax _ (mem Q hq' (hq.trans hps))
  rw [Real.div_rpow hq0.le hp'.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp hle

/-- Quantifiers of the obstruction left after the record selection. -/
def LargeRecords (δ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ P : Finset ℝ², N < #P ∧ Record δ P

theorem largeRecords_of_failure (hf : ¬ Target) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ LargeRecords δ := by
  have hw := mt target_iff_wedgeBound.mpr hf
  unfold WedgeBound at hw
  push Not at hw
  obtain ⟨ε,hε,h⟩ := hw
  let δ : ℝ := min ε (1/2)
  refine ⟨δ, lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro N
  let C : ℝ := (N : ℝ)^3 + 1
  have hc : 1 ≤ C := by simp [C]
  have hc' : 0 < C := zero_lt_one.trans_le hc
  obtain ⟨S,hs,hS⟩ := h C 1 hc'
  have hs1 : (1:ℝ) ≤ #S := by exact_mod_cast hs
  have hs2 : C * (#S : ℝ) ^ (2 + δ) < (#(isoTriples S) : ℝ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc'.le) hS
    exact Real.rpow_le_rpow_of_exponent_le hs1 (add_le_add_right (min_le_left _ _) _)
  obtain ⟨P,hr,hp⟩ := improve_to_record hc hs hs2
  refine ⟨P, ?_, hr⟩
  by_contra! hpn
  have hp1 : (1:ℝ) ≤ #P := by exact_mod_cast (show 1 ≤ #P from hr.positive)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hle : C ≤ C * (#P : ℝ) ^ (2 + δ) :=
    le_mul_of_one_le_right hc'.le (Real.one_le_rpow hp1 (by positivity))
  have hub : (#(isoTriples P) : ℝ) ≤ (N:ℝ)^3 := by
    exact_mod_cast (triples_cubic P).trans (Nat.pow_le_pow_left hpn 3)
  exact (not_lt_of_ge (show (N:ℝ)^3 ≤ C by unfold C; linarith)) ((hle.trans_lt hp).trans_le hub)

theorem erdos_1087_of_no_largeRecords
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → ¬ LargeRecords δ) : Target := by
  by_contra hf
  obtain ⟨δ,hδ,h1,hr⟩ := largeRecords_of_failure hf
  exact h δ hδ h1 hr

end Erdos1087

end

-- Adapted from Erdos1087/Blocks.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087

/-- Cover a finite set by blocks of size at most m, keeping a count of
the blocks. This replaces sampling without replacement in the record proof. -/
theorem blocks {α : Type*} [DecidableEq α] (m : ℕ) (hm : 0 < m) (P : Finset α) :
    ∃ F : Finset (Finset α), (#F * m ≤ #P + m) ∧
      (∀ B ∈ F, B ⊆ P ∧ #B ≤ m) ∧ (∀ x ∈ P, ∃ B ∈ F, x ∈ B) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : #P ≤ m
    · exact ⟨{P}, by simp, by simp [h], fun x hx => ⟨P, mem_singleton_self _, hx⟩⟩
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (le_of_not_ge h)
    have hss : P \ A ⊂ P := by
      refine ssubset_iff_of_subset (sdiff_subset) |>.mpr ?_
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
      exact ⟨x,hA hx,fun h' => (mem_sdiff.mp h').2 hx⟩
    obtain ⟨F,hf,hb,hc⟩ := ih (P \ A) hss
    refine ⟨insert A F, ?_, ?_, ?_⟩
    · rw [card_sdiff_of_subset hA, ha] at hf
      refine (Nat.mul_le_mul_right m (card_insert_le A F)).trans ?_
      rw [Nat.add_mul, one_mul]
      omega
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact ⟨hA, ha.le⟩
      exact ⟨(hb B hB).1.trans sdiff_subset, (hb B hB).2⟩
    · intro x hx
      by_cases hxA : x ∈ A
      · exact ⟨A,mem_insert_self _ _,hxA⟩
      obtain ⟨B,hB,hxB⟩ := hc x (mem_sdiff.mpr ⟨hx,hxA⟩)
      exact ⟨B,mem_insert_of_mem hB,hxB⟩

noncomputable def hitOne (P S : Finset ℝ²) :=
  (isoTriples P).filter fun q => q.1.1 ∈ S ∨ q.1.2 ∈ S ∨ q.2 ∈ S

noncomputable def hitTwo (P S : Finset ℝ²) :=
  (isoTriples P).filter fun q => (q.1.1 ∈ S ∧ q.1.2 ∈ S) ∨
    (q.1.1 ∈ S ∧ q.2 ∈ S) ∨ (q.1.2 ∈ S ∧ q.2 ∈ S)

lemma hitTwo_cover {P S : Finset ℝ²} {F : Finset (Finset ℝ²)}
    (hc : ∀ x ∈ P, ∃ B ∈ F, x ∈ B) :
    hitTwo P S ⊆ F.biUnion (fun B => isoTriples (S ∪ B)) := by
  rintro ⟨⟨a,b⟩,x⟩ h
  simp only [hitTwo, mem_filter, isoTriples, mem_product] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hx⟩,hh⟩,hs⟩ := h
  rcases hs with ⟨has,hbs⟩ | ⟨has,hxs⟩ | ⟨hbs,hxs⟩
  · obtain ⟨B,hB,hxB⟩ := hc x hx
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨by simp [has,hbs,hxB],hh⟩⟩
  · obtain ⟨B,hB,hbB⟩ := hc b hb
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨by simp [has,hbB,hxs],hh⟩⟩
  · obtain ⟨B,hB,haB⟩ := hc a ha
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨by simp [haB,hbs,hxs],hh⟩⟩

lemma hitOne_cover {P S : Finset ℝ²} {F : Finset (Finset ℝ²)}
    (hc : ∀ x ∈ P, ∃ B ∈ F, x ∈ B) :
    hitOne P S ⊆ F.biUnion (fun B => hitTwo P (S ∪ B)) := by
  rintro ⟨⟨a,b⟩,x⟩ h
  obtain ⟨ht,hs⟩ := mem_filter.mp h
  have hm := (mem_filter.mp ht).1
  simp only [mem_product] at hm
  obtain ⟨⟨ha,hb⟩,_⟩ := hm
  rcases hs with has | hbs | hxs
  · obtain ⟨B,hB,hbB⟩ := hc b hb
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨ht,Or.inl ⟨mem_union_left _ has, mem_union_right _ hbB⟩⟩⟩
  · obtain ⟨B,hB,haB⟩ := hc a ha
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨ht,Or.inl ⟨mem_union_right _ haB,mem_union_left _ hbs⟩⟩⟩
  · obtain ⟨B,hB,haB⟩ := hc a ha
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨ht,Or.inr (Or.inl
      ⟨mem_union_right _ haB,mem_union_left _ hxs⟩)⟩⟩

end Erdos1087

end

-- Adapted from Erdos1087/Touch.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087

lemma cover_step {α : Type*} [DecidableEq α] {P S : Finset ℝ²}
    {A : Finset α} {f : Finset ℝ² → Finset α} {C t : ℝ}
    (hS : S ⊆ P) (hm : 0 < #S)
    (hC : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 2)
    (h : ∀ U ⊆ P, 0 < #U → (#(f U) : ℝ) ≤ C * ((#U : ℝ) / #P) ^ (1 + t))
    (hc : ∀ F : Finset (Finset ℝ²), (∀ x ∈ P, ∃ B ∈ F, x ∈ B) →
      A ⊆ F.biUnion (fun B => f (S ∪ B))) :
    (#A : ℝ) ≤ (16 * C) * ((#S : ℝ) / #P) ^ t := by
  obtain ⟨F,hsize,hblock,hcover⟩ := blocks _ hm P
  have hpn : 0 < #P := hm.trans_le (card_le_card hS)
  have hp : (0:ℝ) < #P := by exact_mod_cast hpn
  have hx : (0:ℝ) < (#S : ℝ) / #P := div_pos (by exact_mod_cast hm) hp
  have hf : (#F : ℝ) * ((#S : ℝ) / #P) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    exact_mod_cast (show #F * #S ≤ 2 * #P by have := card_le_card hS; omega)
  have h2 : (2:ℝ) ^ (1 + t) ≤ 8 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 1 + t ≤ (3 : ℝ))
    norm_num at hh
    exact hh
  have hmul : (2 * ((#S : ℝ) / #P)) ^ (1 + t) ≤
      8 * (((#S : ℝ) / #P) * ((#S : ℝ) / #P) ^ t) := by
    rw [Real.mul_rpow (by norm_num) hx.le, Real.rpow_add hx, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hB : ∀ B ∈ F, (#(f (S ∪ B)) : ℝ) ≤
      C * (8 * (((#S : ℝ) / #P) * ((#S : ℝ) / #P) ^ t)) := by
    intro B hb
    have hs := (hblock B hb)
    have hsm : 0 < #(S ∪ B) := hm.trans_le (card_le_card subset_union_left)
    refine (h _ (union_subset hS hs.1) hsm).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ hmul) hC)
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    exact_mod_cast (show #(S ∪ B) ≤ 2 * #S by have := card_union_le S B; omega)
  have ha := (card_le_card (hc F hcover)).trans card_biUnion_le
  have har := Nat.cast_le (α := ℝ) |>.mpr ha
  rw [Nat.cast_sum] at har
  refine (har.trans (sum_le_sum hB)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ = ((#F : ℝ) * ((#S : ℝ) / #P)) * (8 * C * ((#S : ℝ) / #P) ^ t) := by ring
    _ ≤ 2 * (8 * C * ((#S : ℝ) / #P) ^ t) := by gcongr
    _ = _ := by ring

theorem Record.touch_two {P S : Finset ℝ²} {δ : ℝ} (hr : Record δ P)
    (hd : 0 < δ) (hd1 : δ < 1) (hs : S ⊆ P) (hm : 0 < #S) :
    (#(hitTwo P S) : ℝ) ≤ (16 * #(isoTriples P) : ℝ) * ((#S : ℝ) / #P) ^ (1 + δ) := by
  refine cover_step (f := isoTriples) hs hm (by positivity) (by positivity)
    (by linarith) ?_ (fun _ h => hitTwo_cover h)
  intro U hu _
  rw [show (1:ℝ) + (1 + δ) = 2 + δ by ring]
  exact hr.extremal U (card_le_card hu)

theorem Record.touch_one {P S : Finset ℝ²} {δ : ℝ} (hr : Record δ P)
    (hd : 0 < δ) (hd1 : δ < 1) (hs : S ⊆ P) (hm : 0 < #S) :
    (#(hitOne P S) : ℝ) ≤ (256 * #(isoTriples P) : ℝ) * ((#S : ℝ) / #P) ^ δ := by
  rw [show (256:ℝ) * #(isoTriples P) = 16 * (16 * #(isoTriples P) : ℝ) by ring]
  exact cover_step (f := hitTwo P) hs hm (by positivity) hd (by linarith)
    (fun _ hu h => hr.touch_two hd hd1 hu h) (fun _ h => hitOne_cover h)

end Erdos1087

end

-- Adapted from Erdos1087/Axes.lean
section

open Finset AffineSubspace
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

abbrev Axis := AffineSubspace ℝ ℝ²

def axisOf (p : ℝ² × ℝ²) : Axis := perpBisector p.1 p.2
def axes (P : Finset ℝ²) := P.offDiag.image axisOf
def centers (P : Finset ℝ²) (L : Axis) := P.filter fun x => x ∈ L
def bases (P : Finset ℝ²) (L : Axis) := P.offDiag.filter fun p => axisOf p = L
def ends (P : Finset ℝ²) (L : Axis) := (bases P L).image Prod.fst

lemma axis_rank {P : Finset ℝ²} {L : Axis} (hL : L ∈ axes P) :
    Module.finrank ℝ L.direction = 1 := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hL
  have hab : a ≠ b := (mem_offDiag.mp h).2.2
  let : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [axisOf, direction_perpBisector]
  exact Submodule.finrank_orthogonal_span_singleton (n := 1) (sub_ne_zero.mpr hab.symm)

lemma axes_det {P : Finset ℝ²} {L M : Axis} (hl : L ∈ axes P) (hm : M ∈ axes P)
    {p : ℝ² × ℝ²} (hp : p ∈ (centers P L).offDiag)
    (hq : p ∈ (centers P M).offDiag) : L = M := by
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
  obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hq
  have hv : p.1 -ᵥ p.2 ≠ (0 : ℝ²) := sub_ne_zero.mpr hne
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨p.1,(mem_filter.mp ha).2,(mem_filter.mp hc).2⟩
  exact (eq_span_singleton_of_mem_of_finrank_eq_one (axis_rank hl)
    (vsub_mem_direction (mem_filter.mp ha).2 (mem_filter.mp hb).2) hv).trans
    (eq_span_singleton_of_mem_of_finrank_eq_one (axis_rank hm)
    (vsub_mem_direction (mem_filter.mp hc).2 (mem_filter.mp hd).2) hv).symm

lemma bases_inj {P : Finset ℝ²} {L : Axis} (hL : 2 ≤ #(centers P L)) :
    Set.InjOn Prod.fst (bases P L : Set (ℝ² × ℝ²)) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hL
  have ht {a b : ℝ²} (hp : (a,b) ∈ bases P L) (z : ℝ²) (hz : z ∈ centers P L) :
      dist a z = dist b z := by
    have hl := (mem_filter.mp hz).2
    rw [← (mem_filter.mp hp).2] at hl
    exact mem_perpBisector_iff_dist_eq'.mp hl
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  change a = c at he
  subst c
  have hab : a ≠ b := (mem_offDiag.mp (mem_filter.mp hp).1).2.2
  have had : a ≠ d := (mem_offDiag.mp (mem_filter.mp hq).1).2.2
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hxy hab rfl (ht hp x hx).symm (ht hq x hx).symm rfl (ht hp y hy).symm
    (ht hq y hy).symm with h | h
  · exact False.elim (had h.symm)
  · rw [h]

theorem ends_card {P : Finset ℝ²} {L : Axis} (hL : 2 ≤ #(centers P L)) :
    #(ends P L) = #(bases P L) := card_image_of_injOn (bases_inj hL)

/-- Exactly the full product, including collinear triples, in each fiber. -/
theorem axis_fiber (P : Finset ℝ²) (L : Axis) :
    (isoTriples P).filter (fun q => axisOf q.1 = L) = bases P L ×ˢ centers P L := by
  ext q
  constructor
  · intro h
    obtain ⟨ht,hl⟩ := mem_filter.mp h
    obtain ⟨hp,hne,he⟩ := mem_filter.mp ht
    obtain ⟨hab,hx⟩ := mem_product.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hne⟩,hl⟩,
      mem_filter.mpr ⟨hx, hl ▸ (show q.2 ∈ axisOf q.1 from mem_perpBisector_iff_dist_eq.mpr he)⟩⟩
  · intro h
    obtain ⟨hb,hc⟩ := mem_product.mp h
    obtain ⟨hp,hl⟩ := mem_filter.mp hb
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hc
    rw [← hl] at hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hx⟩,
      hne,mem_perpBisector_iff_dist_eq.mp hy⟩,hl⟩

theorem axis_decomposition (P : Finset ℝ²) :
    #(isoTriples P) = ∑ L ∈ axes P, #(bases P L) * #(centers P L) := by
  have hs : ∀ q ∈ isoTriples P, axisOf q.1 ∈ axes P := by
    intro q h
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp h
    have h4 := mem_product.mp (mem_product.mp h1).1
    exact mem_image_of_mem _ (mem_offDiag.mpr ⟨h4.1,h4.2,h2⟩)
  have h := sum_fiberwise_of_maps_to (g := fun q : (ℝ² × ℝ²) × ℝ² => axisOf q.1)
    hs (fun _ => (1 : ℕ))
  simpa only [sum_const, smul_eq_mul, mul_one, axis_fiber, card_product] using h.symm

theorem bases_budget (P : Finset ℝ²) :
    ∑ L ∈ axes P, #(bases P L) = #P * #P - #P := by
  have h := sum_fiberwise_of_maps_to (s := P.offDiag) (t := axes P) (g := axisOf)
    (fun _ h => mem_image_of_mem _ h) (fun _ => (1 : ℕ))
  simpa only [bases, sum_const, smul_eq_mul, mul_one, offDiag_card] using h

theorem centers_budget (P : Finset ℝ²) :
    ∑ L ∈ axes P, #((centers P L).offDiag) ≤ #P * #P - #P := by
  have hd : (axes P : Set Axis).PairwiseDisjoint (fun L => (centers P L).offDiag) := by
    intro L hl M hm hne
    exact disjoint_left.mpr fun _ hp hq => hne (axes_det hl hm hp hq)
  rw [← card_biUnion hd, ← offDiag_card]
  refine card_le_card (fun p hp => ?_)
  obtain ⟨L,_,hl⟩ := mem_biUnion.mp hp
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hl
  exact mem_offDiag.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1,hne⟩

end
end Erdos1087

end

-- Adapted from Erdos1087/Pruning.lean
section

/-! A simultaneous selection of sites and axes for the record argument.
Charge each active axis a fixed fee based on the original configuration.
Maximizing over both choices lets us compare against a vertex deletion
while keeping the active axes fixed. -/
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

def retain (Q : Finset ℝ²) (A : Finset Axis) :=
  (isoTriples Q).filter fun q => axisOf q.1 ∈ A

def fee (P : Finset ℝ²) (t : ℕ) (L : Axis) : ℕ :=
  t * (#(bases P L) + #((centers P L).offDiag))

lemma fee_sum (P : Finset ℝ²) (t : ℕ) :
    ∑ L ∈ axes P, fee P t L ≤ 2 * t * #P ^ 2 := by
  simp only [fee, ← mul_sum, sum_add_distrib, bases_budget]
  have h := centers_budget P
  have hb := Nat.sub_le (#P * #P) #P
  calc
    _ ≤ t * (#P * #P + #P * #P) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hb (h.trans hb))
    _ = _ := by ring

lemma fee_of_small {P Q : Finset ℝ²} (hq : Q ⊆ P) {L : Axis} {t : ℕ} (ht : 2 ≤ t)
    (h : #(centers Q L) < t ∨ #(bases Q L) < t) :
    #(bases Q L) * #(centers Q L) ≤ fee P t L := by
  have hb : bases Q L ⊆ bases P L := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hm
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq h₁,hq h₂,h₃⟩,he⟩
  have hc : centers Q L ⊆ centers P L := filter_subset_filter _ hq
  unfold fee
  by_cases hk : #(centers Q L) < t
  · rw [mul_comm]
    exact Nat.mul_le_mul hk.le ((card_le_card hb).trans (Nat.le_add_right _ _))
  have hk' : 2 ≤ #(centers P L) := ht.trans ((not_lt.mp hk).trans (card_le_card hc))
  have hh : #(centers P L) ≤ #((centers P L).offDiag) := by
    rw [offDiag_card]
    have hh' := Nat.mul_le_mul_right #(centers P L) hk'
    omega
  exact Nat.mul_le_mul (h.resolve_left hk).le
    ((card_le_card hc).trans (hh.trans (Nat.le_add_left _ _)))

lemma retain_all {P Q : Finset ℝ²} (hq : Q ⊆ P) :
    retain Q (axes P) = isoTriples Q := by
  apply filter_true_of_mem
  intro q h
  obtain ⟨hm,hne,_⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hm).1
  exact mem_image_of_mem _ (mem_offDiag.mpr ⟨hq h₁,hq h₂,hne⟩)

lemma retain_sum (Q : Finset ℝ²) (A : Finset Axis) :
    #(retain Q A) = ∑ L ∈ A, #(bases Q L) * #(centers Q L) := by
  rw [retain, ← sum_card_fiberwise_eq_card_filter (isoTriples Q) A
    (fun q => axisOf q.1)]
  exact sum_congr rfl fun L _ => by rw [axis_fiber, card_product]

/-- A finite variational alternative to iterative axis deletion. -/
theorem select_core {P V : Finset ℝ²} (hv : V ⊆ P) {t : ℕ} (ht : 2 ≤ t)
    (d : ℝ) :
    ∃ Q ⊆ V, ∃ A ⊆ axes P,
      (∀ L ∈ A, t ≤ #(centers Q L) ∧ t ≤ #(bases Q L)) ∧
      (∀ R ⊆ Q, (#(retain R A) : ℝ) + d * ((#Q : ℝ) - #R) ≤ #(retain Q A)) ∧
      ((#(isoTriples V) : ℝ) ≤ #(retain Q A) + 2 * t * (#P : ℝ)^2 + d * ((#V : ℝ) - #Q)) := by
  let options := V.powerset ×ˢ (axes P).powerset
  let cost (A : Finset Axis) : ℝ := ∑ L ∈ A, (fee P t L : ℝ)
  let value (p : Finset ℝ² × Finset Axis) : ℝ :=
    #(retain p.1 p.2) - cost p.2 - d * #p.1
  have h0 : (V,axes P) ∈ options := by simp [options]
  obtain ⟨⟨Q,A⟩,hq,hm⟩ := exists_max_image options value ⟨_,h0⟩
  simp only [options, mem_product, mem_powerset] at hq
  let D := A.filter fun L => t ≤ #(centers Q L) ∧ t ≤ #(bases Q L)
  have hd : D ⊆ A := filter_subset _ _
  have hd' := hd.trans hq.2
  have hle : value (Q,A) ≤ value (Q,D) := by
    have hnet (B : Finset Axis) : value (Q,B) =
        (∑ L ∈ B, ((#(bases Q L) : ℝ) * #(centers Q L) - fee P t L)) - d * #Q := by
      simp only [value, cost, retain_sum, Nat.cast_sum, Nat.cast_mul, sum_sub_distrib]
    rw [hnet,hnet,← sum_sdiff hd]
    gcongr
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro L hl
    obtain ⟨hla,hld⟩ := mem_sdiff.mp hl
    have hbad : #(centers Q L) < t ∨ #(bases Q L) < t := by
      by_contra! h
      exact hld (mem_filter.mpr ⟨hla,h⟩)
    apply sub_nonpos.mpr
    exact_mod_cast fee_of_small (hq.1.trans hv) ht hbad
  refine ⟨Q,hq.1,D,hd',fun L hl => (mem_filter.mp hl).2,?_,?_⟩
  · intro R hr
    have hh := (hm (R,D) (mem_product.mpr ⟨mem_powerset.mpr (hr.trans hq.1),
      mem_powerset.mpr hd'⟩)).trans hle
    dsimp only [value] at hh
    linarith
  · have hh := (hm _ h0).trans hle
    dsimp only [value] at hh
    rw [retain_all hv] at hh
    have hf : cost (axes P) ≤ 2 * (t:ℝ) * (#P : ℝ)^2 := by
      unfold cost
      exact_mod_cast fee_sum P t
    have hn : 0 ≤ cost D := by unfold cost; positivity
    linarith

end
end Erdos1087

end

-- Adapted from Erdos1087/Degrees.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

lemma Record.pos {P : Finset ℝ²} {δ : ℝ} (hr : Record δ P) : (0:ℝ) < #P :=
  by exact_mod_cast hr.positive

lemma Record.mass_pos {P : Finset ℝ²} {δ : ℝ} (hr : Record δ P) :
    (0:ℝ) < #(isoTriples P) := (Real.rpow_pos_of_pos hr.pos _).trans hr.above

lemma Record.mass_le {P S : Finset ℝ²} {δ : ℝ} (hr : Record δ P)
    (hd : 0 < δ) (hs : S ⊆ P) :
    (#(isoTriples S) : ℝ) ≤ #(isoTriples P) * ((#S : ℝ) / #P)^2 := by
  have h₁ : (#S:ℝ) / #P ≤ 1 := (div_le_one hr.pos).mpr (by exact_mod_cast card_le_card hs)
  refine (hr.extremal S (card_le_card hs)).trans (mul_le_mul_of_nonneg_left ?_ hr.mass_pos.le)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (by positivity) h₁ (by norm_num; linarith)
    (by intros; linarith)

lemma degree_sum (P : Finset ℝ²) :
    ∑ x ∈ P, #(hitOne P {x}) ≤ 3 * #(isoTriples P) := by
  simp only [hitOne, card_filter]
  rw [sum_comm, mul_comm 3, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q _ => ?_
  rw [← card_filter]
  have h : #({q.1.1,q.1.2,q.2} : Finset ℝ²) ≤ 3 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    rw [card_singleton]
  refine le_trans (card_le_card ?_) h
  intro x hx
  simpa only [mem_insert, mem_singleton, eq_comm (a := x)] using (mem_filter.mp hx).2

lemma loss_hit {P H : Finset ℝ²} :
    #(isoTriples P) ≤ #(isoTriples (P \ H)) + #(hitOne P H) := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro q h
  by_cases hx : q.1.1 ∈ H ∨ q.1.2 ∈ H ∨ q.2 ∈ H
  · exact mem_union_right _ (mem_filter.mpr ⟨h,hx⟩)
  push Not at hx
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨h3,h4⟩ := mem_product.mp h1
  obtain ⟨ha,hb⟩ := mem_product.mp h3
  exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_sdiff.mpr ⟨ha,hx.1⟩,mem_sdiff.mpr ⟨hb,hx.2.1⟩⟩,mem_sdiff.mpr ⟨h4,hx.2.2⟩⟩,h2⟩)

theorem remove_high {P : Finset ℝ²} {δ b : ℝ} (hr : Record δ P) (hd : 0 < δ) (h1 : δ < 1)
    (hb : 0 < b) :
    ∃ V ⊆ P, (∀ x ∈ V, (#(hitOne P {x}) : ℝ) * #P * b ≤ 3 * #(isoTriples P)) ∧
      (#(isoTriples P) : ℝ) ≤ #(isoTriples V) + (256 * #(isoTriples P) : ℝ) * b ^ δ := by
  let H := P.filter fun x =>
    3 * (#(isoTriples P):ℝ) < (#(hitOne P {x}) : ℝ) * #P * b
  have hh : H ⊆ P := filter_subset _ _
  refine ⟨P \ H, sdiff_subset, ?_, ?_⟩
  · intro x hx
    exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · have hsum : (#H : ℝ) * (3 * #(isoTriples P) : ℝ) ≤
        (3 * #(isoTriples P) : ℝ) * #P * b := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (s := H) (fun x hx => (mem_filter.mp hx).2.le)).trans ?_
      rw [← sum_mul, ← sum_mul, ← Nat.cast_sum]
      have hs := (sum_le_sum_of_subset hh (f := fun x => #(hitOne P {x}))).trans (degree_sum P)
      gcongr
      exact_mod_cast hs
    have hsmall : (#H : ℝ) / #P ≤ b := by
      apply (div_le_iff₀ hr.pos).mpr
      apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 3) hr.mass_pos)
      exact hsum.trans (le_of_eq (by ring))
    have hnat := Nat.cast_le (α := ℝ) |>.mpr (loss_hit (P := P) (H := H))
    rw [Nat.cast_add] at hnat
    refine hnat.trans (add_le_add_right ?_ _)
    rcases Nat.eq_zero_or_pos #H with hz | hpos
    · have hm : hitOne P H = ∅ := by simp [card_eq_zero.mp hz,hitOne]
      rw [hm, card_empty, Nat.cast_zero]
      positivity
    exact (hr.touch_one hd h1 hh hpos).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hsmall hd.le) (by positivity))

end
end Erdos1087

end

-- Adapted from Erdos1087/Core.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

/-- A retained configuration with explicit quantitative estimates.
The underlying triple count is ordered throughout. -/
structure Core (P Q : Finset ℝ²) (A : Finset Axis) (t : ℕ) (b : ℝ) : Prop where
  sub : Q ⊆ P
  axes_sub : A ⊆ axes P
  large : ∀ L ∈ A, t ≤ #(centers Q L) ∧ t ≤ #(ends Q L)
  upper : ∀ x ∈ Q, (#(hitOne P {x}) : ℝ) * #P * b ≤ 3 * #(isoTriples P)
  sites : 31 * #P ≤ 32 * #Q
  mass : 31 * #(isoTriples P) ≤ 32 * #(retain Q A)
  delete : ∀ R ⊆ Q, (#(retain R A) : ℝ) +
    ((#(isoTriples P) : ℝ) / #P / 4) * ((#Q : ℝ) - #R) ≤ #(retain Q A)

lemma retain_bound {P R : Finset ℝ²} {δ : ℝ} (hr : Record δ P) (hd : 0 < δ)
    (hs : R ⊆ P) (A : Finset Axis) :
    (#(retain R A) : ℝ) ≤ #(isoTriples P) * ((#R : ℝ) / #P)^2 :=
  (Nat.cast_le.mpr (card_filter_le _ _)).trans (hr.mass_le hd hs)

theorem Record.core {P : Finset ℝ²} {δ b : ℝ} {t : ℕ} (hr : Record δ P)
    (hd : 0 < δ) (hd1 : δ < 1) (hb : 0 < b) (hb' : b ^ δ ≤ 1 / 32768)
    (ht : 2 ≤ t) (ht' : 256 * (t:ℝ) * (#P : ℝ)^2 ≤ #(isoTriples P)) :
    ∃ Q A, Core P Q A t b := by
  obtain ⟨V,hV,hv,hbulk⟩ := remove_high hr hd hd1 hb
  let W : ℝ := #(isoTriples P)
  let n : ℝ := #P
  have hw : 0 < W := hr.mass_pos
  have hn : 0 < n := hr.pos
  obtain ⟨Q,hQ,A,hA,hl,hdlt,hcost⟩ := select_core hV ht (W / n / 4)
  have hs := hQ.trans hV
  have ha : ∀ L ∈ A, t ≤ #(centers Q L) ∧ t ≤ #(ends Q L) := by
    intro L hL
    rw [ends_card (ht.trans (hl L hL).1)]
    exact hl L hL
  let x := (#Q : ℝ) / n
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_card hs))
  have hvn : (#V:ℝ) ≤ n := Nat.cast_le.mpr (card_le_card hV)
  have hu : (#(retain Q A) : ℝ) ≤ W * x := by
    refine (retain_bound hr hd hs A).trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    change x ^ 2 ≤ x
    nlinarith
  have hm : W ≤ (#(retain Q A) : ℝ) + W / 64 + W * (1-x) / 4 := by
    have he : W / n / 4 * ((#V : ℝ) - #Q) ≤ W * (1-x) / 4 := by
      refine (mul_le_mul_of_nonneg_left (show (#V:ℝ) - #Q ≤ n - #Q by linarith) (by positivity :
        (0:ℝ) ≤ W / n / 4)).trans ?_
      exact le_of_eq (by unfold x; field_simp)
    have hb0 := mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 256 * W by positivity)
    change W ≤ (#(isoTriples V) : ℝ) + 256 * W * b ^ δ at hbulk
    change 256 * (t:ℝ) * n^2 ≤ W at ht'
    change (#(isoTriples V) : ℝ) ≤ #(retain Q A) + 2 * t * n^2 +
      W / n / 4 * ((#V:ℝ) - #Q) at hcost
    linarith
  have hx : 31 ≤ 32 * x := by
    apply le_of_mul_le_mul_left _ hw
    linarith
  have hnq : 31 * n ≤ 32 * (#Q : ℝ) := by
    rw [show x = (#Q:ℝ) / n from rfl, ← mul_div_assoc, le_div_iff₀ hn] at hx
    exact hx
  have hrq : 31 * W ≤ 32 * (#(retain Q A) : ℝ) := by linarith
  refine ⟨Q,A,hs,hA,ha,fun x h => hv x (hQ h),?_,?_,hdlt⟩
  · unfold n at hnq
    exact_mod_cast hnq
  · unfold W at hrq
    exact_mod_cast hrq

end
end Erdos1087

end

-- Adapted from Erdos1087/Cut.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

/-- Counting crossing triples by subtracting both internal counts.
The normalization uses the original population, not the retained one. -/
theorem Core.cut {P Q C : Finset ℝ²} {A : Finset Axis} {t : ℕ} {b δ : ℝ}
    (h : Core P Q A t b) (hr : Record δ P) (hd : 0 < δ)
    (hc : C ⊆ Q) (hhalf : 2 * #C ≤ #Q) :
    (#(retain C A) : ℝ) + #(retain (Q \ C) A) +
      #(isoTriples P) * ((#C : ℝ) / #P) / 8 ≤ #(retain Q A) := by
  let a := (#C : ℝ) / #P
  let w : ℝ := #(isoTriples P)
  have hw : 0 < w := hr.mass_pos
  have hp := hr.pos
  have ha : 0 ≤ a := by unfold a; positivity
  have hhalf' : a ≤ 1/2 := by
    rw [show a = (#C:ℝ) / #P from rfl, div_le_iff₀ hp]
    have hh : 2 * (#C : ℝ) ≤ #P := by exact_mod_cast hhalf.trans (card_le_card h.sub)
    linarith
  have hleft : (#(retain C A) : ℝ) ≤ w * a^2 := retain_bound hr hd (hc.trans h.sub) A
  have hsub : (#(Q \ C):ℝ) = (#Q:ℝ) - #C := by
    rw [card_sdiff_of_subset hc, Nat.cast_sub (card_le_card hc)]
  have hde := h.delete (Q \ C) sdiff_subset
  rw [hsub, sub_sub_cancel] at hde
  have hdel : (#(retain (Q \ C) A) : ℝ) + w * a / 4 ≤ #(retain Q A) := by
    rw [show w * a / 4 = w / #P / 4 * (#C : ℝ) by unfold a; ring]
    exact hde
  change _ + w * a / 8 ≤ _
  by_cases ha' : a ≤ 1/8
  · have hh := mul_le_mul_of_nonneg_left ha' (mul_nonneg hw.le ha)
    linarith
  have hrem : (#(Q \ C) : ℝ) / #P ≤ 1 - a := by
    rw [hsub, div_le_iff₀ hp]
    have hu : (#Q:ℝ) ≤ #P := by exact_mod_cast card_le_card h.sub
    have he : a * #P = (#C:ℝ) := div_mul_cancel₀ _ hp.ne'
    linarith
  have hright : (#(retain (Q \ C) A) : ℝ) ≤ w * (1-a)^2 := by
    refine (retain_bound hr hd (sdiff_subset.trans h.sub) A).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrem 2) hw.le
  have hmass : 31 * (#(isoTriples P):ℝ) ≤ 32 * (#(retain Q A) : ℝ) := by
    exact_mod_cast h.mass
  change 31 * w ≤ _ at hmass
  have he := mul_le_mul_of_nonneg_left hhalf' (mul_nonneg hw.le ha)
  have he' := mul_le_mul_of_nonneg_left (le_of_not_ge ha') hw.le
  linarith

theorem Core.axis_count {P Q : Finset ℝ²} {A : Finset Axis} {t : ℕ} {b : ℝ}
    (h : Core P Q A t b) (ht : 2 ≤ t) :
    #(retain Q A) = ∑ L ∈ A, #(ends Q L) * #(centers Q L) := by
  rw [retain_sum]
  exact sum_congr rfl fun L hl => by rw [ends_card (ht.trans (h.large L hl).1)]

theorem Core.axis_disjoint {Q : Finset ℝ²} {L : Axis} :
    Disjoint (centers Q L) (ends Q L) := by
  apply disjoint_left.mpr
  intro x hx he
  obtain ⟨⟨a,b⟩,hb,rfl⟩ := mem_image.mp he
  obtain ⟨hab,hl⟩ := mem_filter.mp hb
  have hne : a ≠ b := (mem_offDiag.mp hab).2.2
  have h := (mem_filter.mp hx).2
  rw [← hl] at h
  have hd : dist a a = dist a b := AffineSubspace.mem_perpBisector_iff_dist_eq.mp h
  rw [dist_self, eq_comm, dist_eq_zero] at hd
  exact hne hd

end
end Erdos1087

end

-- Adapted from Erdos1087/Transfer.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ArithmeticSequence.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Only the independent transfer section is used. Import Mathlib directly.
-/

namespace OAI
universe u1 u2 u3 u4 u5 u6 u7 u8 u9
/- Algebraic representation of the finite rational polynomial pattern of a
   real configuration in a number field. -/

noncomputable section

namespace WeakPinned.Transfer
open MvPolynomial

/-- A system of rational polynomial equations with a complex solution has an
    algebraic solution. No finite set assumption on the equations is needed. -/
theorem equations {ι : Type u1} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) :
    ∃ y : ι → AlgebraicClosure ℚ, ∀ p ∈ S, aeval y p = 0 := by
  let I : Ideal (MvPolynomial ι ℚ) := vanishingIdeal ℚ {x}
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial ι ℚ) ∈ I := by rw [h]; trivial
    have hz := (mem_vanishingIdeal_singleton_iff x 1).mp h1
    simp at hz
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨y, fun p hp => ?_⟩
  apply (mem_vanishingIdeal_singleton_iff y p).mp
  rw [← hy]
  exact hIM ((mem_vanishingIdeal_singleton_iff x p).mpr (hx p hp))

/-- Simultaneous equations and finitely many inequations transfer to algebraic
    coordinates. The inverse-variable equation enforces every inequation. -/
theorem equations_and_inequations {ι : Type u2} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) (hT : ∀ p ∈ T, aeval x p ≠ 0) :
    ∃ y : ι → AlgebraicClosure ℚ,
      (∀ p ∈ S, aeval y p = 0) ∧ (∀ p ∈ T, aeval y p ≠ 0) := by
  let q : MvPolynomial ι ℚ := ∏ p ∈ T, p
  let r : MvPolynomial (Option ι) ℚ := X none * rename some q - 1
  let S' : Set (MvPolynomial (Option ι) ℚ) := (rename some) '' S ∪ {r}
  let x' : Option ι → ℂ := fun j => j.elim (aeval x q)⁻¹ x
  have hq : aeval x q ≠ 0 := by
    simpa [q] using Finset.prod_ne_zero_iff.mpr hT
  have hl (p : MvPolynomial ι ℚ) : aeval x' (rename some p) = aeval x p := by
    simp [aeval_rename, Function.comp_def, x']
  have hx' : ∀ p ∈ S', aeval x' p = 0 := by
    intro p hp
    rcases hp with ⟨p, hp, rfl⟩ | rfl
    · rw [hl]
      exact hx p hp
    · simp [r, hl, x', hq]
  obtain ⟨y', hy'⟩ := equations S' x' hx'
  let y : ι → AlgebraicClosure ℚ := fun i => y' (some i)
  have hl' (p : MvPolynomial ι ℚ) : aeval y' (rename some p) = aeval y p := by
    simp [aeval_rename, Function.comp_def, y]
  refine ⟨y, ?_, ?_⟩
  · intro p hp
    rw [← hl']
    exact hy' _ (Or.inl ⟨p, hp, rfl⟩)
  · have hr := hy' r (Or.inr rfl)
    have hq' : aeval y q ≠ 0 := by
      intro hz
      simp [r, hl', hz] at hr
    have hprod : (∏ p ∈ T, aeval y p) ≠ 0 := by simpa [q] using hq'
    exact Finset.prod_ne_zero_iff.mp hprod

/-- The algebraic realization lies in a single number field generated by its
    finitely many coordinates. The field is not fixed in advance. -/
theorem numberField_pattern {ι : Type u3} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) (hT : ∀ p ∈ T, aeval x p ≠ 0) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : ι → K, (∀ p ∈ S, aeval y p = 0) ∧ (∀ p ∈ T, aeval y p ≠ 0) := by
  obtain ⟨y, hy, hTy⟩ := equations_and_inequations S T x hx hT
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have : Finite (Set.range y) := (Set.finite_range y).to_subtype
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  have hfd : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  have hnf : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  let z : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨i, rfl⟩⟩
  have he (p : MvPolynomial ι ℚ) : K.val (aeval z p) = aeval y p :=
    comp_aeval_apply z K.val p
  refine ⟨K, hnf, z, ?_, ?_⟩
  · intro p hp
    apply K.val.injective
    change K.val (aeval z p) = K.val 0
    rw [he, map_zero, hy p hp]
  · intro p hp hz
    apply hTy p hp
    rw [← he, hz, map_zero]

/-- Preservation of an arbitrary finite zero-pattern, simultaneously, in one
    number field. In particular this preserves all selected equalities exactly. -/
theorem numberField_zero_pattern {ι : Type u4} [Finite ι]
    (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : ι → K, ∀ p ∈ T, aeval y p = 0 ↔ aeval x p = 0 := by
  classical
  let S : Set (MvPolynomial ι ℚ) := {p | p ∈ T ∧ aeval x p = 0}
  let U := T.filter (fun p => aeval x p ≠ 0)
  obtain ⟨K, hK, y, hy, hUy⟩ := numberField_pattern S U x
    (fun _ hp => hp.2) (fun p hp => (Finset.mem_filter.mp hp).2)
  refine ⟨K, hK, y, fun p hp => ⟨?_, ?_⟩⟩
  · intro h
    by_contra h'
    exact hUy p (Finset.mem_filter.mpr ⟨hp, h'⟩) h
  · intro h
    exact hy p ⟨hp, h⟩

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Complexified variables; the extra variable forces a square root of -1
    into the field, so every archimedean place is complex. -/
abbrev Variables (ι : Type u5) := Option (Bool × ι)

def secondCoord (b : Bool) (z : Plane) : ℂ :=
  if b then ⟨z 0, -z 1⟩ else ⟨z 0, z 1⟩

def complexAssignment {ι : Type u6} (x : ι → Plane) : Variables ι → ℂ :=
  fun j => j.elim Complex.I (fun bi => secondCoord bi.1 (x bi.2))

def distancePoly {ι : Type u7} (a b : ι) : MvPolynomial (Variables ι) ℚ :=
  (X (some (false, a)) - X (some (false, b))) *
  (X (some (true, a)) - X (some (true, b)))

lemma eval_distancePoly {ι : Type u8} (x : ι → Plane) (a b : ι) :
    aeval (complexAssignment x) (distancePoly a b) = ((dist (x a) (x b)) ^ 2 : ℝ) := by
  simp only [distancePoly, map_mul, map_sub, aeval_X, complexAssignment,
    Option.elim_some, secondCoord, Bool.false_eq_true, reduceIte]
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  apply Complex.ext <;> simp [-Complex.ofReal_pow] <;> ring

/-- Every finite real planar configuration has a faithful number-field model
    for BOTH distance factors. The real configuration is not restricted or
    replaced: the exact equality pattern of ALL its distances is retained.
    The factorization at every place does not require conjugacy in the new field. -/
theorem planar_factor_model {ι : Type u9} [Finite ι]
    (x : ι → Plane) (hx : Function.Injective x) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ (ii : K) (Z₁ Z₂ : ι → K), ii ^ 2 = -1 ∧
        Function.Injective Z₁ ∧ Function.Injective Z₂ ∧
        ∀ a b c d, (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) =
          (Z₁ c - Z₁ d) * (Z₂ c - Z₂ d) ↔ dist (x a) (x b) = dist (x c) (x d) := by
  classical
  let := Fintype.ofFinite ι
  let D := @distancePoly ι
  let root : MvPolynomial (Variables ι) ℚ := X none ^ 2 + 1
  let pairs := Finset.univ.image (fun t : ι × ι => D t.1 t.2)
  let quadruples := Finset.univ.image (fun t : (ι × ι) × (ι × ι) =>
    D t.1.1 t.1.2 - D t.2.1 t.2.2)
  let T := pairs ∪ quadruples ∪ {root}
  obtain ⟨K, hK, y, hy⟩ := numberField_zero_pattern T (complexAssignment x)
  let Z₁ : ι → K := fun a => y (some (false, a))
  let Z₂ : ι → K := fun a => y (some (true, a))
  have he (a b : ι) : aeval y (D a b) = (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) := by
    simp [D, distancePoly, Z₁, Z₂]
  have hp (a b : ι) : D a b ∈ T := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, rfl⟩
  have h0 (a b : ι) : (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) = 0 ↔ a = b := by
    rw [← he, hy _ (hp a b), eval_distancePoly]
    simp [hx.eq_iff]
  have hdist (a b c d : ι) : D a b - D c d ∈ T := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨((a,b),(c,d)), Finset.mem_univ _, rfl⟩
  have hroot : y none ^ 2 + 1 = 0 := by
    have hm : root ∈ T := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
    have hc : aeval (complexAssignment x) root = 0 := by
      simp [root, complexAssignment, Complex.I_sq]
    simpa [root] using (hy root hm).mpr hc
  refine ⟨K, hK, y none, Z₁, Z₂, eq_neg_of_add_eq_zero_left hroot, ?_, ?_, ?_⟩
  · intro a b hab
    apply (h0 a b).mp
    rw [hab, sub_self, zero_mul]
  · intro a b hab
    apply (h0 a b).mp
    rw [hab, sub_self, mul_zero]
  · intro a b c d
    rw [← he, ← he]
    have h := hy _ (hdist a b c d)
    rw [map_sub, sub_eq_zero, map_sub, sub_eq_zero, eval_distancePoly,
      eval_distancePoly, Complex.ofReal_inj] at h
    exact h.trans (sq_eq_sq₀ dist_nonneg dist_nonneg)

end WeakPinned.Transfer
end
end OAI

end

-- Adapted from Erdos1087/Models.lean
section

open Filter Finset Asymptotics
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section

def threshold (δ : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ) ^ (δ / 2)⌋₊

/-- A pruned record with an arithmetic realization on the surviving sites.
There are no restrictions on which axes occur, on collinear triples, or on
individual edge densities beyond what follows from the data. -/
structure Model (δ b : ℝ) where
  P : Finset ℝ²
  Q : Finset ℝ²
  A : Finset Axis
  record : Record δ P
  grow : 256 ≤ (#P : ℝ) ^ (δ / 2)
  active : Core P Q A (threshold δ #P) b
  K : IntermediateField ℚ (AlgebraicClosure ℚ)
  field : NumberField K
  i : K
  Z₁ : Q → K
  Z₂ : Q → K
  root : i ^ 2 = -1
  inj₁ : Function.Injective Z₁
  inj₂ : Function.Injective Z₂
  pattern : ∀ a b c d, (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) =
    (Z₁ c - Z₁ d) * (Z₂ c - Z₂ d) ↔ dist (a:ℝ²) b = dist (c:ℝ²) d

theorem Model.threshold_ge {δ b : ℝ} (m : Model δ b) :
    256 ≤ threshold δ #m.P := Nat.le_floor (by norm_num; exact m.grow)

def LargeModels (δ b : ℝ) : Prop := ∀ N : ℕ, ∃ m : Model δ b, N < #m.P

lemma grow_eventually {δ : ℝ} (hd : 0 < δ) (C : ℝ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → C ≤ (n : ℝ) ^ (δ / 2) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp (hn.eventually (eventually_ge_atTop C))

lemma scale_identity {δ n : ℝ} (hn : 0 < n) :
    n ^ (2 + δ) = n ^ (δ / 2) * n ^ (δ / 2) * n ^ 2 := by
  rw [← Real.rpow_add hn, ← Real.rpow_natCast, ← Real.rpow_add hn]
  congr 1
  push_cast
  ring

lemma Record.threshold_cost {P : Finset ℝ²} {δ : ℝ} (h : Record δ P)
    (hg : 256 ≤ (#P:ℝ) ^ (δ / 2)) :
    256 * (threshold δ #P : ℝ) * (#P : ℝ)^2 ≤ #(isoTriples P) := by
  refine le_trans ?_ h.above.le
  rw [scale_identity h.pos]
  have he : (threshold δ #P : ℝ) ≤ (#P:ℝ) ^ (δ / 2) :=
    Nat.floor_le (by positivity)
  gcongr

theorem largeModels_of_failure (hf : ¬ Target) :
    ∃ δ b : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < b ∧ LargeModels δ b := by
  obtain ⟨δ,hd,hd',hbig⟩ := largeRecords_of_failure hf
  let b := (1 / 32768 : ℝ) ^ δ⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ^ δ ≤ 1 / 32768 := by
    unfold b
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hd.ne', Real.rpow_one]
  obtain ⟨M,hm⟩ := grow_eventually hd 256
  refine ⟨δ,b,hd,hd',hb,?_⟩
  intro N
  obtain ⟨P,hp,hr⟩ := hbig (max N M)
  have hg := hm #P ((le_max_right _ _).trans hp.le)
  have ht : 2 ≤ threshold δ #P := Nat.le_floor (by push_cast; linarith)
  obtain ⟨Q,A,ha⟩ := hr.core hd hd' hb hb' ht (hr.threshold_cost hg)
  obtain ⟨K,hK,i,Z₁,Z₂,hi,h₁,h₂,he⟩ :=
    OAI.WeakPinned.Transfer.planar_factor_model (fun x : Q => (x : ℝ²)) Subtype.val_injective
  exact ⟨⟨P,Q,A,hr,hg,ha,K,hK,i,Z₁,Z₂,hi,h₁,h₂,he⟩,(le_max_left _ _).trans_lt hp⟩

theorem no_largeRecords_of_target (ht : Target) {δ : ℝ} (hd : 0 < δ) :
    ¬ LargeRecords δ := by
  obtain ⟨C,N,_,h⟩ := wedgeBound_of_target ht (δ/2) (by positivity)
  obtain ⟨M,hm⟩ := grow_eventually hd C
  intro hr
  obtain ⟨P,hp,hrec⟩ := hr (max N M)
  have hl := h P ((le_max_left _ _).trans hp.le)
  have hg := hm #P ((le_max_right _ _).trans hp.le)
  have he : (#P:ℝ) ^ (2 + δ) =
      (#P:ℝ) ^ (δ / 2) * (#P:ℝ) ^ (2 + δ / 2) := by
    rw [← Real.rpow_add hrec.pos]
    congr 1
    ring
  have ht' := hrec.above
  rw [he] at ht'
  exact (not_lt.mpr (hl.trans (mul_le_mul_of_nonneg_right hg (by positivity)))) ht'

/-- Uniform obstruction proved in Solution.lean. -/
def NoLargeModels : Prop :=
  ∀ δ b : ℝ, 0 < δ → δ < 1 → 0 < b → ¬ LargeModels δ b

theorem target_iff_noLargeModels : Target ↔ NoLargeModels := by
  constructor
  · intro ht δ b hd _ _ hm
    apply no_largeRecords_of_target ht hd
    intro N
    obtain ⟨m,hp⟩ := hm N
    exact ⟨m.P,hp,m.record⟩
  · intro hn
    by_contra hf
    obtain ⟨δ,b,hd,hd',hb,h⟩ := largeModels_of_failure hf
    exact hn δ b hd hd' hb h

theorem erdos_1087_of_noLargeModels (h : NoLargeModels) :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) :=
  target_iff_noLargeModels.mpr h

end
end Erdos1087

end

-- Adapted from Erdos1087/Shells.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section

def shell (P : Finset ℝ²) (x : ℝ²) (r : ℝ) := P.filter fun y => dist x y = r

def radii (P : Finset ℝ²) := (P ×ˢ P).image fun q => dist q.1 q.2

theorem shell_moment {C P : Finset ℝ²} (hc : C ⊆ P) :
    (∑ x ∈ C, ∑ d ∈ radii P, #(shell C x d)^2) = #(isoTriples C) + #C ^ 2 := by
  rw [← pinned_collision_count]
  refine sum_congr rfl fun x hx => ?_
  refine (collision_count C (dist x) (radii P) ?_).symm
  exact fun y hy => mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hc hx,hc hy⟩,rfl⟩

theorem shell_first {C P : Finset ℝ²} (hc : C ⊆ P) (x : ℝ²) (hx : x ∈ P) :
    (∑ d ∈ radii P, #(shell C x d)) = #C := by
  unfold shell
  rw [sum_card_fiberwise_eq_card_filter]
  refine congrArg card (filter_true_of_mem ?_)
  intro y hy
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hc hy⟩,rfl⟩

theorem shell_count (P : Finset ℝ²) :
    (∑ x ∈ P, ∑ d ∈ radii P, #(shell P x d) * (#(shell P x d) - 1)) = #(isoTriples P) := by
  have h : ∀ k : ℕ, k*(k-1) + k = k^2 := by
    intro k
    cases k with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one]; ring
  apply Nat.add_right_cancel (m := #P ^ 2)
  have hs : (∑ x ∈ P, ∑ d ∈ radii P, #(shell P x d)) = #P ^ 2 := by
    rw [sum_congr rfl (shell_first (Subset.refl P)),sum_const,smul_eq_mul,sq]
  rw [← shell_moment (Subset.refl P)]
  rw [← hs, ← sum_add_distrib]
  simp only [← sum_add_distrib,h]

theorem weighted_shell_moment {P C : Finset ℝ²} (hc : C ⊆ P) :
    (∑ x ∈ C, ∑ d ∈ radii P,
      (#(shell P x d) : ℝ) * ((#(shell P x d) : ℝ) - 1) *
      ((#(shell C x d) : ℝ) / #(shell P x d)) ^ 2) ≤
    (#(isoTriples C) : ℝ) + (#C : ℝ)^2 := by
  have he := congrArg (fun n : ℕ => (n:ℝ)) (shell_moment hc)
  push_cast at he
  rw [← he]
  refine sum_le_sum fun x _ => sum_le_sum fun d _ => ?_
  generalize (#(shell C x d) : ℝ) = u
  rcases Nat.eq_zero_or_pos #(shell P x d) with h | h
  · simp [h,sq_nonneg]
  have hh : (0:ℝ) < #(shell P x d) := by exact_mod_cast h
  field_simp
  nlinarith [sq_nonneg u]

end
end Erdos1087

end

-- Adapted from Erdos1087/Conditioning.lean
section

/-! Distinct-pair normalization for arbitrary atom weights, including the
tilted laws on both sides of each retained axis. -/
open Finset
namespace Erdos1087
noncomputable section
variable {α : Type*} [DecidableEq α]

structure Law (B : Finset α) (s : ℝ) where
  w : α → ℝ
  low : ∀ x ∈ B, 0 ≤ w x
  high : ∀ x ∈ B, w x ≤ s
  total : ∑ x ∈ B, w x = 1

variable {B : Finset α} {s : ℝ}

def pairsWeight (p : α → ℝ) (S : Finset α) : ℝ :=
  ∑ q ∈ S.offDiag, p q.1 * p q.2

lemma pairsWeight_eq (p : α → ℝ) (S : Finset α) :
    pairsWeight p S = (∑ x ∈ S, p x)^2 - ∑ x ∈ S, p x ^ 2 := by
  have h : Disjoint S.diag S.offDiag := by
    apply disjoint_left.mpr
    exact fun _ hq hr => (mem_offDiag.mp hr).2.2 (mem_diag.mp hq).2
  have hs := sum_union (f := fun q : α × α => p q.1 * p q.2) h
  rw [diag_union_offDiag, sum_product] at hs
  have hd : (∑ q ∈ S.diag, p q.1 * p q.2) = ∑ x ∈ S, p x ^ 2 := by
    refine sum_bij' (fun q _ => q.1) (fun x _ => (x,x)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      exact (mem_diag.mp hq).1
    · intro x hx
      exact mem_diag.mpr ⟨hx,rfl⟩
    · rintro ⟨x,y⟩ hq
      have hxy : x = y := (mem_diag.mp hq).2
      simp [hxy]
    · intros; rfl
    · rintro ⟨x,y⟩ hq
      have hxy : x = y := (mem_diag.mp hq).2
      simp [hxy,sq]
  rw [hd] at hs
  simp only [← mul_sum, ← sum_mul] at hs
  unfold pairsWeight
  rw [sq]
  linarith

namespace Law
variable (p : Law B s)

def mass (C : Finset α) := ∑ x ∈ B ∩ C, p.w x

def distinctMass (C : Finset α) :=
  pairsWeight p.w (B ∩ C) / pairsWeight p.w B

theorem mass_range (C : Finset α) : 0 ≤ p.mass C ∧ p.mass C ≤ 1 := by
  unfold mass
  refine ⟨sum_nonneg fun x h => p.low x (mem_inter.mp h).1, ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun x h _ => p.low x h)).trans p.total.le

omit [DecidableEq α] in
lemma diagonal (S : Finset α) (hS : S ⊆ B) :
    ∑ x ∈ S, p.w x ^ 2 ≤ s * ∑ x ∈ S, p.w x := by
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (p.high x (hS hx)) (p.low x (hS hx))

lemma denom : 1 - s ≤ pairsWeight p.w B ∧ pairsWeight p.w B ≤ 1 := by
  have h := p.diagonal B Subset.rfl
  rw [pairsWeight_eq, p.total, one_pow]
  rw [p.total, mul_one] at h
  exact ⟨by linarith, sub_le_self _ (by positivity)⟩

lemma numerator (C : Finset α) : 0 ≤ pairsWeight p.w (B ∩ C) := by
  apply sum_nonneg
  intro q hq
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hq
  exact mul_nonneg (p.low _ (mem_inter.mp ha).1) (p.low _ (mem_inter.mp hb).1)

theorem distinct_bounds (hs : s ≤ 1 / 2) (C : Finset α) :
    0 ≤ p.distinctMass C ∧
    p.mass C ^ 2 - s * p.mass C ≤ p.distinctMass C ∧
    p.distinctMass C ≤ p.mass C ^ 2 + 2 * s * p.mass C := by
  obtain ⟨hl,hu⟩ := p.denom
  obtain ⟨h0,h1⟩ := p.mass_range C
  have hs0 : 0 ≤ s := by linarith
  have hd : 0 < pairsWeight p.w B := by linarith
  refine ⟨div_nonneg (p.numerator C) hd.le,?_,?_⟩
  · have h := p.diagonal (B ∩ C) inter_subset_left
    have hle := le_div_self (p.numerator C) hd hu
    refine le_trans ?_ hle
    rw [pairsWeight_eq]
    unfold mass
    linarith
  · apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ p.mass C ^ 2 := by rw [pairsWeight_eq]; exact sub_le_self _ (by positivity)
      _ ≤ (p.mass C ^ 2 + 2 * s * p.mass C) * (1-s) := by
        have ht := mul_le_mul_of_nonneg_left (show p.mass C + 2*s ≤ 2 by linarith)
          (mul_nonneg hs0 h0)
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Law

/-- Negative part of the two-sided discrepancy. The two bounds correspond
to the two regimes of the small-cell argument. -/
def negPart (u v D E : ℝ) := max (2*u*v-D-E) 0

lemma negative_estimate {u v D E s : ℝ} (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hdu : u^2 - s*u ≤ D) (hev : v^2 - s*v ≤ E) :
    negPart u v D E ≤ 2*u*v ∧ negPart u v D E ≤ s*(u+v) := by
  refine ⟨max_le (by linarith) (by positivity),max_le ?_ (by positivity)⟩
  nlinarith [sq_nonneg (u-v)]

lemma negative_large {u v D E s ε : ℝ} (hs : 0 ≤ s) (hε : 2*s ≤ ε)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hdu : u^2 - s*u ≤ D) (hev : v^2 - s*v ≤ E)
    (hbig : ε ≤ max u v) : ε * negPart u v D E ≤ 4*s*(D+E) := by
  have hn := (negative_estimate hs hu hv hd he hdu hev).2
  have ht : ε * (u+v) ≤ 4*(D+E) := by
    rcases le_total u v with h | h
    · rw [max_eq_right h] at hbig
      nlinarith [mul_le_mul_of_nonneg_right hbig (add_nonneg hu hv),
        mul_le_mul_of_nonneg_right (hε.trans hbig) hv, mul_le_mul_of_nonneg_right h hv]
    · rw [max_eq_left h] at hbig
      nlinarith [mul_le_mul_of_nonneg_right hbig (add_nonneg hu hv),
        mul_le_mul_of_nonneg_right (hε.trans hbig) hu, mul_le_mul_of_nonneg_right h hu]
  linarith [mul_le_mul_of_nonneg_left ht hs,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ ε by linarith)]

end
end Erdos1087

end

-- Adapted from Erdos1087/Tilt.lean
section

/-! Tilting on a finite support and extracting a quantitative linear test
from two quadratic comparisons. All weights are defined before choosing
the test cell C. -/
open Finset
namespace Erdos1087
noncomputable section
variable {α : Type*} [DecidableEq α] {B : Finset α} {t : ℕ}

def normalizer (B : Finset α) (g : α → ℝ) : ℝ := ∑ x ∈ B, (2 + g x)

omit [DecidableEq α] in
theorem normalizer_bounds {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1) :
    (#B : ℝ) ≤ normalizer B g ∧ normalizer B g ≤ 3 * #B := by
  have hlo : (∑ _x ∈ B, (1:ℝ)) ≤ normalizer B g := by
    exact sum_le_sum fun x hx => by linarith [(abs_le.mp (hg x hx)).1]
  have hhi : normalizer B g ≤ ∑ _x ∈ B, (3:ℝ) := by
    exact sum_le_sum fun x hx => by linarith [(abs_le.mp (hg x hx)).2]
  simpa only [sum_const,nsmul_eq_mul,mul_one,mul_comm (3:ℝ)] using And.intro hlo hhi

def tiltedLaw {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) : Law B (3 / t) where
  w x := (2 + g x) / normalizer B g
  low x hx := by
    have hz : 0 ≤ normalizer B g := (Nat.cast_nonneg _).trans (normalizer_bounds hg).1
    exact div_nonneg (by linarith [(abs_le.mp (hg x hx)).1]) hz
  high x hx := by
    have ht' : (0:ℝ) < t := by exact_mod_cast ht
    have hz : (t:ℝ) ≤ normalizer B g :=
      (Nat.cast_le.mpr hB).trans (normalizer_bounds hg).1
    exact div_le_div₀ (by norm_num) (by linarith [(abs_le.mp (hg x hx)).2]) ht' hz
  total := by
    have hz : 0 < normalizer B g :=
      (show (0:ℝ) < #B by exact_mod_cast ht.trans_le hB).trans_le (normalizer_bounds hg).1
    rw [← sum_div]
    exact div_self hz.ne'

omit [DecidableEq α] in
lemma tilted_lower {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) (x : α) (hx : x ∈ B) :
    1 / (3 * (#B : ℝ)) ≤ (tiltedLaw hg ht hB).w x := by
  have hz : 0 < normalizer B g :=
    (show (0:ℝ) < #B by exact_mod_cast ht.trans_le hB).trans_le (normalizer_bounds hg).1
  exact div_le_div₀ (by linarith [(abs_le.mp (hg x hx)).1])
    (by linarith [(abs_le.mp (hg x hx)).1]) hz (normalizer_bounds hg).2

def testValue (B C : Finset α) (g : α → ℝ) (v : ℝ) : ℝ :=
  ((∑ x ∈ B ∩ C, g x) - (∑ x ∈ B, g x) * v) / #B

def fraction (B C : Finset α) : ℝ := (#(B ∩ C) : ℝ) / #B

lemma tilt_identity {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) (C : Finset α) (v : ℝ) :
    testValue B C g v =
    normalizer B g / #B * ((tiltedLaw hg ht hB).mass C - v) - 2 * (fraction B C - v) := by
  have hb : (0:ℝ) < #B := by exact_mod_cast ht.trans_le hB
  have hz : 0 < normalizer B g := hb.trans_le (normalizer_bounds hg).1
  have hid : normalizer B g * (tiltedLaw hg ht hB).mass C = normalizer (B ∩ C) g := by
    simp only [Law.mass, tiltedLaw, ← sum_div]
    exact mul_div_cancel₀ _ hz.ne'
  have he (S : Finset α) : normalizer S g = (#S:ℝ) * 2 + ∑ x ∈ S, g x := by
    rw [normalizer, sum_add_distrib, sum_const, nsmul_eq_mul]
  unfold testValue fraction
  field_simp
  rw [he (B ∩ C)] at hid
  rw [he B] at hid ⊢
  linarith

theorem tilt_test {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) (C : Finset α) (v : ℝ) :
    testValue B C g v ^ 2 ≤
      18 * ((tiltedLaw hg ht hB).mass C - v)^2 + 8 * (fraction B C - v)^2 := by
  have hb : (0:ℝ) < #B := by exact_mod_cast ht.trans_le hB
  have h0 := hb.trans_le (normalizer_bounds hg).1
  have h3 : normalizer B g / #B ≤ 3 := (div_le_iff₀ hb).mpr (normalizer_bounds hg).2
  have hsq := pow_le_pow_left₀ (div_nonneg h0.le hb.le) h3 2
  rw [tilt_identity hg ht hB]
  generalize (tiltedLaw hg ht hB).mass C - v = u
  generalize fraction B C - v = w
  generalize normalizer B g / #B = r at hsq ⊢
  linarith [sq_nonneg (r*u+2*w),mul_le_mul_of_nonneg_right hsq (sq_nonneg u)]

end
end Erdos1087

end

-- Adapted from Erdos1087/Products.lean
section

/-! The retained law has a genuine product representation on each marked
axis. Repetition of a directed leg on different axes is intentional. -/

open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

theorem Core.product_sum {P Q : Finset ℝ²} {A : Finset Axis} {t : ℕ} {b : ℝ}
    (h : Core P Q A t b) (ht : 2 ≤ t) (g : Axis → ℝ² → ℝ² → ℝ) :
    (∑ q ∈ retain Q A, g (axisOf q.1) q.2 q.1.1) =
      ∑ L ∈ A, ∑ y ∈ ends Q L, ∑ x ∈ centers Q L, g L x y := by
  have hm : ∀ q ∈ retain Q A, axisOf q.1 ∈ A :=
    fun q hq => (mem_filter.mp hq).2
  rw [← sum_fiberwise_of_maps_to (g := fun q : (ℝ² × ℝ²) × ℝ² => axisOf q.1) hm]
  refine sum_congr rfl fun L hl => ?_
  have hf : (retain Q A).filter (fun q => axisOf q.1 = L) = bases Q L ×ˢ centers Q L := by
    rw [← axis_fiber]
    ext q
    constructor
    · intro hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
    · intro hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h2.symm ▸ hl⟩,h2⟩
  rw [hf,sum_product,ends,sum_image (bases_inj (ht.trans (h.large L hl).1))]
  refine sum_congr rfl fun p hp => ?_
  have he : axisOf p = L := (mem_filter.mp hp).2
  simp only [he]

theorem Model.leg_product {δ b : ℝ} (m : Model δ b) (C : Finset ℝ²) :
    (∑ L ∈ m.A, (#(ends m.Q L ∩ C) : ℝ) * #(centers m.Q L ∩ C)) =
      (#((retain m.Q m.A).filter fun q => q.2 ∈ C ∧ q.1.1 ∈ C) : ℝ) := by
  have hi := m.active.product_sum ((show 2 ≤ 256 by decide).trans m.threshold_ge)
    (fun _ x y => if x ∈ C ∧ y ∈ C then (1:ℝ) else 0)
  rw [sum_boole] at hi
  rw [hi]
  refine sum_congr rfl fun L _ => ?_
  have he (y : ℝ²) :
      (∑ x ∈ centers m.Q L, if x ∈ C ∧ y ∈ C then (1:ℝ) else 0) =
        if y ∈ C then (#(centers m.Q L ∩ C):ℝ) else 0 := by
    by_cases hy : y ∈ C
    · simp only [hy,and_true, ite_true,sum_boole,filter_mem_eq_inter]
    · simp [hy]
  simp only [he, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]

lemma retain_sub {P Q : Finset ℝ²} (hq : Q ⊆ P) (A : Finset Axis) :
    retain Q A ⊆ isoTriples P := by
  intro q h
  obtain ⟨hm,he⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨hab,hx⟩ := mem_product.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hq ha,hq hb⟩,hq hx⟩,he⟩

/-- The square estimate in (4), in unnormalized counts and the original scale. -/
theorem Model.leg_concentration {δ b : ℝ} (m : Model δ b) (hd : 0 < δ) (hd' : δ < 1)
    {C : Finset ℝ²} (hc : C ⊆ m.Q) (hc' : 0 < #C) :
    (∑ L ∈ m.A, (#(ends m.Q L ∩ C) : ℝ) * #(centers m.Q L ∩ C)) ≤
      (16 * #(isoTriples m.P) : ℝ) * ((#C : ℝ) / #m.P) ^ (1 + δ) := by
  rw [m.leg_product C]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (m.record.touch_two hd hd' (hc.trans m.active.sub) hc')
  intro q hq
  obtain ⟨ht,hx,hy⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨retain_sub m.active.sub _ ht,Or.inr (Or.inl ⟨hy,hx⟩)⟩

end
end Erdos1087

end

-- Adapted from Erdos1087/Crossing.lean
section

open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

abbrev Triple := (ℝ² × ℝ²) × ℝ²

def reverseBase (q : Triple) : Triple := ((q.1.2,q.1.1),q.2)

lemma retain_iff {Q : Finset ℝ²} {A : Finset Axis} {q : Triple} :
    q ∈ retain Q A ↔ q.1.1 ∈ Q ∧ q.1.2 ∈ Q ∧ q.2 ∈ Q ∧ q.1.1 ≠ q.1.2 ∧
      dist q.2 q.1.1 = dist q.2 q.1.2 ∧ axisOf q.1 ∈ A := by
  rw [retain,mem_filter,isoTriples,mem_filter,mem_product,mem_product]
  tauto

lemma reverse_mem {Q : Finset ℝ²} {A : Finset Axis} {q : Triple} (h : q ∈ retain Q A) :
    reverseBase q ∈ retain Q A := by
  obtain ⟨ha,hb,hx,hne,he,hl⟩ := retain_iff.mp h
  refine retain_iff.mpr ⟨hb,ha,hx,hne.symm,he.symm,?_⟩
  change AffineSubspace.perpBisector q.1.2 q.1.1 ∈ A
  rw [AffineSubspace.perpBisector_comm]
  exact hl

def separated (C : Finset ℝ²) (x y : ℝ²) : Prop :=
  (x ∈ C ∧ y ∉ C) ∨ (x ∉ C ∧ y ∈ C)

def mixedLegs (Q : Finset ℝ²) (A : Finset Axis) (C : Finset ℝ²) :=
  (retain Q A).filter fun q => separated C q.2 q.1.1

lemma cover_crossing (Q : Finset ℝ²) (A : Finset Axis) (C : Finset ℝ²) :
    #(retain Q A) ≤ #(retain C A) + #(retain (Q \ C) A) + 2 * #(mixedLegs Q A C) := by
  let U := mixedLegs Q A C
  have hc : retain Q A ⊆ (retain C A ∪ retain (Q \ C) A) ∪ (U ∪ U.image reverseBase) := by
    intro q h
    by_cases h1 : separated C q.2 q.1.1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,h1⟩))
    by_cases h2 : separated C q.2 q.1.2
    · exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨reverseBase q,mem_filter.mpr ⟨reverse_mem h,h2⟩,rfl⟩))
    apply mem_union_left
    rw [mem_union,retain_iff,retain_iff]
    simp only [mem_sdiff]
    rw [retain_iff] at h
    unfold separated at h1 h2
    tauto
  refine (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le _ _) ?_))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem Model.leg_expansion {δ b : ℝ} (m : Model δ b) (hd : 0 < δ)
    {C : Finset ℝ²} (hc : C ⊆ m.Q) (hhalf : 2 * #C ≤ #m.Q) :
    (#(isoTriples m.P) : ℝ) * ((#C:ℝ) / #m.P) / 16 ≤ #(mixedLegs m.Q m.A C) := by
  have h := m.active.cut m.record hd hc hhalf
  have hh := Nat.cast_le (α := ℝ) |>.mpr (cover_crossing m.Q m.A C)
  push_cast at hh
  linarith

end
end Erdos1087

end

-- Adapted from Erdos1087/Balance.lean
section

/-! The finite linear algebra of integrated overlap. Only the weights
of sets with at least two elements are needed for off-diagonal laws.
This is the consequence of the arithmetic identity, not its construction. -/

open Finset
namespace Erdos1087.Overlap
noncomputable section
variable {α : Type*} [DecidableEq α]

def kernel (D : Finset (Finset α)) (w : Finset α → ℝ) (x y : α) : ℝ :=
  ∑ C ∈ D, if x ∈ C ∧ y ∈ C then w C else 0

def square (U : Finset α) (p : α → α → ℝ) (C : Finset α) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, if x ∈ C ∧ y ∈ C then p x y else 0

def marginal (U : Finset α) (p : α → α → ℝ) (x : α) : ℝ :=
  ∑ y ∈ U, (p x y + p y x)

theorem exchange (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) :
    ∑ C ∈ D, w C * square U p C =
      ∑ x ∈ U, ∑ y ∈ U, p x y * kernel D w x y := by
  simp only [square, kernel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun C _ => ?_
  split <;> simp [mul_comm]

theorem signed_formula (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) (S : α → ℝ) (k : ℝ)
    (he : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → kernel D w x y = k + S x + S y)
    (hd : ∀ x ∈ U, p x x = 0) (h0 : ∑ x ∈ U, ∑ y ∈ U, p x y = 0) :
    ∑ C ∈ D, w C * square U p C = ∑ x ∈ U, marginal U p x * S x := by
  rw [exchange]
  have h : ∀ x ∈ U, ∀ y ∈ U, p x y * kernel D w x y =
      p x y * k + p x y * S x + p x y * S y := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst y; simp [hd x hx]
    rw [he x hx y hy hxy]
    ring
  have hc := sum_congr (s₁ := U) (s₂ := U) rfl fun x hx =>
    sum_congr (s₁ := U) (s₂ := U) rfl (h x hx)
  rw [hc]
  have hswap : (∑ x ∈ U, ∑ y ∈ U, p x y * S y) = ∑ x ∈ U, ∑ y ∈ U, p y x * S x :=
    sum_comm
  simp only [sum_add_distrib]
  rw [hswap]
  have hk : (∑ x ∈ U, ∑ y ∈ U, p x y * k) = 0 := by
    simp only [← sum_mul, h0,zero_mul]
  rw [hk,zero_add]
  simp only [marginal, sum_add_distrib,add_mul,sum_mul]

theorem cancellation (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) (S : α → ℝ) (k : ℝ)
    (he : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → kernel D w x y = k + S x + S y)
    (hd : ∀ x ∈ U, p x x = 0) (hb : ∀ x ∈ U, marginal U p x = 0) :
    ∑ C ∈ D, w C * square U p C = 0 := by
  have htotal : ∑ x ∈ U, marginal U p x = 0 := sum_eq_zero hb
  have h0 : ∑ x ∈ U, ∑ y ∈ U, p x y = 0 := by
    have heq : (∑ x ∈ U, ∑ y ∈ U, p y x) = ∑ x ∈ U, ∑ y ∈ U, p x y := sum_comm
    simp only [marginal,sum_add_distrib,heq] at htotal
    linarith
  rw [signed_formula U D w p S k he hd h0]
  exact sum_eq_zero fun x hx => by rw [hb x hx, zero_mul]

theorem stability (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) (S : α → ℝ) (k ε : ℝ)
    (he : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → kernel D w x y = k + S x + S y)
    (hd : ∀ x ∈ U, p x x = 0) (h0 : ∑ x ∈ U, ∑ y ∈ U, p x y = 0)
    (hb : ∀ x ∈ U, |marginal U p x| ≤ ε) (hs : ∀ x ∈ U, 0 ≤ S x) :
    |∑ C ∈ D, w C * square U p C| ≤ ε * ∑ x ∈ U, S x := by
  rw [signed_formula U D w p S k he hd h0, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul,abs_of_nonneg (hs x hx)]
  exact mul_le_mul_of_nonneg_right (hb x hx) (hs x hx)

end
end Erdos1087.Overlap

end

-- Adapted from Erdos1087/Spectral.lean
section

/-! A quantitative finite version of the spectral splitting step.
The parameters are an eigenvalue cutoff r, a squared-coefficient bound E,
a norm budget B and a trace bound T. The hypotheses carrying analytic
content are all arguments. -/
open Finset
namespace Erdos1087.Spectral

variable {ι κ : Type*}

/-- A trace moment controls the size of the high spectrum. -/
theorem high_count (I : Finset ι) (e : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (k : ℕ) {T : ℝ} (ht : ∑ i ∈ I, e i ^ (2 * k) ≤ T) :
    (#(I.filter fun i => r ≤ |e i|) : ℝ) ≤ T / r ^ (2 * k) := by
  let H := I.filter fun i => r ≤ |e i|
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum (g := fun i => e i ^ (2*k)) ?_) ?_
  · intro i hi
    have hr' : r ≤ |e i| := (mem_filter.mp hi).2
    have hh := pow_le_pow_left₀ hr.le hr' (2*k)
    rwa [pow_mul (|e i|),sq_abs,← pow_mul] at hh
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ht
    intro i _ _
    rw [pow_mul]
    positivity

theorem split_estimate (I : Finset ι) (C : Finset κ) (e : ι → ℝ)
    (w : κ → ℝ) (a : ι → κ → ℝ) (r M E B : ℝ)
    (hr : 0 ≤ r) (hm : 0 ≤ M) (hw : ∀ c ∈ C, 0 ≤ w c)
    (he : ∀ i ∈ I, |e i| ≤ M)
    (hcoef : ∀ i ∈ I, ∑ c ∈ C, w c * (a i c)^2 ≤ E)
    (hbudget : ∑ c ∈ C, w c * (∑ i ∈ I, (a i c)^2) ≤ B) :
    (∑ c ∈ C, w c * |∑ i ∈ I, e i * (a i c)^2|) ≤
      r * B + (#(I.filter fun i => r ≤ |e i|) : ℝ) * (M * E) := by
  let H := I.filter fun i => r ≤ |e i|
  have hlocal (c : κ) :
      |∑ i ∈ I, e i * (a i c)^2| ≤
      r * (∑ i ∈ I, (a i c)^2) + ∑ i ∈ H, M * (a i c)^2 := by
    rw [mul_sum,show (∑ i ∈ H, M * (a i c)^2) =
      ∑ i ∈ I, if r ≤ |e i| then M * (a i c)^2 else 0 from sum_filter _ _,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_of_nonneg (sq_nonneg (a i c))]
    split
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (he i hi) (sq_nonneg _))
    · rename_i hn
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hn) (sq_nonneg _)
  refine (sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hlocal c) (hw c hc))).trans ?_
  simp only [mul_add,sum_add_distrib]
  apply add_le_add
  · rw [← sum_congr rfl (fun c (_ : c ∈ C) => mul_left_comm r (w c)
        (∑ i ∈ I, (a i c)^2)), ← mul_sum]
    exact mul_le_mul_of_nonneg_left hbudget hr
  · simp only [mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    simp_rw [mul_left_comm (w _) M, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hcoef i (mem_filter.mp hi).1) hm

end Erdos1087.Spectral

end

-- Adapted from Erdos1087/ArithmeticModel.lean
section

/-! Arithmetic weights for the actual retained configuration. The weights
are obtained by the product formula and grid construction. They are defined
before the choice of a signed test law. -/

open Finset
open OAI.WeakPinned.Global OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)

lemma population : 256 ≤ Fintype.card m.Q := by
  classical
  have hn : 0 < #(isoTriples m.P) := by exact_mod_cast m.record.mass_pos
  have ha : m.A.Nonempty := by
    by_contra h
    have hw := m.active.mass
    rw [retain_sum,not_nonempty_iff_eq_empty.mp h,sum_empty] at hw
    omega
  obtain ⟨L,hL⟩ := ha
  rw [Fintype.card_coe]
  exact m.threshold_ge.trans ((m.active.large L hL).1.trans (card_filter_le _ _))

def weight : Finset m.Q → ℝ :=
  letI := m.field
  totalMass m.Z₁ m.Z₂ m.inj₁ m.inj₂

def potential : m.Q → ℝ :=
  letI := m.field
  totalPotential m.Z₁ m.Z₂ m.inj₁ m.inj₂

def offset : ℝ :=
  letI := m.field
  baseConstant m.Z₁ m.Z₂ m.inj₁ m.inj₂

theorem weight_nonneg (C : Finset m.Q) : 0 ≤ m.weight C := by
  let _ := m.field
  exact totalMass_nonneg m.Z₁ m.Z₂ m.inj₁ m.inj₂ C

theorem no_singleton (C : Finset m.Q) (hc : #C ≤ 1) : m.weight C = 0 := by
  let _ := m.field
  change cellMass m.Z₁ m.inj₁ C + cellMass m.Z₂ m.inj₂ C = 0
  rw [cellMass_singleton _ _ C hc,cellMass_singleton _ _ C hc,add_zero]

theorem potential_nonneg (x : m.Q) : 0 ≤ m.potential x := by
  let _ := m.field
  exact totalPotential_nonneg m.Z₁ m.Z₂ m.inj₁ m.inj₂ x

theorem arithmetic_overlap (x y : m.Q) (h : x ≠ y) :
    Overlap.kernel univ m.weight x y = m.offset + m.potential x + m.potential y := by
  let _ := m.field
  have he := totalMass_overlap m.Z₁ m.Z₂ m.inj₁ m.inj₂
    ((show 2 ≤ 256 by decide).trans m.population) x y h
  simpa only [Overlap.kernel,weight,offset,potential,weightedOverlap,weightedIntegral,
    mul_ite,mul_one,mul_zero] using he

theorem balanced_law (p : m.Q → m.Q → ℝ) (hd : ∀ x, p x x = 0)
    (hb : ∀ x, Overlap.marginal univ p x = 0) :
    (∑ C, m.weight C * Overlap.square univ p C) = 0 :=
  Overlap.cancellation univ univ m.weight p m.potential m.offset
    (fun x _ y _ => m.arithmetic_overlap x y) (fun x _ => hd x) (fun x _ => hb x)

theorem signed_bound (p : m.Q → m.Q → ℝ) (ε : ℝ) (hd : ∀ x, p x x = 0)
    (h0 : ∑ x, ∑ y, p x y = 0)
    (hb : ∀ x, |Overlap.marginal univ p x| ≤ ε) :
    |∑ C, m.weight C * Overlap.square univ p C| ≤ ε * ∑ x, m.potential x :=
  Overlap.stability univ univ m.weight p m.potential m.offset ε
    (fun x _ y _ => m.arithmetic_overlap x y) (fun x _ => hd x) h0 (fun x _ => hb x)
    (fun x _ => m.potential_nonneg x)

def W₂ := weightedIntegral m.weight (pairCell univ)
def small (T : ℝ) := weightedIntegral m.weight
  (fun C => if (C.card : ℝ) ≤ T then pairCell univ C else 0)

/-- The variance inequality in the weighted setting. The small-cell
integral is still present. Its decay requires the weighted comparison. -/
theorem family_variance {I : Type*} [Fintype I]
    (w : I → ℝ) (B : I → Finset m.Q) (T M ε τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hscale : τ * Fintype.card m.Q ≤ T)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card m.Q : ℝ)-1) ≤ ε)
    (hdom : ∀ x, (∑ i, w i * prob (B i) x) ≤ M * prob Finset.univ x) :
    weightedIntegral m.weight (varianceCell w B T) ≤
      (2*ε*(M+1)/τ)*m.W₂ + 4*M*m.small T := by
  let _ := m.field
  exact arithmetic_variance m.Z₁ m.Z₂ m.inj₁ m.inj₂
    ((show 2 ≤ 256 by decide).trans m.population) w B T M ε τ hw hW hT hM hε hτ
    hscale hB hk hn hdom

end
end Erdos1087.Model

end

-- Adapted from Erdos1087/Normalization.lean
section

/-
The general weighted-pair identities and pointwise potential bound in
the OAI namespace are extracted from OpenAI math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/{ArithmeticGraphs,GlobalPotentials}.lean,
231fff3d84657fd4e36282e32c099d048bbe6b68. Scope and imports adjusted.
-/

namespace OAI.WeakPinned.Variance
noncomputable section
variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

lemma weighted_pair (m : Finset V → ℝ) (q : V → V → ℝ) :
    weightedIntegral m (fun C => ∑ x ∈ C, ∑ y ∈ C, q x y)=
      ∑ x, ∑ y, q x y*weightedOverlap m x y := by
  have hc (C : Finset V) : (∑ x ∈ C, ∑ y ∈ C, q x y)=
      ∑ x, ∑ y, q x y*(if x∈C ∧ y∈C then (1:ℝ) else 0) := by
    simp only [mul_ite,mul_one,mul_zero,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp
  simp only [weightedIntegral,hc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [weightedOverlap,weightedIntegral,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  ring

lemma weighted_additive (m : Finset V → ℝ) (b : ℝ) (S : V → ℝ)
    (hL : ∀ x y, x≠y → weightedOverlap m x y=b+S x+S y)
    (q : V → V → ℝ) (hdiag : ∀ x, q x x=0) (h1 : (∑ x, ∑ y, q x y)=1) :
    weightedIntegral m (fun C => ∑ x ∈ C, ∑ y ∈ C, q x y)=
      b+∑ x, ((∑ y, q x y)+(∑ y, q y x))*S x := by
  rw [weighted_pair]
  have hp (x y : V) : q x y*weightedOverlap m x y=q x y*(b+S x+S y) := by
    by_cases hxy : x=y
    · subst y; simp [hdiag]
    · rw [hL x y hxy]
  simp_rw [hp,mul_add,Finset.sum_add_distrib]
  have hb : (∑ x, ∑ y, q x y*b)=b := by
    simp only [← Finset.sum_mul,h1,one_mul]
  rw [hb]
  simp only [← Finset.sum_mul,add_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun x y => q x y*S y)]
  simp only [← Finset.sum_mul]
  ring

lemma uniform_additive (m : Finset V → ℝ) (b : ℝ) (S : V → ℝ)
    (hL : ∀ x y, x≠y → weightedOverlap m x y=b+S x+S y) (hn : 2≤Fintype.card V) :
    weightedIntegral m (pairCell Finset.univ)=b+2*(∑ x, prob Finset.univ x*S x) := by
  have hsum : (∑ x : V, ∑ y : V, pairProb Finset.univ x y)=1 := by
    simp_rw [sum_pairProb Finset.univ (by simpa using hn)]
    exact sum_prob Finset.univ (Finset.card_pos.mp (by simpa using (show 0<Fintype.card V by omega)))
  have hh := weighted_additive m b S hL (pairProb Finset.univ) (by intro x; simp [pairProb]) hsum
  change weightedIntegral m (fun C => ∑ x ∈ C, ∑ y ∈ C, pairProb Finset.univ x y) = _
  rw [hh]
  simp_rw [pairProb_symm Finset.univ _ _,sum_pairProb Finset.univ (by simpa using hn)]
  simp only [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma point_potential_lower (m : Finset P → ℝ) (b : ℝ) (S : P → ℝ)
    (hm : ∀ C : Finset P, (0 : ℝ) ≤ m C) (hL : ∀ x y, x≠y → weightedOverlap m x y=b+S x+S y)
    (hn : 3≤Fintype.card P) (x : P) :
    (∑ y, prob Finset.univ y*S y)-2*weightedIntegral m (pairCell Finset.univ)≤S x := by
  let n : ℝ := Fintype.card P
  have hn3 : 3≤n := by dsimp [n]; exact_mod_cast hn
  have hn0 : n≠0 := by linarith
  let A : ℝ := (∑ y, prob Finset.univ y*S y)
  let W : ℝ := weightedIntegral m (pairCell Finset.univ)
  have hW : 0≤W := Finset.sum_nonneg (fun C _ => mul_nonneg (hm C) (pairCell_nonneg _ _))
  have hu : W=b+2*A := uniform_additive m b S hL (by omega)
  have hs : (∑ y, S y)=n*A := by
    dsimp [A,prob,n]
    simp only [Finset.mem_univ,ite_true]
    rw [← Finset.mul_sum]
    have hn0' : (Fintype.card P : ℝ) ≠ 0 := hn0
    field_simp
  have hnn : 0 ≤ ∑ y ∈ Finset.univ.erase x, (b+S x+S y) := by
    apply Finset.sum_nonneg
    intro y hy
    rw [← hL x y (Finset.ne_of_mem_erase hy).symm]
    exact Finset.sum_nonneg (fun C _ => mul_nonneg (hm C) (by dsimp; split_ifs <;> norm_num))
  have hsx : (∑ y ∈ Finset.univ.erase x, S y)=(∑ y, S y)-S x := by
    exact eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ S (Finset.mem_univ x))
  have hcount : ((Finset.univ.erase x).card:ℝ)=n-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Nat.cast_sub (by omega),Nat.cast_one]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcount,hsx,hs] at hnn
  change A-2*W≤S x
  nlinarith [mul_nonneg (by linarith : 0≤n-3) hW]

end
end OAI.WeakPinned.Variance

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)

def meanPotential := ∑ x, prob univ x * m.potential x
def scale : ℝ := 1 + m.W₂ + m.meanPotential

theorem weighted_identity (x y : m.Q) (h : x ≠ y) :
    weightedOverlap m.weight x y = m.offset + m.potential x + m.potential y := by
  simpa only [weightedOverlap,weightedIntegral,mul_ite,mul_one,mul_zero,Overlap.kernel]
    using m.arithmetic_overlap x y h

theorem normalization : m.W₂ = m.offset + 2*m.meanPotential :=
  uniform_additive _ _ _ m.weighted_identity ((show 2 ≤ 256 by decide).trans m.population)

theorem identity (x y : m.Q) (h : x ≠ y) :
    weightedOverlap m.weight x y =
      m.W₂ - 2*m.meanPotential + m.potential x + m.potential y := by
  rw [m.weighted_identity x y h,m.normalization]
  ring

theorem point_lower (x : m.Q) : m.meanPotential - 2*m.W₂ ≤ m.potential x :=
  point_potential_lower _ _ _ m.weight_nonneg m.weighted_identity
    ((show 3 ≤ 256 by decide).trans m.population) x

theorem w_nonneg : 0 ≤ m.W₂ :=
  sum_nonneg fun C _ => mul_nonneg (m.weight_nonneg C) (pairCell_nonneg _ _)

theorem mean_nonneg : 0 ≤ m.meanPotential := by
  apply sum_nonneg
  intro x _
  exact mul_nonneg (by simp [prob]) (m.potential_nonneg x)

theorem scale_pos : 0 < m.scale := by
  unfold scale
  linarith [m.w_nonneg, m.mean_nonneg]

theorem dominated_overlap (p : m.Q → m.Q → ℝ) (M : ℝ)
    (hd : ∀ x, p x x = 0) (h1 : (∑ x, ∑ y, p x y) = 1)
    (hm : ∀ x, (∑ y, p x y) + (∑ y, p y x) ≤ M * prob univ x) :
    weightedIntegral m.weight (fun C => ∑ x ∈ C, ∑ y ∈ C, p x y) ≤
      m.W₂ + (M-2) * m.meanPotential := by
  rw [weighted_additive _ _ _ m.weighted_identity p hd h1,m.normalization]
  have he : (∑ x, ((∑ y, p x y) + (∑ y, p y x)) * m.potential x) ≤
      M * m.meanPotential := by
    rw [meanPotential, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm x) (m.potential_nonneg x)
  linarith

end
end Erdos1087.Model

end

-- Adapted from Erdos1087/RowError.lean
section

/-! Comparison with the product law. We calculate the exact row error
of conditioning on distinct indices before summing against potentials. -/
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s : ℝ}
variable (p : Law (univ : Finset V) s)

def coupled (x y : V) : ℝ :=
  if x = y then 0 else p.w x * p.w y / pairsWeight p.w univ

theorem coupled_symm (x y : V) : p.coupled x y = p.coupled y x := by
  unfold coupled
  by_cases h : x = y
  · subst y; rfl
  simp [h, Ne.symm h, mul_comm]

theorem coupled_square (C : Finset V) :
    (∑ x ∈ C, ∑ y ∈ C, p.coupled x y) = p.distinctMass C := by
  rw [distinctMass,univ_inter,pairsWeight,sum_div]
  have he : C.offDiag = (C ×ˢ C).filter (fun q => q.1 ≠ q.2) := by
    ext q
    simp [and_assoc]
  simp only [he, sum_filter, sum_product, coupled, ne_eq,ite_not]

theorem coupled_total (hs : s ≤ 1 / 2) : ∑ x, ∑ y, p.coupled x y = 1 := by
  have hd : 0 < pairsWeight p.w univ := by linarith [p.denom.1]
  rw [p.coupled_square,distinctMass,inter_self,div_self hd.ne']

theorem coupled_row (x : V) :
    (∑ y, p.coupled x y) = p.w x * (1 - p.w x) / pairsWeight p.w univ := by
  have he : (∑ y ∈ univ.erase x, p.w y) = 1 - p.w x := by
    rw [sum_erase_eq_sub (mem_univ x),p.total]
  rw [← he,mul_sum,sum_div,← add_sum_erase _ _ (mem_univ x)]
  simp only [coupled,ite_true,zero_add]
  exact sum_congr rfl fun y hy => if_neg (ne_of_mem_erase hy).symm

theorem row_error (hs : s ≤ 1/2) (x : V) :
    |(∑ y, p.coupled x y) - p.w x| ≤ 2*s*p.w x := by
  obtain ⟨hl,hu⟩ := p.denom
  have hd : 0 < pairsWeight p.w univ := by linarith
  have hh : 1/2 ≤ pairsWeight p.w univ := by linarith
  have hx := p.low x (mem_univ x)
  have hx' := p.high x (mem_univ x)
  have hs0 := hx.trans hx'
  rw [p.coupled_row,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hd]
    calc
      _ ≤ (- (2*s*p.w x) + p.w x) * 1 := by
        exact mul_le_mul_of_nonneg_left hu (by nlinarith)
      _ ≤ _ := by nlinarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left hl hx,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*s*p.w x by positivity),sq_nonneg (p.w x)]

theorem conditioning_error (hs : s ≤ 1/2) (w : Finset V → ℝ)
    (k : ℝ) (S : V → ℝ) (hs0 : ∀ x, 0 ≤ S x)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y) :
    |weightedIntegral w p.distinctMass - (k + 2 * ∑ x, p.w x * S x)| ≤
      4 * s * ∑ x, p.w x * S x := by
  have hh := weighted_additive w k S he p.coupled (by intro x; simp [coupled])
    (p.coupled_total hs)
  simp_rw [p.coupled_square] at hh
  rw [hh,add_sub_add_left_eq_sub,mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have hcol : ∑ y, p.coupled y x = ∑ y, p.coupled x y :=
    sum_congr rfl (fun y _ => p.coupled_symm y x)
  rw [hcol]
  generalize hrow : (∑ y, p.coupled x y) = z
  have herr := p.row_error hs x
  rw [hrow,abs_le] at herr
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right herr.1 (hs0 x)]
  · linarith [mul_le_mul_of_nonneg_right herr.2 (hs0 x)]

end
end Erdos1087.Law

end

-- Adapted from Erdos1087/Signed.lean
section

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s : ℝ}
variable (p q : Law (univ : Finset V) s)

def discr (C : Finset V) : ℝ :=
  p.distinctMass C + q.distinctMass C - 2 * p.mass C * q.mass C

theorem cross_integral (w : Finset V → ℝ) (k : ℝ) (S : V → ℝ)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y)
    (hd : ∀ x, p.w x * q.w x = 0) :
    weightedIntegral w (fun C => p.mass C * q.mass C) =
    k + (∑ x, p.w x * S x) + ∑ x, q.w x * S x := by
  have hsum : (∑ x, ∑ y, p.w x * q.w y) = 1 := by
    simp only [← mul_sum, q.total, mul_one, p.total]
  have ht := weighted_additive w k S he (fun x y => p.w x * q.w y) hd hsum
  have hf : (fun C => p.mass C * q.mass C) =
      (fun C => ∑ x ∈ C, ∑ y ∈ C, p.w x * q.w y) := by
    funext C
    simp only [mass,univ_inter, ← mul_sum,← sum_mul]
  rw [hf,ht]
  simp only [← mul_sum,← sum_mul,p.total,q.total,mul_one,one_mul,add_mul,sum_add_distrib,add_assoc]

theorem signed_comparison (hs : s ≤ 1/2)
    (w : Finset V → ℝ) (k : ℝ) (S : V → ℝ) (hs0 : ∀ x, 0 ≤ S x)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y)
    (hd : ∀ x, p.w x * q.w x = 0) :
    |weightedIntegral w (p.discr q)| ≤
      4 * s * ((∑ x, p.w x * S x) + ∑ x, q.w x * S x) := by
  have ht : weightedIntegral w (p.discr q) =
      weightedIntegral w p.distinctMass + weightedIntegral w q.distinctMass -
      2 * weightedIntegral w (fun C => p.mass C * q.mass C) := by
    simp only [weightedIntegral,mul_sum,← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun C _ => by unfold discr; ring
  rw [ht,p.cross_integral q w k S he hd,abs_le]
  have hp := abs_le.mp (p.conditioning_error hs w k S hs0 he)
  have hq := abs_le.mp (q.conditioning_error hs w k S hs0 he)
  constructor <;> linarith

theorem absolute_comparison (hs : s ≤ 1/2)
    (w : Finset V → ℝ) (k : ℝ) (S : V → ℝ) (hs0 : ∀ x, 0 ≤ S x)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y)
    (hd : ∀ x, p.w x * q.w x = 0) :
    weightedIntegral w (fun C => |p.discr q C|) ≤
      4 * s * ((∑ x, p.w x * S x) + ∑ x, q.w x * S x) +
        2 * weightedIntegral w (fun C => negPart (p.mass C) (q.mass C)
          (p.distinctMass C) (q.distinctMass C)) := by
  have ht : weightedIntegral w (fun C => |p.discr q C|) =
      weightedIntegral w (p.discr q) + 2 * weightedIntegral w
        (fun C => negPart (p.mass C) (q.mass C) (p.distinctMass C) (q.distinctMass C)) := by
    simp only [weightedIntegral,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun C _ => ?_
    rw [mul_left_comm 2, ← mul_add]
    apply congrArg (w C * ·)
    unfold discr negPart
    rw [abs_eq_max_neg]
    rcases le_total (2*p.mass C*q.mass C-p.distinctMass C-q.distinctMass C) 0 with h | h
    · rw [max_eq_right h,max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h,max_eq_right (by linarith)]
      ring
  rw [ht]
  exact add_le_add_left ((le_abs_self _).trans (p.signed_comparison q hs w k S hs0 he hd)) _

end
end Erdos1087.Law

end

-- Adapted from Erdos1087/AxisFamily.lean
section

/-! Joint laws on marked products. No assumption on individual edge weights. -/
open Finset OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

omit [Fintype V] in
lemma prob_pos (B : Finset V) (x : V) : 0 ≤ prob B x := by
  unfold prob
  split <;> positivity

def decay (N : ℕ) (d : ℝ) : ℝ := (N:ℝ)^(-d)

lemma decay_pos {N : ℕ} (hn : 0 < N) (d : ℝ) : 0 < decay N d := by
  unfold decay
  positivity

lemma reciprocal_card {N k : ℕ} {d : ℝ} (hn : 0 < N) (h : (N:ℝ)^d ≤ k) :
    1 / (k:ℝ) ≤ decay N d := by
  rw [decay, Real.rpow_neg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) h |>.trans_eq (by rw [one_div])

def prodLaw (w : I → ℝ) (a b : I → V → ℝ) (x y : V) : ℝ :=
  ∑ i, w i * (a i x * b i y)

omit [DecidableEq V] in
lemma prodLaw_total (w : I → ℝ) (a b : I → V → ℝ)
    (hw : ∑ i, w i = 1) (ha : ∀ i, ∑ x, a i x = 1) (hb : ∀ i, ∑ y, b i y = 1) :
    ∑ x, ∑ y, prodLaw w a b x y = 1 := by
  have hrow (x : V) : ∑ y, prodLaw w a b x y = ∑ i, w i * a i x := by
    unfold prodLaw
    rw [sum_comm]
    simp only [← mul_sum,hb,mul_one]
  simp_rw [hrow]
  rw [sum_comm]
  simp only [← mul_sum,ha,mul_one,hw]

omit [DecidableEq V] in
lemma prodLaw_eval (w : I → ℝ) (a b : I → V → ℝ) (f : V → V → ℝ) :
    ∑ x, ∑ y, prodLaw w a b x y * f x y =
    ∑ i, w i * (∑ x, ∑ y, a i x * b i y * f x y) := by
  simp only [prodLaw, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s:=univ (α:=I))]
  exact sum_congr rfl fun x _ => sum_comm

omit [Fintype V] [DecidableEq V] in
lemma prodLaw_box (w : I → ℝ) (a b : I → V → ℝ) (C D : Finset V) :
    box (prodLaw w a b) C D = ∑ i, w i * ((∑ x ∈ C, a i x) * ∑ y ∈ D, b i y) := by
  unfold box prodLaw
  have he (x : V) : (∑ y ∈ D, ∑ i, w i * (a i x * b i y)) =
      ∑ i, w i * (a i x * (∑ y ∈ D, b i y)) := by
    rw [sum_comm]
    simp only [← mul_sum]
  simp_rw [he]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul]

/-- Axes with the uniform center and endpoint laws. -/
structure AxisFamily (V I : Type*) [Fintype I] [DecidableEq V] where
  w : I → ℝ
  L : I → Finset V
  R : I → Finset V
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  L2 : ∀ i, 2 ≤ #(L i)
  R2 : ∀ i, 2 ≤ #(R i)
  sep : ∀ i, Disjoint (L i) (R i)

end
end Erdos1087

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)

def joint : V → V → ℝ := prodLaw A.w (fun i => prob (A.L i)) (fun i => prob (A.R i))

def sym (x y : V) : ℝ := (A.joint x y + A.joint y x) / 2

lemma left_sum (i : I) : ∑ x, prob (A.L i) x = 1 :=
  sum_prob _ (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (A.L2 i)))

lemma right_sum (i : I) : ∑ x, prob (A.R i) x = 1 :=
  sum_prob _ (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (A.R2 i)))

omit [Fintype V] in
lemma joint_nn (x y : V) : 0 ≤ A.joint x y :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (mul_nonneg (prob_pos ..) (prob_pos ..))

omit [Fintype V] in
lemma joint_diag (x : V) : A.joint x x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hx : x ∈ A.L i
  · have hr := disjoint_left.mp (A.sep i) hx
    simp [prob,hr]
  · simp [prob,hx]

lemma joint_total : ∑ x, ∑ y, A.joint x y = 1 :=
  prodLaw_total _ _ _ A.total A.left_sum A.right_sum

omit [Fintype V] in
lemma joint_box (C D : Finset V) : box A.joint C D =
    ∑ i, A.w i * (cellProb (A.L i) C * cellProb (A.R i) D) := by
  rw [joint,prodLaw_box]
  simp only [sum_prob_cell]

lemma marginals (x : V) : (∑ y, A.joint x y) + (∑ y, A.joint y x) =
    ∑ i, A.w i * (prob (A.L i) x + prob (A.R i) x) := by
  unfold joint prodLaw
  rw [sum_comm, sum_comm (s := univ (α:=V))]
  simp only [← mul_sum, ← sum_mul, A.left_sum,A.right_sum,one_mul,mul_one,mul_add,sum_add_distrib]

omit [Fintype V] in
lemma sym_box (C D : Finset V) :
    box A.sym C D = (box A.joint C D + box A.joint D C) / 2 := by
  simp only [box,sym,← sum_div,sum_add_distrib]
  rw [sum_comm (s:=D)]

/-- Uniform conditions needed for the walk and the tilted laws. -/
structure Regular (d M : ℝ) : Prop where
  size : 2 ≤ Fintype.card V
  pos : 0 < d
  small : d ≤ 1
  bound : 1 ≤ M
  left : ∀ i, (Fintype.card V : ℝ)^d ≤ #(A.L i)
  right : ∀ i, (Fintype.card V : ℝ)^d ≤ #(A.R i)
  marg : ∀ x, (∑ y, A.joint x y) + (∑ y, A.joint y x) ≤ M * prob univ x
  sq : ∀ C, box A.joint C C ≤ M * dens C ^ (1+d)
  cut : ∀ C : Finset V, 2 * #C ≤ Fintype.card V →
    dens C ≤ M * (box A.joint C Cᶜ + box A.joint Cᶜ C)

end
end Erdos1087.AxisFamily

end

-- Adapted from Erdos1087/AxisWalk.lean
section

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)

variable {d M : ℝ}

lemma sym_row (x : V) :
    row A.sym x = ((∑ y, A.joint x y) + (∑ y, A.joint y x)) / 2 := by
  simp only [row,sym,← sum_div,sum_add_distrib]

lemma sym_total : ∑ x, row A.sym x = 1 := by
  simp only [A.sym_row,← sum_div,sum_add_distrib,A.joint_total]
  rw [sum_comm,A.joint_total]
  norm_num

lemma sym_lower (h : A.Regular d M) (x : V) :
    1 / (Fintype.card V : ℝ) ≤ 2*M * row A.sym x := by
  have hs := h.cut {x} (by simpa using h.size)
  have h1 : box A.joint {x} {x}ᶜ ≤ ∑ y, A.joint x y := by
    rw [box,sum_singleton]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => A.joint_nn _ _
  have h2 : box A.joint {x}ᶜ {x} ≤ ∑ y, A.joint y x := by
    simp only [box,sum_singleton]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => A.joint_nn _ _
  rw [dens,card_singleton,Nat.cast_one] at hs
  rw [A.sym_row]
  refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (show 0 ≤ M by linarith [h.bound])).trans ?_)
  exact le_of_eq (by ring)

lemma sym_upper (h : A.Regular d M) (x : V) :
    row A.sym x ≤ 2*M / Fintype.card V := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have ht := h.marg x
  simp only [prob,mem_univ,ite_true,card_univ,mul_one_div] at ht
  rw [A.sym_row,mul_div_assoc]
  linarith [show (0:ℝ) ≤ M / Fintype.card V by positivity]

lemma sym_expansion (h : A.Regular d M) (S : Finset V) :
    dens S * (1 - dens S) ≤ 2*M * box A.sym S Sᶜ := by
  have hp : 0 < Fintype.card V := lt_of_lt_of_le (by decide : 0 < 2) h.size
  let _ := Fintype.card_pos_iff.mp hp
  have hlo := dens_nonneg S
  have hhi := dens_le_one S
  rw [A.sym_box]
  by_cases hs : 2 * #S ≤ Fintype.card V
  · nlinarith [h.cut S hs]
  have hs' : 2 * #(Sᶜ) ≤ Fintype.card V := by rw [card_compl]; omega
  have hh := h.cut Sᶜ hs'
  rw [compl_compl,dens_compl] at hh
  nlinarith [sq_nonneg (1-dens S)]

def walk (h : A.Regular d M) : Walk V d (2*M) where
  joint := A.sym
  nonneg x y := div_nonneg (add_nonneg (A.joint_nn x y) (A.joint_nn y x)) (by norm_num)
  symm x y := by rw [sym,sym,add_comm]
  total := A.sym_total
  lower := A.sym_lower h
  upper := A.sym_upper h
  sparse C := by
    rw [A.sym_box]
    have hm : 0 ≤ M := by linarith [h.bound]
    linarith [h.sq C, mul_nonneg hm (Real.rpow_nonneg (dens_nonneg C) (1+d))]
  expansion := A.sym_expansion h
  dpos := h.pos
  dsmall := h.small
  Mbig := by linarith [h.bound]

lemma walk_box (h : A.Regular d M) (C : Finset V) :
    box (A.walk h).joint C C = box A.joint C C := by
  change box A.sym _ _ = _
  rw [A.sym_box]; ring

lemma joint_form (g f : V → ℝ) :
    (∑ x, ∑ y, A.joint x y * g x * (f x - f y)) =
    ∑ i, A.w i * ∑ x, ∑ y, prob (A.L i) x * prob (A.R i) y * (g x * (f x - f y)) := by
  simp_rw [mul_assoc (A.joint _ _) (g _) _]
  exact prodLaw_eval A.w (fun i => prob (A.L i)) (fun i => prob (A.R i))
    (fun x y => g x * (f x - f y))

lemma swapped_form (g f : V → ℝ) :
    (∑ x, ∑ y, A.joint y x * g x * (f x - f y)) =
    ∑ i, A.w i * ∑ x, ∑ y, prob (A.R i) x * prob (A.L i) y * (g x * (f x - f y)) := by
  have he (x y : V) :
      A.joint y x = prodLaw A.w (fun i => prob (A.R i)) (fun i => prob (A.L i)) x y :=
    sum_congr rfl fun i _ => by rw [mul_comm (prob (A.L i) y)]
  simp_rw [mul_assoc (A.joint _ _) (g _) _,he]
  exact prodLaw_eval A.w (fun i => prob (A.R i)) (fun i => prob (A.L i))
    (fun x y => g x * (f x - f y))

lemma side_test (L R C : Finset V) (hR : ∑ y, prob R y = 1) (g : V → ℝ) :
    (∑ x, ∑ y, prob L x * prob R y * (g x * (bit C x - bit C y))) =
      testValue L C g (cellProb R C) := by
  have hin (x : V) :
      (∑ y, prob L x * prob R y * (g x * (bit C x - bit C y))) =
      (prob L x * (g x * bit C x)) - prob L x * g x * cellProb R C := by
    calc
      _ = ∑ y, ((prob L x * (g x * bit C x)) * prob R y -
              (prob L x * g x) * (prob R y * bit C y)) :=
          sum_congr rfl fun y _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum,hR,mul_one,← mul_sum,sum_bit,sum_prob_cell]
  have hprob (f : V → ℝ) : (∑ x, prob L x * f x) = (∑ x ∈ L, f x) / #L := by
    simp only [prob,ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,div_eq_mul_inv]
    ring
  simp_rw [hin]
  rw [sum_sub_distrib,← sum_mul,hprob (fun x => g x * bit C x),hprob g,testValue]
  simp only [bit,mul_ite,mul_one,mul_zero,sum_ite_mem]
  ring

lemma walk_form (h : A.Regular d M) (C : Finset V) (g : V → ℝ) :
    (A.walk h).form g (bit C) =
      ((∑ i, A.w i * testValue (A.L i) C g (cellProb (A.R i) C)) +
       (∑ i, A.w i * testValue (A.R i) C g (cellProb (A.L i) C))) / 2 := by
  have h1 := A.joint_form g (bit C)
  have h2 := A.swapped_form g (bit C)
  simp_rw [fun i => side_test (A.L i) (A.R i) C (A.right_sum i) g] at h1
  simp_rw [fun i => side_test (A.R i) (A.L i) C (A.left_sum i) g] at h2
  rw [← h1,← h2,Walk.form]
  simp only [← sum_add_distrib,sum_div]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    change (A.joint x y + A.joint y x) / 2 * g x * (bit C x - bit C y) = _
    ring

end
end Erdos1087.AxisFamily

end

-- Adapted from Erdos1087/AxisTilt.lean
section

open Finset OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

variable {d M : ℝ}

def cap (N : ℕ) (d : ℝ) := 3 * decay N d

/-- Extend a bounded-support law by zero. -/
def lawOf {s : ℝ} {B : Finset V} (w : V → ℝ)
    (hl : ∀ x ∈ B, 0 ≤ w x) (ht : ∑ x ∈ B, w x = 1)
    (hh : ∀ x ∈ B, w x ≤ s) (hs : 0 ≤ s) : Law (univ : Finset V) s where
  w x := if x ∈ B then w x else 0
  low x _ := by split; exact hl x (by assumption); exact le_rfl
  high x _ := by split; exact hh x (by assumption); exact hs
  total := by rw [sum_ite_mem,univ_inter,ht]

lemma Law.full_mass {s : ℝ} (p : Law (univ : Finset V) s) (C : Finset V) :
    p.mass C = ∑ x ∈ C, p.w x := by simp [Law.mass]

/-- Tilts are made before choosing a place, grid, level or cut. -/
structure Factor (B : Finset V) (d : ℝ) where
  p : Law (univ : Finset V) (cap (Fintype.card V) d)
  dom : ∀ x, p.w x ≤ 3 * prob B x

namespace Factor
variable {B : Finset V} (h2 : 2 ≤ #B) (hB : (Fintype.card V : ℝ)^d ≤ #B)
include h2 hB
omit [DecidableEq V] in
lemma reciprocal : 1 / (#B:ℝ) ≤ decay (Fintype.card V) d :=
  reciprocal_card (lt_of_lt_of_le (by omega : 0 < #B) (card_le_univ _)) hB

def plain : Factor B d where
  p := {
    w := prob B
    low := fun x _ => prob_pos B x
    total := sum_prob _ (card_pos.mp (by omega))
    high := by
      intro x _
      have hh := reciprocal h2 hB
      unfold cap prob
      split <;> linarith [show (0:ℝ) ≤ 1 / #B by positivity] }
  dom x := by linarith [prob_pos B x]

def tilt {g : V → ℝ}
    (hg : ∀ x, |g x| ≤ 1) : Factor B d :=
  let p := tiltedLaw (B:=B) (fun x _ => hg x) (show 0 < #B by omega) le_rfl
  have hr : 3 / (#B:ℝ) ≤ cap (Fintype.card V) d := by
    unfold cap
    have h := reciprocal h2 hB
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hs : 0 ≤ cap (Fintype.card V) d := le_trans (by positivity) hr
  { p := lawOf p.w p.low p.total (fun x hx => (p.high x hx).trans hr) hs
    dom := by
      intro x
      simp only [lawOf,prob]
      split
      · rename_i hx
        simpa only [mul_one_div] using p.high x hx
      · simp }

lemma plain_mass (C : Finset V) : (plain h2 hB).p.mass C = cellProb B C := by
  rw [Law.full_mass]
  exact sum_prob_cell B C

lemma tilt_mass {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1) (C : Finset V) :
    (tilt h2 hB hg).p.mass C =
      (tiltedLaw (B:=B) (fun x _ => hg x) (show 0 < #B by omega) le_rfl).mass C := by
  simp only [tilt,lawOf,Law.mass,inter_univ,sum_ite_mem,inter_comm]

end Factor
end
end Erdos1087

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)

structure Tilt (d : ℝ) where
  left : ∀ i, Factor (A.L i) d
  right : ∀ i, Factor (A.R i) d

variable {d M : ℝ} (h : A.Regular d M)
def neutral (h : A.Regular d M) : A.Tilt d :=
  ⟨fun i => Factor.plain (A.L2 i) (h.left i),fun i => Factor.plain (A.R2 i) (h.right i)⟩

def tiltLeft (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1) : A.Tilt d :=
  ⟨fun i => Factor.tilt (A.L2 i) (h.left i) hg,(A.neutral h).right⟩

def tiltRight (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1) : A.Tilt d :=
  ⟨(A.neutral h).left,fun i => Factor.tilt (A.R2 i) (h.right i) hg⟩

end
end Erdos1087.AxisFamily

end

-- Adapted from Erdos1087/TiltMass.lean
section

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)

abbrev p (i : I) := (T.left i).p
abbrev q (i : I) := (T.right i).p
abbrev u (i : I) := (T.p i).mass
abbrev v (i : I) := (T.q i).mass
abbrev D (i : I) := (T.p i).distinctMass
abbrev E (i : I) := (T.q i).distinctMass

def joint : V → V → ℝ := prodLaw A.w (fun i => (T.p i).w) (fun i => (T.q i).w)
def variance (C : Finset V) := ∑ i, A.w i * (T.u i C - T.v i C)^2
def absR (C : Finset V) := ∑ i, A.w i * |(T.p i).discr (T.q i) C|
def negR (C : Finset V) := ∑ i, A.w i * negPart (T.u i C) (T.v i C) (T.D i C) (T.E i C)
def same (C : Finset V) := ∑ i, A.w i * (T.D i C + T.E i C)
def single (x : V) := ∑ i, A.w i * ((T.p i).w x + (T.q i).w x)

lemma p0 (i : I) (x : V) : 0 ≤ (T.p i).w x := (T.p i).low x (mem_univ _)
lemma q0 (i : I) (x : V) : 0 ≤ (T.q i).w x := (T.q i).low x (mem_univ _)
lemma u0 (i : I) (C : Finset V) : 0 ≤ T.u i C := ((T.p i).mass_range C).1
lemma v0 (i : I) (C : Finset V) : 0 ≤ T.v i C := ((T.q i).mass_range C).1
lemma sep (i : I) (x : V) : (T.p i).w x * (T.q i).w x = 0 := by
  by_cases hx : x ∈ A.L i
  · have hr := (T.right i).dom x
    have hne := disjoint_left.mp (A.sep i) hx
    simp only [prob,hne,ite_false,mul_zero] at hr
    rw [le_antisymm hr (T.q0 i x),mul_zero]
  · have hl := (T.left i).dom x
    simp only [prob,hx,ite_false,mul_zero] at hl
    rw [le_antisymm hl (T.p0 i x),zero_mul]

lemma joint_nn (x y : V) : 0 ≤ T.joint x y :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (mul_nonneg (T.p0 _ _) (T.q0 _ _))
lemma diag (x : V) : T.joint x x = 0 := by
  unfold joint prodLaw
  simp only [T.sep,mul_zero,sum_const_zero]
lemma total : ∑ x, ∑ y, T.joint x y = 1 :=
  prodLaw_total _ _ _ A.total (fun i => (T.p i).total) (fun i => (T.q i).total)
lemma box_eq (C : Finset V) :
    box T.joint C C = ∑ i, A.w i * (T.u i C * T.v i C) := by
  rw [joint, prodLaw_box]
  simp only [u,v,Law.full_mass]
lemma dominated (x y : V) : T.joint x y ≤ 9 * A.joint x y := by
  unfold joint AxisFamily.joint prodLaw
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (9:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  refine le_trans (mul_le_mul ((T.left i).dom x) ((T.right i).dom y) (T.q0 i y)
    (mul_nonneg (by norm_num) (prob_pos _ _))) ?_
  exact le_of_eq (by ring)
lemma marginal (h : A.Regular d M) (x : V) : T.single x ≤ 3*M*prob univ x := by
  have hh := h.marg x
  rw [A.marginals] at hh
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (3:ℝ),mul_add 3]
  exact mul_le_mul_of_nonneg_left (add_le_add ((T.left i).dom x) ((T.right i).dom x)) (A.nn i)

lemma marginal_eq (x : V) :
    (∑ y, T.joint x y) + (∑ y, T.joint y x) = T.single x := by
  unfold joint prodLaw single
  rw [sum_comm, sum_comm (s := univ (α:=V))]
  simp only [← mul_sum, ← sum_mul, Law.total,one_mul,mul_one,mul_add,sum_add_distrib]

lemma cell_marginal (h : A.Regular d M) (C : Finset V) :
    (∑ i, A.w i * (T.u i C + T.v i C)) ≤ 3*M*dens C := by
  have hx := sum_le_sum (s := C) fun x _ => T.marginal h x
  rw [← mul_sum,sum_prob_cell,cellProb,univ_inter,card_univ] at hx
  unfold single at hx
  rw [sum_comm] at hx
  simp only [← mul_sum,sum_add_distrib] at hx
  simpa only [u,v,Law.full_mass,dens] using hx

lemma square_bound (h : A.Regular d M) (C : Finset V) :
    box T.joint C C ≤ 9 * M * dens C ^ (1+d) := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sq C) (by norm_num : (0:ℝ) ≤ 9))
  simp only [box,mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => T.dominated x y

end
end Erdos1087.AxisFamily.Tilt

end

-- Adapted from Erdos1087/TiltTest.lean
section

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)

variable {d M : ℝ} (h : A.Regular d M)

lemma neutral_pair (h : A.Regular d M) (i : I) (C : Finset V) :
    (A.neutral h).u i C = cellProb (A.L i) C ∧
    (A.neutral h).v i C = cellProb (A.R i) C :=
  ⟨Factor.plain_mass (A.L2 i) (h.left i) C,Factor.plain_mass (A.R2 i) (h.right i) C⟩

lemma neutral_joint (h : A.Regular d M) : (A.neutral h).joint = A.joint := rfl

lemma test_left (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (C : Finset V) :
    (∑ i, A.w i * testValue (A.L i) C g (cellProb (A.R i) C))^2 ≤
      18 * (A.tiltLeft h hg).variance C + 8 * (A.neutral h).variance C := by
  have he := weighted_square univ A.w (fun i => testValue (A.L i) C g (cellProb (A.R i) C))
    (fun i _ => A.nn i)
  rw [A.total,one_mul] at he
  refine he.trans ?_
  unfold Tilt.variance
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := tilt_test (B:=A.L i) (fun x _ => hg x) (show 0 < #(A.L i) from
    lt_of_lt_of_le (by decide : 0 < 2) (A.L2 i)) le_rfl C (cellProb (A.R i) C)
  rw [mul_left_comm (18:ℝ),mul_left_comm (8:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  have ha : (A.tiltLeft h hg).u i C = _ := Factor.tilt_mass (A.L2 i) (h.left i) hg C
  have hb : (A.tiltLeft h hg).v i C = _ := (A.neutral_pair h i C).2
  rw [ha,hb,(A.neutral_pair h i C).1,(A.neutral_pair h i C).2]
  exact ht

lemma test_right (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (C : Finset V) :
    (∑ i, A.w i * testValue (A.R i) C g (cellProb (A.L i) C))^2 ≤
      18 * (A.tiltRight h hg).variance C + 8 * (A.neutral h).variance C := by
  have he := weighted_square univ A.w (fun i => testValue (A.R i) C g (cellProb (A.L i) C))
    (fun i _ => A.nn i)
  rw [A.total,one_mul] at he
  refine he.trans ?_
  unfold Tilt.variance
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := tilt_test (B:=A.R i) (fun x _ => hg x) (show 0 < #(A.R i) from
    lt_of_lt_of_le (by decide : 0 < 2) (A.R2 i)) le_rfl C (cellProb (A.L i) C)
  rw [mul_left_comm (18:ℝ),mul_left_comm (8:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  have ha : (A.tiltRight h hg).v i C = _ := Factor.tilt_mass (A.R2 i) (h.right i) hg C
  have hb : (A.tiltRight h hg).u i C = _ := (A.neutral_pair h i C).1
  rw [ha,hb,(A.neutral_pair h i C).1,(A.neutral_pair h i C).2]
  refine ht.trans (le_of_eq ?_)
  unfold fraction cellProb
  ring

lemma point_test (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (C : Finset V) :
    (A.walk h).form g (bit C) ^ 2 ≤ 9 * ((A.tiltLeft h hg).variance C +
      (A.tiltRight h hg).variance C) + 8 * (A.neutral h).variance C := by
  rw [A.walk_form]
  have hs (x y : ℝ) : ((x+y)/2)^2 ≤ (x^2 + y^2)/2 := by nlinarith [sq_nonneg (x-y)]
  refine (hs _ _).trans ?_
  linarith [A.test_left h hg C,A.test_right h hg C]

theorem tests (h : A.Regular d M) {γ : Finset V → ℝ} (hw : ∀ C, 0 ≤ γ C)
    {B e ε : ℝ} (hB : ∑ C, γ C ≤ B) (he : 0 ≤ e)
    (he' : B * (26 * ε) ≤ e^2)
    (hv : ∀ T : A.Tilt d, ∑ C, γ C * T.variance C ≤ ε) :
    (A.walk h).Tests γ e := by
  intro g hg
  let f C := (A.walk h).form g (bit C)
  have hh : ∑ C, γ C * (f C)^2 ≤ 26*ε := by
    refine le_trans (sum_le_sum (s:=univ) fun C _ =>
      mul_le_mul_of_nonneg_left (A.point_test h hg C) (hw C)) ?_
    simp only [mul_add,mul_left_comm (γ _) (9:ℝ),mul_left_comm (γ _) (8:ℝ),
      sum_add_distrib,← mul_sum]
    linarith [hv (A.tiltLeft h hg),hv (A.tiltRight h hg),hv (A.neutral h)]
  have hs := weighted_square univ γ (fun C => |f C|) (fun C _ => hw C)
  simp only [sq_abs] at hs
  have hγ := sum_nonneg (s := univ) fun C _ => hw C
  exact le_of_sq_le_sq (hs.trans ((mul_le_mul hB hh
    (sum_nonneg fun C _ => mul_nonneg (hw C) (sq_nonneg _)) (hγ.trans hB)).trans he')) he

end
end Erdos1087.AxisFamily

end

-- Adapted from Erdos1087/AxisMoment.lean
section

open Finset Filter
namespace Erdos1087
noncomputable section

/-- Transfer for weighted tests obtained by changing one of the two laws on each axis. -/
theorem eventual_axis_transfer {d B K ω ε : ℝ} (M : ℝ)
    (hd : 0 < d) (hB : 0 < B) (hK : 0 ≤ K) (hω : 0 < ω) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V I : Type*) [Fintype V] [DecidableEq V] [Fintype I]
        (A : AxisFamily V I) (_h : A.Regular d M) (γ : Finset V → ℝ), Fintype.card V = n →
        (∀ C, 0 ≤ γ C) → (∑ C, γ C) ≤ B →
        (∀ T : A.Tilt d, ∑ C, γ C * T.variance C ≤ K * decay n ω) →
        |∑ C, γ C * (box A.joint C C - (∑ x ∈ C, row A.sym x)^2)| < ε := by
  filter_upwards [eventual_walk_transfer (2*M) (Real.sqrt (B*(26*K))) hd hB
    (show 0 < ω/2 by positivity) hε] with n hn
  intro V I iV iD iI A h γ hcard hw hmass hvar
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by have := h.size; omega)
  have htest : B * (26 * (K * decay n ω)) ≤ (Real.sqrt (B*(26*K)) * (n:ℝ)^(-(ω/2)))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    push_cast
    rw [show -(ω/2)*2 = -ω by ring,decay]
    exact le_of_eq (by ring)
  have hh := hn V (A.walk h) γ hcard hw hmass (A.tests h hw hmass
    (by positivity) htest hvar)
  simp only [A.walk_box] at hh
  exact hh

end
end Erdos1087

end

-- Adapted from Erdos1087/Average.lean
section

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)

/-- Arithmetic integral in units of the total scale. -/
def avg (f : Finset m.Q → ℝ) := weightedIntegral m.weight f / m.scale

lemma avg_add (f g : Finset m.Q → ℝ) :
    m.avg (fun C => f C + g C) = m.avg f + m.avg g := by
  simp only [avg,weightedIntegral,mul_add,sum_add_distrib,add_div]

lemma avg_sub (f g : Finset m.Q → ℝ) :
    m.avg (fun C => f C - g C) = m.avg f - m.avg g := by
  simp only [avg,weightedIntegral,mul_sub,sum_sub_distrib,sub_div]

lemma avg_mul (a : ℝ) (f : Finset m.Q → ℝ) :
    m.avg (fun C => a * f C) = a * m.avg f := by
  simp only [avg,weightedIntegral,mul_left_comm _ a,← mul_sum,mul_div_assoc]

lemma avg_mono {f g : Finset m.Q → ℝ} (h : ∀ C, 2 ≤ #C → f C ≤ g C) :
    m.avg f ≤ m.avg g := by
  apply div_le_div_of_nonneg_right _ m.scale_pos.le
  refine sum_le_sum fun C _ => ?_
  by_cases hc : 2 ≤ #C
  · exact mul_le_mul_of_nonneg_left (h C hc) (m.weight_nonneg C)
  simp [m.no_singleton C (by omega)]

lemma avg_nn {f : Finset m.Q → ℝ} (h : ∀ C, 0 ≤ f C) : 0 ≤ m.avg f :=
  div_nonneg (sum_nonneg fun C _ => mul_nonneg (m.weight_nonneg C) (h C)) m.scale_pos.le

lemma avg_pair : m.avg (pairCell univ) ≤ 1 :=
  (div_le_iff₀ m.scale_pos).mpr (show m.W₂ ≤ 1*m.scale by unfold scale; linarith [m.mean_nonneg])

lemma avg_dens_sq : m.avg (fun C => dens C ^ 2) ≤ 2 := by
  have h : m.avg (fun C => dens C ^ 2) ≤ m.avg (fun C => 2 * pairCell univ C) := by
    refine m.avg_mono fun C hc => ?_
    have ht := (uniform_pair_comparison C hc).1
    simp only [cellProb,univ_inter,card_univ] at ht
    unfold dens
    linarith
  rw [avg_mul] at h
  linarith [m.avg_pair]

lemma avg_large {τ : ℝ} (ht : 0 < τ) :
    m.avg (fun C => if τ ≤ dens C then dens C else 0) ≤ 2/τ := by
  rw [le_div_iff₀ ht,mul_comm,← m.avg_mul]
  refine le_trans (m.avg_mono (g := fun C => dens C ^ 2) fun C _ => ?_) m.avg_dens_sq
  split
  · rw [sq]
    exact mul_le_mul_of_nonneg_right ‹τ ≤ dens C› (dens_nonneg C)
  · rw [mul_zero]
    exact sq_nonneg _

lemma avg_const_large {τ : ℝ} (ht : 0 < τ) :
    m.avg (fun C => if τ ≤ dens C then 1 else 0) ≤ 2/τ^2 := by
  rw [le_div_iff₀ (by positivity),mul_comm,← m.avg_mul]
  refine le_trans (m.avg_mono (g := fun C => dens C ^ 2) fun C _ => ?_) m.avg_dens_sq
  split
  · rw [mul_one]
    gcongr
  · rw [mul_zero]
    exact sq_nonneg _

lemma avg_joint (p : m.Q → m.Q → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hd : ∀ x, p x x = 0) (h1 : (∑ x, ∑ y, p x y) = 1)
    (hm : ∀ x, (∑ y, p x y) + (∑ y, p y x) ≤ M * prob univ x) :
    m.avg (fun C => box p C C) ≤ M := by
  apply (div_le_iff₀ m.scale_pos).mpr
  refine (m.dominated_overlap p M hd h1 hm).trans ?_
  unfold scale
  nlinarith [m.w_nonneg,m.mean_nonneg]

lemma avg_sum {J : Type*} [Fintype J] (f : J → Finset m.Q → ℝ) :
    m.avg (fun C => ∑ j, f j C) = ∑ j, m.avg (f j) := by
  simp only [avg,weightedIntegral,mul_sum,← sum_div]
  rw [sum_comm]

lemma avg_weighted {J : Type*} [Fintype J] (w : J → ℝ) (f : J → Finset m.Q → ℝ) :
    m.avg (fun C => ∑ j, w j * f j C) = ∑ j, w j * m.avg (f j) := by
  rw [m.avg_sum (fun j C => w j * f j C)]
  simp_rw [m.avg_mul]

lemma mean_le_scale : m.meanPotential ≤ m.scale := by
  unfold scale
  linarith [m.w_nonneg]

end
end Erdos1087.Model

end

-- Adapted from Erdos1087/TiltAverage.lean
section

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)

lemma cap_nn (n : ℕ) (e : ℝ) : 0 ≤ cap n e := by
  unfold cap decay
  positivity

def signedR (C : Finset V) := ∑ i, A.w i * (T.p i).discr (T.q i) C

lemma same_eq (C : Finset V) :
    T.same C = T.signedR C + 2 * box T.joint C C := by
  rw [signedR,T.box_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Law.discr D E u v
  ring

lemma abs_eq (C : Finset V) :
    T.absR C = T.signedR C + 2 * T.negR C := by
  rw [absR,signedR,negR,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (2:ℝ),← mul_add]
  apply congrArg (A.w i * ·)
  change |T.D i C + T.E i C - 2 * T.u i C * T.v i C| = _
  by_cases hh : 0 ≤ 2 * T.u i C * T.v i C - T.D i C - T.E i C
  · rw [negPart,max_eq_left hh, abs_of_nonpos (by linarith)]
    change _ = T.D i C + T.E i C - 2 * T.u i C * T.v i C + _
    ring
  · rw [negPart,max_eq_right (le_of_not_ge hh),abs_of_nonneg (by linarith),mul_zero,add_zero]
    rfl

lemma abs_nn (C : Finset V) : 0 ≤ T.absR C :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (abs_nonneg _)

lemma neg_nn (C : Finset V) : 0 ≤ T.negR C :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (le_max_right _ _)

lemma same_nn (hs : cap (Fintype.card V) d ≤ 1/2) (C : Finset V) :
    0 ≤ T.same C :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i)
    (add_nonneg ((T.p i).distinct_bounds hs C).1 ((T.q i).distinct_bounds hs C).1)

end
end Erdos1087.AxisFamily.Tilt

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
variable {I : Type*} [Fintype I] {A : AxisFamily m.Q I} {d M : ℝ} (T : A.Tilt d)

lemma signed_est (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2) :
    m.avg T.signedR ≤ 12*M * cap (Fintype.card m.Q) d := by
  let s := cap (Fintype.card m.Q) d
  have hs0 : 0 ≤ s := AxisFamily.Tilt.cap_nn _ _
  have hM : 0 ≤ M := by linarith [h.bound]
  have hsx (i : I) :
      weightedIntegral m.weight ((T.p i).discr (T.q i)) ≤
        4*s * ∑ x, ((T.p i).w x + (T.q i).w x) * m.potential x := by
    simp only [add_mul,sum_add_distrib]
    exact (le_abs_self _).trans ((T.p i).signed_comparison (T.q i) hs _
      m.offset m.potential m.potential_nonneg m.weighted_identity (T.sep i))
  have hg : ∑ x, T.single x * m.potential x ≤ 3*M * m.meanPotential := by
    rw [meanPotential,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (T.marginal h x) (m.potential_nonneg x)
  unfold AxisFamily.Tilt.signedR
  rw [m.avg_weighted A.w (fun i => (T.p i).discr (T.q i))]
  simp only [avg,← mul_div_assoc,← sum_div]
  apply (div_le_iff₀ m.scale_pos).mpr
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsx i) (A.nn i)) ?_
  simp only [mul_left_comm (A.w _) (4*s),← mul_sum]
  have he : (∑ i, A.w i * ∑ x, ((T.p i).w x + (T.q i).w x) * m.potential x) =
      ∑ x, T.single x * m.potential x := by
    simp only [AxisFamily.Tilt.single,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (hg.trans
    (mul_le_mul_of_nonneg_left m.mean_le_scale (by positivity))) (by positivity : 0 ≤ 4*s)) ?_
  exact le_of_eq (by unfold s; ring)

lemma avg_abs_le (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2) :
    m.avg T.absR ≤ 12*M * cap (Fintype.card m.Q) d + 2 * m.avg T.negR := by
  have he : T.absR = fun C => T.signedR C + 2 * T.negR C := funext T.abs_eq
  rw [he,m.avg_add,m.avg_mul]
  exact add_le_add_left (m.signed_est T h hs) _

lemma avg_same_le (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2) :
    m.avg T.same ≤ 12*M := by
  have he : T.same = fun C => T.signedR C + 2 * box T.joint C C := funext T.same_eq
  rw [he,m.avg_add,m.avg_mul]
  have hg := m.avg_joint T.joint (3*M) (by linarith [h.bound]) T.diag T.total
    (fun x => (T.marginal_eq x).trans_le (T.marginal h x))
  nlinarith [m.signed_est T h hs,h.bound]

/-- The part of a tilted product for which its left cell mass is small. -/
def lightPart (τ ε : ℝ) (C : Finset m.Q) : ℝ :=
  if dens C ≤ τ then ∑ i, A.w i * (if T.u i C ≤ ε then T.u i C * T.v i C else 0) else 0

lemma light_nn (τ ε : ℝ) (C : Finset m.Q) : 0 ≤ m.lightPart T τ ε C := by
  rw [lightPart]
  split
  · refine sum_nonneg fun i _ => mul_nonneg (A.nn i) ?_
    split
    · exact mul_nonneg (T.u0 i C) (T.v0 i C)
    · exact le_rfl
  · exact le_rfl

lemma neg_large (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2)
    (C : Finset m.Q) :
    T.negR C ≤ cap (Fintype.card m.Q) d * (3*M*dens C) := by
  have hs0 := AxisFamily.Tilt.cap_nn (Fintype.card m.Q) d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.cell_marginal h C) hs0)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hp := (T.p i).distinct_bounds hs C
  have hq := (T.q i).distinct_bounds hs C
  rw [mul_left_comm (cap _ _)]
  exact mul_le_mul_of_nonneg_left (negative_estimate hs0 (T.u0 i C) (T.v0 i C)
    hp.1 hq.1 hp.2.1 hq.2.1).2 (A.nn i)

lemma neg_light (hs : cap (Fintype.card m.Q) d ≤ 1/2) {τ ε : ℝ}
    (hε : 0 < ε) (he : 2 * cap (Fintype.card m.Q) d ≤ ε) (C : Finset m.Q)
    (hc : dens C ≤ τ) :
    T.negR C ≤ (4 * cap (Fintype.card m.Q) d / ε) * T.same C + 2*m.lightPart T τ ε C := by
  have hs0 := AxisFamily.Tilt.cap_nn (Fintype.card m.Q) d
  rw [lightPart,if_pos hc,AxisFamily.Tilt.same,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp := (T.p i).distinct_bounds hs C
  have hq := (T.q i).distinct_bounds hs C
  rw [mul_left_comm (_ / ε),mul_left_comm (2:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  split
  · refine le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (add_nonneg hp.1 hq.1)) ?_
    rw [← mul_assoc]
    exact (negative_estimate hs0 (T.u0 i C) (T.v0 i C) hp.1 hq.1 hp.2.1 hq.2.1).1
  · rw [mul_zero, add_zero,div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm _ ε]
    exact negative_large hs0 he (T.u0 i C) (T.v0 i C) hp.1 hq.1 hp.2.1 hq.2.1
      ((le_of_not_ge ‹¬ T.u i C ≤ ε›).trans (le_max_left _ _))

theorem tilt_bound (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2)
    {τ ε : ℝ} (ht : 0 < τ) (hε : 0 < ε) (he : 2 * cap (Fintype.card m.Q) d ≤ ε) :
    m.avg T.absR ≤ 12*M * cap (Fintype.card m.Q) d +
      2 * ((4 * cap (Fintype.card m.Q) d / ε) * (12*M) + 2 * m.avg (m.lightPart T τ ε) +
        (cap (Fintype.card m.Q) d * (3*M)) * (2/τ)) := by
  have hs0 := AxisFamily.Tilt.cap_nn (Fintype.card m.Q) d
  have hM : 0 ≤ M := by linarith [h.bound]
  refine (m.avg_abs_le T h hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by norm_num)))
  let s := cap (Fintype.card m.Q) d
  have hp : m.avg T.negR ≤ m.avg (fun C =>
      (4*s/ε*T.same C + 2*m.lightPart T τ ε C) +
        s*(3*M)*(if τ ≤ dens C then dens C else 0)) := by
    refine m.avg_mono fun C _ => ?_
    have hn : 0 ≤ s := hs0
    rcases le_total (dens C) τ with hc|hc
    · refine le_add_of_le_of_nonneg (m.neg_light T hs hε he C hc) ?_
      apply mul_nonneg (by positivity)
      split
      · exact dens_nonneg _
      · exact le_rfl
    · refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by positivity) (T.same_nn hs C))
        (mul_nonneg (by norm_num) (m.light_nn T τ ε C))) ?_
      rw [if_pos hc,mul_assoc]
      exact m.neg_large T h hs C
  rw [m.avg_add,m.avg_add,m.avg_mul,m.avg_mul,m.avg_mul] at hp
  refine hp.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (m.avg_same_le T h hs)
    (by positivity)) le_rfl) (mul_le_mul_of_nonneg_left (m.avg_large ht) (by positivity)))

def largeWeight (τ : ℝ) (C : Finset m.Q) : ℝ :=
  if τ ≤ dens C then m.weight C / m.scale else 0

lemma largeWeight_nn (τ : ℝ) (C : Finset m.Q) : 0 ≤ m.largeWeight τ C := by
  unfold largeWeight
  split
  · exact div_nonneg (m.weight_nonneg C) m.scale_pos.le
  · exact le_rfl

lemma largeWeight_total {τ : ℝ} (ht : 0 < τ) : ∑ C, m.largeWeight τ C ≤ 2/τ^2 := by
  simpa only [avg,weightedIntegral,largeWeight,sum_div,mul_ite,mul_one,mul_zero,ite_div,
    zero_div] using m.avg_const_large ht

lemma largeWeight_eval (τ : ℝ) (f : Finset m.Q → ℝ) :
    ∑ C, m.largeWeight τ C * f C = m.avg (fun C => if τ ≤ dens C then f C else 0) := by
  simp only [avg,weightedIntegral,largeWeight,sum_div,ite_mul,zero_mul,mul_ite,mul_zero,
    ite_div,zero_div,div_mul_eq_mul_div]

lemma variance_bound (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2)
    {η : ℝ} (hη : 0 < η) :
    (∑ C, m.largeWeight η C * T.variance C) ≤ m.avg T.absR +
      (cap (Fintype.card m.Q) d * (3*M)) * (2/η) := by
  let s := cap (Fintype.card m.Q) d
  have hs0 : 0 ≤ s := AxisFamily.Tilt.cap_nn _ _
  have hM : 0 ≤ M := by linarith [h.bound]
  rw [m.largeWeight_eval]
  have hp : m.avg (fun C => if η ≤ dens C then T.variance C else 0) ≤
      m.avg (fun C => T.absR C + s*(3*M)*(if η ≤ dens C then dens C else 0)) := by
    refine m.avg_mono fun C _ => ?_
    split
    · rw [mul_assoc]
      refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (T.cell_marginal h C) hs0))
      rw [AxisFamily.Tilt.absR,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm s,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (A.nn i)
      have hp : T.u i C ^ 2 - s * T.u i C ≤ T.D i C := ((T.p i).distinct_bounds hs C).2.1
      have hq : T.v i C ^ 2 - s * T.v i C ≤ T.E i C := ((T.q i).distinct_bounds hs C).2.1
      change _ ≤ |T.D i C + T.E i C - 2*T.u i C*T.v i C| + _
      linarith [le_abs_self (T.D i C + T.E i C - 2*T.u i C*T.v i C)]
    · rw [mul_zero,add_zero]
      exact T.abs_nn C
  rw [m.avg_add,m.avg_mul] at hp
  exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.avg_large hη) (by positivity)))

end
end Erdos1087.Model

end

-- Adapted from Erdos1087/Marked.lean
section

/-
Adapted in part from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/SmallCells.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: allow an arbitrary subprobability dominated by each shell law.
-/

open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087.Marked
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]

def active (d : Depth P) (p v : P → ℝ) (x : P) (τ lam r : ℝ) : ℝ := by
  classical
  exact if ¬d.sourceGiant x r ∧ dens (d.cell r x) ≤ τ ∧ mass p (d.cell r x) < lam
    then mass v (d.cell r x) else 0

def out (d : Depth P) (v : P → ℝ) (t : ℝ) : ℝ := ∑ y, v y * d.outsideIndicator t y

omit [DecidableEq P] in
lemma active_measurable (d : Depth P) (p v : P → ℝ) (x : P) (τ lam : ℝ) :
    Measurable (active d p v x τ lam) := by
  classical
  let f : Finset P → ℝ := fun C => if ¬Fintype.card P < 2*C.card ∧ dens C ≤ τ ∧ mass p C < lam
      then mass v C else 0
  have h := (measurable_of_finite f).comp (d.measurable_cell x)
  have he : active d p v x τ lam = f ∘ (fun r => d.cell r x) := by
    funext r
    by_cases hg : Fintype.card P < 2*(d.cell r x).card
    · simp [active,f,Depth.sourceGiant,hg]
    · simp [active,f,Depth.sourceGiant,hg,Nat.not_lt.mp hg]
  rw [he]
  exact h

omit [Fintype P] [DecidableEq P] in
lemma mass_dom {p v : P → ℝ} (hvp : ∀ y, v y ≤ p y) (C : Finset P) :
    mass v C ≤ mass p C := sum_le_sum fun y _ => hvp y

omit [DecidableEq P] in
lemma active_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) (x : P) (hx : p x = 0)
    (v : P → ℝ) (hv : ∀ y, 0 ≤ v y) (hvp : ∀ y, v y ≤ p y)
    (τ lam : ℝ) : Integrable (active d p v x τ lam) := by
  classical
  apply (nongiantMass_integrable d hn p hp h1 x hx).mono'
    (active_measurable d p v x τ lam).aestronglyMeasurable
  filter_upwards with r
  unfold active nongiantMass
  split_ifs <;> simp_all [abs_of_nonneg (mass_nonneg hv (d.cell r x)),mass_nonneg hp,mass_dom hvp]

lemma out_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P) (v : P → ℝ) :
    Integrable (out d v) :=
  integrable_finsetSum _ fun y _ => (d.integrable_outsideIndicator hn y).const_mul _

lemma out_integral (d : Depth P) (hn : 2 ≤ Fintype.card P) (v : P → ℝ) :
    ∫ t, out d v t = ∑ y, v y * d.potential y := by
  unfold out
  rw [integral_finsetSum _ (fun y _ => (d.integrable_outsideIndicator hn y).const_mul _)]
  simp only [integral_const_mul,Depth.potential]

lemma diff_out (d : Depth P) (x : P) (v : P → ℝ) (hv : ∀ y, 0 ≤ v y)
    (C : Finset P) (t : ℝ) (hg : d.sourceGiant x t) :
    mass v (C \ d.cell t x) ≤ out d v t := by
  classical
  rw [mass_as_sum]
  refine sum_le_sum fun y _ => ?_
  split
  · rename_i hy
    have hc : d.cell t x ∈ d.giants t := (d.mem_giants t _).mpr ⟨d.cell_mem_cells t x,hg⟩
    have he : (d.giants t).Nonempty := ⟨_,hc⟩
    have hyo : y ∉ d.giant t := by rw [d.giant_eq hc]; exact (mem_sdiff.mp hy).2
    simp [Depth.outsideIndicator,he,hyo]
  · exact mul_nonneg (hv y) (d.outsideIndicator_bounds t y).1

lemma active_level (d d' : Depth P) (p : P → ℝ) (hp : ∀ y, 0 ≤ p y)
    (h1 : ∑ y, p y = 1) (x : P) (v : P → ℝ) (hv : ∀ y, 0 ≤ v y) (hvp : ∀ y, v y ≤ p y)
    (h H T lam r : ℝ) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2) :
    active d p v x T lam r ≤
      2*lam*nongiantMass d' p x (h-r-H) + lam*straddle d' x h H r +
      minusError d d' p x h H r + plusError d d' p x h H r +
      out d' v (h-r+H) := by
  classical
  have hminus : 0 ≤ minusError d d' p x h H r := mass_nonneg hp _
  have hplus : 0 ≤ plusError d d' p x h H r := mass_nonneg hp _
  have hnbr : 0 ≤ out d' v (h-r+H) :=
    sum_nonneg fun y _ => mul_nonneg (hv y) (d'.outsideIndicator_bounds _ y).1
  have hng := nongiantMass_nonneg d' p hp x (h-r-H)
  have hstr : 0 ≤ straddle d' x h H r := by unfold straddle; split_ifs <;> norm_num
  unfold active
  split_ifs with ha
  · have hm := mass_dom hvp (d.cell r x)
    by_cases hg : d'.sourceGiant x (h-r-H)
    · by_cases hg' : d'.sourceGiant x (h-r+H)
      · have hd := diff_out d' x v hv (d.cell r x) (h-r+H) hg'
        have he := mass_diff_inter v (d.cell r x) (d'.cell (h-r+H) x)
        have hi : mass v (d.cell r x ∩ d'.cell (h-r+H) x) ≤ plusError d d' p x h H r :=
          mass_dom hvp _
        linarith [mul_nonneg hlam hstr,mul_nonneg hlam hng]
      · have hs : straddle d' x h H r = 1 := by simp [straddle,hg,hg']
        rw [hs]
        linarith [ha.2.2,mul_nonneg hlam hng]
    · have hone := small_case_one p hp h1 (d.cell r x) (d'.cell (h-r-H) x) lam hlam hlam2 ha.2.2.le
      have hnge : nongiantMass d' p x (h-r-H) = mass p (d'.cell (h-r-H) x) := by
        simp [nongiantMass,hg]
      rw [hnge]
      change mass p (d.cell r x) ≤ _ + minusError d d' p x h H r at hone
      linarith [mul_nonneg hlam hstr]
  · positivity

lemma active_bound (d d' : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (x : P) (hx : p x = 0)
    (v : P → ℝ) (hv : ∀ y, 0 ≤ v y) (hvp : ∀ y, v y ≤ p y) (h H T lam : ℝ)
    (hH : 0 ≤ H) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2) :
    (∫ r, active d p v x T lam r) ≤
      2*lam*(∑ y, p y * ∫ r, d'.pairOverlap r x y) + 2*lam*H +
      (∑ y, p y * max (|d.value x y+d'.value x y-h|-H) 0) +
      ∑ y, v y * d'.potential y := by
  classical
  have hshift₁ (r : ℝ) : h-r-H = (h-H)-r := by ring
  have hshift₂ (r : ℝ) : h-r+H = (h+H)-r := by ring
  have hi₁ : Integrable (fun r => 2*lam*nongiantMass d' p x (h-r-H)) := by
    simp_rw [hshift₁]
    exact ((integrable_comp_sub_left _ (h-H)).mpr (nongiantMass_integrable d' hn p hp h1 x hx)).const_mul _
  have hi₂ : Integrable (fun r => lam*straddle d' x h H r) :=
    (straddle_integrable d' hn x h H).const_mul _
  have hi₃ := (minusError_integrable d d' p x hx h H).add (plusError_integrable d d' p x hx h H)
  have hi₄ : Integrable (fun r => out d' v (h-r+H)) := by
    simp_rw [hshift₂]
    exact (integrable_comp_sub_left _ (h+H)).mpr (out_integrable d' hn v)
  have hb := integral_mono (active_integrable d hn p hp h1 x hx v hv hvp T lam)
    (((hi₁.add hi₂).add hi₃).add hi₄) (fun r => by
      have hh := active_level d d' p hp h1 x v hv hvp h H T lam r hlam hlam2
      dsimp only [Pi.add_apply]
      linarith)
  simp only [Pi.add_apply] at hb
  have he₁ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
  have he₂ := integral_add (hi₁.add hi₂) hi₃
  have he₃ := integral_add hi₁ hi₂
  simp only [Pi.add_apply] at he₁ he₂ he₃
  rw [he₁,he₂,he₃] at hb
  rw [integral_const_mul,integral_const_mul] at hb
  simp_rw [hshift₁,hshift₂] at hb
  rw [integral_sub_left_eq_self,integral_sub_left_eq_self,
    out_integral d' hn v,errors_integral d d' p x hx h H hH] at hb
  have hs : (∫ r, straddle d' x h H r) = 2*H := d'.straddle_integral hn x h H hH
  rw [hs] at hb
  have hng := mul_le_mul_of_nonneg_left (integral_nongiantMass_bound d' hn p hp h1 x hx)
    (show 0 ≤ 2*lam by positivity)
  linarith

end
end Erdos1087.Marked

end

-- Adapted from Erdos1087/ShellLaw.lean
section

open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section

/-- Source and conditional endpoint law of a random distance shell. -/
structure ShellLaw (V J : Type*) [Fintype V] [Fintype J] where
  w : J → ℝ
  p : J → V → ℝ
  x : J → V
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1
  pos : ∀ j y, 0 ≤ p j y
  unit : ∀ j, ∑ y, p j y = 1
  off : ∀ j, p j (x j) = 0

namespace ShellLaw
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (S : ShellLaw V J)

abbrev joint := edgeLaw S.w S.p S.x
abbrev square := edgeCell S.w S.p S.x

lemma joint_nn (x y : V) : 0 ≤ S.joint x y := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (S.nn j) (S.pos j y)
  · exact le_rfl

lemma diag (x : V) : S.joint x x = 0 := edgeLaw_diag S.w S.p S.x S.off x

lemma edge_expectation (w : J → ℝ) (p : J → V → ℝ) (x : J → V) (f : V → V → ℝ) :
    ∑ a, ∑ b, edgeLaw w p x a b * f a b =
      ∑ j, w j * ∑ y, p j y * f (x j) y := by
  have hb (a : V) :
      (∑ b, edgeLaw w p x a b * f a b) =
        ∑ j, if x j = a then w j * ∑ b, p j b * f a b else 0 := by
    simp only [edgeLaw,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : x j = a <;> simp [h,mul_sum,mul_assoc]
  simp_rw [hb]
  rw [sum_comm]
  simp

lemma joint_total : ∑ a, ∑ b, S.joint a b = 1 := by
  simpa only [mul_one,S.unit,S.total] using edge_expectation S.w S.p S.x (fun _ _ => 1)

lemma square_nn (C : Finset V) : 0 ≤ S.square C :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => S.joint_nn a b

def moment (C : Finset V) : ℝ :=
  ∑ j, S.w j * (if S.x j ∈ C then (mass (S.p j) C)^2 else 0)

structure Control (d M : ℝ) : Prop where
  size : 2 ≤ Fintype.card V
  bound : 1 ≤ M
  pos : 0 < d
  marg : ∀ x, (∑ y, S.joint x y) + (∑ y, S.joint y x) ≤ M * prob univ x
  moment : ∀ C, 2 ≤ #C → S.moment C ≤
    M * (dens C ^ d + decay (Fintype.card V) d) * pairCell univ C

/-- The cell functional vanishes on singletons, which may persist over infinite rays. -/
structure Test (F : Finset V → ℝ) : Prop where
  nn : ∀ C, 0 ≤ F C
  zero : ∀ C, #C ≤ 1 → F C = 0

/-- Sufficient conditions at each pair of nested hierarchies. Each coordinate
has its own error functional. R is a submeasure dominated by 18 times the
full law. The column estimate is required only on complements of giants. -/
structure Cover (F g g' : Finset V → ℝ) (τ c c' : ℝ) : Prop where
  test : Test F
  old : Test g
  new : Test g'
  comp : ∀ C, F C ≤ c * dens C
  parts : ∀ D D' : Depth V, ∃ R : V → V → ℝ,
    (∀ x y, 0 ≤ R x y) ∧ (∀ x y, R x y ≤ 18 * S.joint x y) ∧
    (∀ r C, C ∈ D.cells r → F C ≤ g C + (if dens C ≤ τ then box R C C else 0)) ∧
    (∀ r G, G ∈ D'.giants r → (∑ y ∈ Gᶜ, ∑ x, R x y) ≤ g' Gᶜ + c' * dens Gᶜ)

lemma disintegrate {R : V → V → ℝ} (hr : ∀ x y, 0 ≤ R x y)
    (hb : ∀ x y, R x y ≤ 18 * S.joint x y) :
    ∃ v : J → V → ℝ, (∀ j y, 0 ≤ v j y) ∧ (∀ j y, v j y ≤ S.p j y) ∧
      (∀ x y, R x y = 18 * edgeLaw S.w v S.x x y) := by
  let θ (x y : V) := R x y / (18 * S.joint x y)
  have hlo (x y : V) : 0 ≤ θ x y :=
    div_nonneg (hr x y) (mul_nonneg (by norm_num) (S.joint_nn x y))
  have hhi (x y : V) : θ x y ≤ 1 := by
    by_cases h : S.joint x y = 0
    · simp [θ,h]
    · exact (div_le_one (mul_pos (by norm_num) (lt_of_le_of_ne (S.joint_nn x y) (Ne.symm h)))).mpr
        (hb x y)
  refine ⟨fun j y => S.p j y * θ (S.x j) y,fun j y => mul_nonneg (S.pos j y) (hlo _ _),
    fun j y => mul_le_of_le_one_right (S.pos j y) (hhi _ _),?_⟩
  intro x y
  have hprod : R x y = 18 * (S.joint x y * θ x y) := by
    rw [← mul_assoc]
    by_cases h : S.joint x y = 0
    · have hz := hb x y
      rw [h,mul_zero] at hz
      rw [h,mul_zero,zero_mul]
      exact le_antisymm hz (hr x y)
    · exact (mul_div_cancel₀ (R x y) (mul_ne_zero (by norm_num) h)).symm
  refine hprod.trans (congrArg ((18:ℝ) * ·) ?_)
  rw [joint,edgeLaw,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : S.x j = x <;> simp [h,mul_assoc]

end ShellLaw
end
end Erdos1087

end

-- Adapted from Erdos1087/ShellSplit.lean
section

/-
Adapted in part from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/FiberOverlap.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use the shell second moment, an arbitrary dominated law and separate complement costs.
-/

open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
namespace ShellLaw
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (S : ShellLaw V J)

variable {d M τ lam c c' : ℝ} {v : J → V → ℝ} {R : V → V → ℝ}
variable {F g g' : Finset V → ℝ}

def fee (n : ℕ) (d M τ lam : ℝ) : ℝ := M * (τ^d + decay n d) / lam

lemma fee_nn (hM : 1 ≤ M) (ht : 0 < τ) (hl : 0 < lam) (n : ℕ) (d : ℝ) :
    0 ≤ fee n d M τ lam := by
  have : 0 < M := by linarith
  unfold fee decay
  positivity

def part (v : J → V → ℝ) (lam : ℝ) (C : Finset V) : ℝ :=
  ∑ j, S.w j * (if S.x j ∈ C ∧ mass (S.p j) C < lam then mass (v j) C else 0)

lemma charge (h : S.Control d M) (hl : 0 < lam)
    (C : Finset V) (hc : dens C ≤ τ) :
    S.moment C / lam ≤ fee (Fintype.card V) d M τ lam * pairCell univ C := by
  have hM : 0 ≤ M := by linarith [h.bound]
  rw [fee,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  by_cases hC : 2 ≤ #C
  · refine (h.moment C hC).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (dens_nonneg C) hc h.pos.le)
        le_rfl) hM) (pairCell_nonneg _ _)
  · have hc' : #C ≤ 1 := by omega
    rw [singleton_pairCell _ C hc',mul_zero]
    apply le_of_eq
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : S.x i ∈ C
    · have he : C = {S.x i} := eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun y hy => card_le_one.mp hc' y hy (S.x i) hi⟩
      simp [he,mass,S.off]
    · simp [hi]

lemma box_charge (h : S.Control d M) (hl : 0 < lam)
    (hvp : ∀ j y, v j y ≤ S.p j y) (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (C : Finset V) (hc : dens C ≤ τ) :
    box R C C ≤ 18 * (fee (Fintype.card V) d M τ lam * pairCell univ C + S.part v lam C) := by
  have he : box R C C = 18 * edgeCell S.w v S.x C := by
    simp only [box,hr,edgeCell,mul_sum]
  rw [he,edgeCell_formula]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (add_le_add (S.charge h hl C hc) (le_refl _))
  rw [moment,part,sum_div,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_div_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (S.nn i)
  by_cases hi : S.x i ∈ C
  · simp only [hi,ite_true,true_and]
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rename_i hh
      rw [add_zero]
      refine (Marked.mass_dom (hvp i) C).trans ?_
      rw [le_div_iff₀ hl,sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hh) (mass_nonneg (S.pos i) C)
  · simp [hi]

lemma active_sum (D : Depth V) (v : J → V → ℝ) (τ lam r : ℝ) :
    (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ then S.part v lam C else 0) =
      ∑ i, S.w i * Marked.active D (S.p i) (v i) (S.x i) τ lam r := by
  classical
  have he (C : Finset V) :
      (if ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ then S.part v lam C else 0) =
      ∑ i, S.w i * (if S.x i ∈ C then
        (if ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ ∧ mass (S.p i) C < lam then mass (v i) C else 0) else 0) := by
    by_cases h : ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ
    · simp only [h,part]
      apply sum_congr rfl
      intro i _
      by_cases hx : S.x i ∈ C <;> simp [hx]
    · simp only [h,ite_false]
      symm
      apply sum_eq_zero
      intro i _
      split_ifs with hx hh
      · exact False.elim (h ⟨hh.1,hh.2.1⟩)
      · exact mul_zero _
      · exact mul_zero _
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,D.sum_source_cell]
  congr 1
  unfold Marked.active Depth.sourceGiant
  split_ifs <;> rfl

lemma dens_comp (D : Depth V) (r : ℝ) :
    (∑ C ∈ D.giants r, dens Cᶜ) = (∑ y, D.outsideIndicator r y)/(Fintype.card V:ℝ) := by
  simpa only [dens,cellProb,univ_inter,card_univ] using D.sum_complement_prob r

lemma split_level (D : Depth V) (h : S.Control d M) (a : S.Cover F g g' τ c c')
    (ht : 0 < τ) (hl : 0 < lam)
    (hvp : ∀ j y, v j y ≤ S.p j y) (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r C, C ∈ D.cells r → F C ≤ g C + (if dens C ≤ τ then box R C C else 0))
    (r : ℝ) :
    D.sumCells F r ≤ D.sumCells g r +
      18 * (fee (Fintype.card V) d M τ lam * D.sumCells (pairCell univ) r +
      ∑ i, S.w i * Marked.active D (S.p i) (v i) (S.x i) τ lam r) +
      c/(Fintype.card V:ℝ) * (∑ y, D.outsideIndicator r y) := by
  let k := fee (Fintype.card V) d M τ lam
  have hk : 0 ≤ k := fee_nn h.bound ht hl _ _
  have hactual :
      (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then F C else 0) ≤
      (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then g C else 0) +
      18 * (k * (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then pairCell univ C else 0) +
        ∑ i, S.w i * Marked.active D (S.p i) (v i) (S.x i) τ lam r) := by
    rw [← S.active_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun C hC => ?_
    by_cases hg : ¬Fintype.card V < 2*C.card
    · simp only [hg,not_false_eq_true,ite_true,true_and]
      have hb := hc r C hC
      by_cases ht' : dens C ≤ τ
      · rw [if_pos ht'] at hb ⊢
        exact hb.trans (add_le_add le_rfl (S.box_charge h hl hvp hr C ht'))
      · simp only [ht',ite_false,add_zero] at hb ⊢
        exact le_add_of_le_of_nonneg hb (mul_nonneg (by norm_num) (mul_nonneg hk (pairCell_nonneg _ _)))
    · simp [hg]
  have hgiant : (∑ C ∈ D.giants r, F Cᶜ) ≤
      c/(Fintype.card V:ℝ) * (∑ y, D.outsideIndicator r y) := by
    rw [div_mul_eq_mul_div,mul_div_assoc,← dens_comp,mul_sum]
    exact sum_le_sum fun C _ => a.comp _
  have h₁ := sum_nonneg (s:=D.giants r) (fun C _ => a.old.nn Cᶜ)
  have h₂ := mul_nonneg hk (sum_nonneg (s:=D.giants r) (fun C _ => pairCell_nonneg univ Cᶜ))
  rw [D.sumCells_split,D.sumCells_split,D.sumCells_split]
  dsimp only [k] at hactual h₂
  linarith

lemma integrated_split (D : Depth V) (h : S.Control d M) (a : S.Cover F g g' τ c c')
    (ht : 0 < τ) (hl : 0 < lam)
    (hv : ∀ j y, 0 ≤ v j y) (hvp : ∀ j y, v j y ≤ S.p j y)
    (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r C, C ∈ D.cells r → F C ≤ g C + (if dens C ≤ τ then box R C C else 0)) :
    weightedIntegral D.mass F ≤ weightedIntegral D.mass g +
      18 * (fee (Fintype.card V) d M τ lam * weightedIntegral D.mass (pairCell univ) +
      ∑ i, S.w i * ∫ r, Marked.active D (S.p i) (v i) (S.x i) τ lam r) +
      c/(Fintype.card V:ℝ) * (∑ y, D.potential y) := by
  have hn := h.size
  let k := fee (Fintype.card V) d M τ lam
  have h₀ := D.integrable_sumCells hn g a.old.zero
  have h₁ := (D.integrable_sumCells hn (pairCell univ) (singleton_pairCell _)).const_mul k
  have h₂ := integrable_finsetSum (s:=univ) fun i _ =>
    (Marked.active_integrable D hn (S.p i) (S.pos i) (S.unit i) (S.x i) (S.off i)
      (v i) (hv i) (hvp i) τ lam).const_mul (S.w i)
  have h₃ := (h₁.add h₂).const_mul (18:ℝ)
  have h₄ := (integrable_finsetSum (s:=univ) (fun y _ =>
    D.integrable_outsideIndicator hn y)).const_mul (c/Fintype.card V)
  have hb := integral_mono (D.integrable_sumCells hn F a.test.zero) ((h₀.add h₃).add h₄)
    (fun r => S.split_level D h a ht hl hvp hr hc r)
  have ha := integral_add (h₀.add h₃) h₄
  have hb' := integral_add h₀ h₃
  have hz := integral_add h₁ h₂
  simp only [Pi.add_apply] at ha hb' hb
  rw [ha,hb',integral_const_mul,hz] at hb
  rw [integral_const_mul,integral_const_mul,D.integral_sumCells hn F a.test.zero,
    D.integral_sumCells hn g a.old.zero,D.integral_sumCells hn _ (singleton_pairCell _),
    integral_finsetSum _ (fun y _ => D.integrable_outsideIndicator hn y),
    integral_finsetSum _ (fun i _ =>
      (Marked.active_integrable D hn (S.p i) (S.pos i) (S.unit i) (S.x i) (S.off i)
        (v i) (hv i) (hvp i) τ lam).const_mul (S.w i))] at hb
  simp only [integral_const_mul] at hb
  exact hb

lemma out_level (D : Depth V) (hg : Test g')
    (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r G, G ∈ D.giants r → (∑ y ∈ Gᶜ, ∑ x, R x y) ≤ g' Gᶜ + c' * dens Gᶜ)
    (r : ℝ) :
    18 * (∑ i, S.w i * Marked.out D (v i) r) ≤
      D.sumCells g' r + c'/(Fintype.card V:ℝ) * (∑ y, D.outsideIndicator r y) := by
  have he : 18 * (∑ i, S.w i * Marked.out D (v i) r) =
      ∑ y, (∑ x, R x y) * D.outsideIndicator r y := by
    rw [show (∑ i, S.w i * Marked.out D (v i) r) =
        ∑ x, ∑ y, edgeLaw S.w v S.x x y * D.outsideIndicator r y from
        (edge_expectation S.w v S.x (fun _ y => D.outsideIndicator r y)).symm]
    rw [sum_comm]
    simp only [hr,← mul_sum,← sum_mul,mul_assoc]
  rw [he,D.sumCells_split,div_mul_eq_mul_div,mul_div_assoc,← dens_comp]
  have h0 : 0 ≤ ∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then g' C else 0 :=
    sum_nonneg fun C _ => by split <;> first | exact hg.nn C | exact le_rfl
  by_cases hh : (D.giants r).Nonempty
  · obtain ⟨G,hG⟩ := hh
    have hs : D.giants r = {G} := Finset.ext fun C => by
      rw [mem_singleton]
      exact ⟨fun hC => D.giants_unique hC hG,fun h => h ▸ hG⟩
    have ho (y : V) : D.outsideIndicator r y = if y ∈ Gᶜ then 1 else 0 := by
      simp [Depth.outsideIndicator,D.giant_eq hG,hs]
    simp only [ho,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter,hs,sum_singleton]
    linarith [hc r G hG]
  · have hs := not_nonempty_iff_eq_empty.mp hh
    simpa [Depth.outsideIndicator,hs] using h0

lemma out_int (D : Depth V) (hn : 2 ≤ Fintype.card V) (hg : Test g')
    (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r G, G ∈ D.giants r → (∑ y ∈ Gᶜ, ∑ x, R x y) ≤ g' Gᶜ + c' * dens Gᶜ) :
    18 * (∑ i, S.w i * ∑ y, v i y * D.potential y) ≤
      weightedIntegral D.mass g' + c'/(Fintype.card V:ℝ) * (∑ y, D.potential y) := by
  have h₀ := (integrable_finsetSum (s:=univ) fun i _ =>
    (Marked.out_integrable D hn (v i)).const_mul (S.w i)).const_mul (18:ℝ)
  have h₁ := D.integrable_sumCells hn g' hg.zero
  have h₂ := (integrable_finsetSum (s:=univ) (fun y _ =>
    D.integrable_outsideIndicator hn y)).const_mul (c'/Fintype.card V)
  have hb := integral_mono h₀ (h₁.add h₂) (fun r => S.out_level D hg hr hc r)
  simp only [Pi.add_apply] at hb
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    D.integral_sumCells hn g' hg.zero,
    integral_finsetSum _ (fun y _ => D.integrable_outsideIndicator hn y),
    integral_finsetSum _ (fun i _ => (Marked.out_integrable D hn (v i)).const_mul (S.w i))] at hb
  simp only [integral_const_mul,Marked.out_integral D hn] at hb
  exact hb

def defect (D D' : Depth V) (u : J → ℝ) (H : ℝ) : ℝ :=
  ∑ i, S.w i * ∑ y, S.p i y * max (|D.value (S.x i) y + D'.value (S.x i) y - u i| - H) 0

lemma local_bound (D D' : Depth V) (h : S.Control d M) (a : S.Cover F g g' τ c c')
    (ht : 0 < τ) (hl : 0 < lam) (hl' : lam ≤ 1/2) (u : J → ℝ) (H : ℝ) (hH : 0 ≤ H) :
    weightedIntegral D.mass
      (fun C => F C - g C - (18*fee (Fintype.card V) d M τ lam) * pairCell univ C) ≤
      weightedIntegral D'.mass (fun C => g' C + 36*lam * S.square C) +
        c/(Fintype.card V:ℝ) * (∑ y, D.potential y) +
        c'/(Fintype.card V:ℝ) * (∑ y, D'.potential y) +
        36*lam*H + 18*S.defect D D' u H := by
  obtain ⟨R,h0,hb,hc,hc'⟩ := a.parts D D'
  obtain ⟨v,hv,hvp,hr⟩ := S.disintegrate h0 hb
  have hi := S.integrated_split D h a ht hl hv hvp hr hc
  have ho := S.out_int D' h.size a.new hr hc'
  have hs := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (Marked.active_bound D D' h.size (S.p i) (S.pos i) (S.unit i) (S.x i) (S.off i)
      (v i) (hv i) (hvp i) (u i) H τ lam hH hl.le hl') (S.nn i)
  simp only [mul_add,sum_add_distrib,mul_left_comm (S.w _) (2*lam),← mul_sum,← sum_mul,
    S.total,one_mul] at hs
  have he := pair_integral_edgeCell D' h.size S.w S.p S.x S.off
  have hw : ∀ (w f : Finset V → ℝ) (k : ℝ),
      weightedIntegral w (fun C => k*f C) = k * weightedIntegral w f := by
    intro w f k
    simp only [weightedIntegral,mul_sum,mul_left_comm _ k]
  have hlhs : weightedIntegral D.mass
      (fun C => F C - g C - (18*fee (Fintype.card V) d M τ lam) * pairCell univ C) =
      weightedIntegral D.mass F - weightedIntegral D.mass g -
        (18*fee (Fintype.card V) d M τ lam) * weightedIntegral D.mass (pairCell univ) := by
    rw [← hw]
    simp only [weightedIntegral,mul_sub,sum_sub_distrib]
  have hrhs : weightedIntegral D'.mass (fun C => g' C + 36*lam * S.square C) =
      weightedIntegral D'.mass g' + 36*lam * weightedIntegral D'.mass S.square := by
    rw [← hw]
    simp only [weightedIntegral,mul_add,sum_add_distrib]
  rw [hlhs,hrhs]
  rw [he] at hs
  unfold defect weightedIntegral square at *
  linarith

end ShellLaw
end
end Erdos1087

end

-- Adapted from Erdos1087/GlobalComparison.lean
section

/-
Adapted in part from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/GlobalOverlap.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: integrate the marked estimate with two different complement costs.
-/

open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
namespace ShellLaw
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (S : ShellLaw V J)
open NumberField OAI.WeakPinned.Global
variable {K : Type*} [Field K] [NumberField K]

def Radial (Z₁ Z₂ : V → K) (t : J → K) : Prop :=
  ∀ i y, S.p i y ≠ 0 → (Z₁ (S.x i)-Z₁ y)*(Z₂ (S.x i)-Z₂ y) = t i

variable (Z₁ Z₂ : V → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
variable {t : J → K} {F G : Finset V → ℝ} {a b lam : ℝ}

def Inequality (F G : Finset V → ℝ) (a b lam : ℝ) : Prop :=
  ∀ (D D' : Depth V) (u : J → ℝ) (H : ℝ), 0 ≤ H →
    weightedIntegral D.mass F ≤ weightedIntegral D'.mass G +
      a * (∑ y, D.potential y) + b * (∑ y, D'.potential y) +
      36*lam*H + 18*S.defect D D' u H

include h₁ h₂

lemma real_bound (hn : 2 ≤ Fintype.card V) (v : InfinitePlace K)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) (H : ℝ) (hH : 0 ≤ H) :
    (∑ C, (∫ ω, (arch Z₁ v ω).mass C ∂Grid.fullLaw)*F C) ≤
      (∑ C, (∫ ω, (arch Z₂ v ω).mass C ∂Grid.fullLaw)*G C) +
      a * (∑ y, ∫ ω, (arch Z₁ v ω).potential y ∂Grid.fullLaw) +
      b * (∑ y, ∫ ω, (arch Z₂ v ω).potential y ∂Grid.fullLaw) +
      36*lam*H + 288*Real.exp (-H/2) := by
  have hiM₁ (C : Finset V) := Depth.integrable_mass_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn C
  have hiM₂ (C : Finset V) := Depth.integrable_mass_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn C
  have hiS₁ (y : V) := Depth.integrable_potential_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn y
  have hiS₂ (y : V) := Depth.integrable_potential_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn y
  have hiE (i : J) (y : V) : Integrable (fun ω => max (|(arch Z₁ v ω).value (S.x i) y+
      (arch Z₂ v ω).value (S.x i) y+Real.log (v (t i))|-H) 0) Grid.fullLaw := by
    have hd := ((arch_integrable Z₁ h₁ v (S.x i) y).add (arch_integrable Z₂ h₂ v (S.x i) y)).add
      (integrable_const (Real.log (v (t i))))
    exact (hd.abs.sub (integrable_const H)).sup (integrable_zero _ _ _)
  have hA := integrable_finsetSum (s:=univ) (fun C _ => (hiM₂ C).mul_const (G C))
  have hS := (integrable_finsetSum (s:=univ) (fun y _ => hiS₁ y)).const_mul a
  have hT := (integrable_finsetSum (s:=univ) (fun y _ => hiS₂ y)).const_mul b
  have hE := (integrable_finsetSum (s:=univ) (fun i _ =>
    (integrable_finsetSum (s:=univ) (fun y _ => (hiE i y).const_mul (S.p i y))).const_mul
      (S.w i))).const_mul (18:ℝ)
  have hb := integral_mono (integrable_finsetSum (s:=univ) (fun C _ => (hiM₁ C).mul_const (F C)))
    ((((hA.add hS).add hT).add (integrable_const (36*lam*H))).add hE)
    (fun ω => by
      simpa only [Pi.add_apply,defect,weightedIntegral,sub_neg_eq_add] using
        h (arch Z₁ v ω) (arch Z₂ v ω) (fun i => -Real.log (v (t i))) H hH)
  have hI₁ := integral_add (((hA.add hS).add hT).add (integrable_const (36*lam*H))) hE
  have hI₂ := integral_add ((hA.add hS).add hT) (integrable_const (36*lam*H))
  have hI₃ := integral_add (hA.add hS) hT
  have hI₄ := integral_add hA hS
  simp only [Pi.add_apply] at hb hI₁ hI₂ hI₃ hI₄
  rw [hI₁,hI₂,hI₃,hI₄] at hb
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul] at hb
  rw [integral_finsetSum _ (fun C _ => (hiM₁ C).mul_const (F C)),
    integral_finsetSum _ (fun C _ => (hiM₂ C).mul_const (G C)),
    integral_finsetSum _ (fun y _ => hiS₁ y),integral_finsetSum _ (fun y _ => hiS₂ y)] at hb
  simp only [integral_mul_const] at hb
  have he := arch_weighted_defect Z₁ Z₂ h₁ h₂ v S.w S.p S.x t S.nn S.total S.pos
    S.unit S.off ht H hH
  linarith

lemma finite_bound (v : FinitePlace K)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) :
    (∑ C, (finite Z₁ h₁ v).mass C*F C) ≤
      (∑ C, (finite Z₂ h₂ v).mass C*G C) +
      a * (∑ y, (finite Z₁ h₁ v).potential y) +
      b * (∑ y, (finite Z₂ h₂ v).potential y) + 0 + 0 := by
  have hb := h (finite Z₁ h₁ v) (finite Z₂ h₂ v) (fun i => -Real.log (v (t i))) 0 le_rfl
  have he (i : J) (y : V) : S.p i y * max (|(finite Z₁ h₁ v).value (S.x i) y+
      (finite Z₂ h₂ v).value (S.x i) y- -Real.log (v (t i))|-0) 0=0 := by
    by_cases hy : S.p i y=0
    · simp [hy]
    · have hxy : S.x i ≠ y := by intro he; rw [← he,S.off i] at hy; exact hy rfl
      have hh := Arithmetic.raw_fiber_identity v.val (Z₁ (S.x i)-Z₁ y) (Z₂ (S.x i)-Z₂ y)
        (sub_ne_zero.mpr (h₁.ne hxy)) (sub_ne_zero.mpr (h₂.ne hxy))
      change -Real.log (v (Z₁ (S.x i)-Z₁ y)) + -Real.log (v (Z₂ (S.x i)-Z₂ y)) =
        -Real.log (v ((Z₁ (S.x i)-Z₁ y)*(Z₂ (S.x i)-Z₂ y))) at hh
      rw [ht i y hy] at hh
      simp only [finite,hxy,reduceIte,hh,sub_self,abs_zero,max_self,mul_zero]
  simpa only [defect,weightedIntegral,he,sum_const_zero,mul_zero,add_zero] using hb

lemma single_bound (hn : 2 ≤ Fintype.card V)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) (H : ℝ) (hH : 0 ≤ H) :
    weightedIntegral (cellMass Z₁ h₁) F ≤ weightedIntegral (cellMass Z₂ h₂) G +
      a * (∑ y, Global.S Z₁ h₁ y) + b * (∑ y, Global.S Z₂ h₂ y) +
      36*lam*H + 288*Real.exp (-H/2) := by
  classical
  let W := badPlaces Z₁ h₁ ∪ badPlaces Z₂ h₂
  have hW₁ : badPlaces Z₁ h₁ ⊆ W := subset_union_left
  have hW₂ : badPlaces Z₂ h₂ ⊆ W := subset_union_right
  have hb := placeAverage_mono W
    (fun v => S.real_bound Z₁ Z₂ h₁ h₂ hn v ht h H hH)
    (fun v _ => S.finite_bound Z₁ Z₂ h₁ h₂ v ht h)
  simp only [placeAverage_add,placeAverage_mul,placeAverage_arch_const] at hb
  rw [← cellIntegral_placeAverage h₁ hn W hW₁,← cellIntegral_placeAverage h₂ hn W hW₂,
    ← potentialIntegral_placeAverage h₁ hn W hW₁,
    ← potentialIntegral_placeAverage h₂ hn W hW₂] at hb
  exact hb

lemma global_bound (hn : 2 ≤ Fintype.card V)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) (H : ℝ) (hH : 0 ≤ H) :
    weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) F ≤
      weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) G +
      (a+b) * (∑ y, totalPotential Z₁ Z₂ h₁ h₂ y) +
      72*lam*H + 576*Real.exp (-H/2) := by
  have hA := S.single_bound Z₁ Z₂ h₁ h₂ hn ht h H hH
  have ht' : S.Radial Z₂ Z₁ t := by intro i y hy; rw [mul_comm]; exact ht i y hy
  have hB := S.single_bound Z₂ Z₁ h₂ h₁ hn ht' h H hH
  simp only [weightedIntegral,totalMass,totalPotential,add_mul,sum_add_distrib] at hA hB ⊢
  linear_combination hA+hB

end ShellLaw
def cellCost (n : ℕ) (d M τ lam H : ℝ) :=
  18 * ShellLaw.fee n d M τ lam + 36*lam*M + 72*lam*H + 576*Real.exp (-H/2)

namespace Model
variable {δ b : ℝ} (m : Model δ b) {J : Type*} [Fintype J] {S : ShellLaw m.Q J}
variable {d M τ lam H c c' : ℝ} {F g g' : Finset m.Q → ℝ}

lemma scale_one : 1 ≤ m.scale := by
  unfold scale
  linarith [m.w_nonneg,m.mean_nonneg]

lemma release (S : ShellLaw m.Q J) {t : J → m.K}
    (hr : S.Radial m.Z₁ m.Z₂ t) (h : S.Control d M)
    (a : S.Cover F g g' τ c c') (ht : 0 < τ) (hl : 0 < lam) (hl' : lam ≤ 1/2)
    (hH : 0 ≤ H) (hc : 0 ≤ c+c') :
    m.avg F ≤ m.avg g + m.avg g' + (c+c') + cellCost (Fintype.card m.Q) d M τ lam H := by
  let n := Fintype.card m.Q
  let k := ShellLaw.fee n d M τ lam
  let _ := m.field
  have hh : S.Inequality (fun C => F C - g C - 18*k*pairCell univ C)
      (fun C => g' C + 36*lam*S.square C) (c/(n:ℝ)) (c'/(n:ℝ)) lam :=
    fun D D' u r hr => S.local_bound D D' h a ht hl hl' u r hr
  have hb := S.global_bound m.Z₁ m.Z₂ m.inj₁ m.inj₂ h.size hr hh H hH
  have hs : (c/(n:ℝ) + c'/(n:ℝ)) * (∑ y, m.potential y) = (c+c')*m.meanPotential := by
    simp only [meanPotential,prob,mem_univ,ite_true,card_univ,← mul_sum,n]
    ring
  change weightedIntegral m.weight _ ≤ weightedIntegral m.weight _ +
    (c/(n:ℝ) + c'/(n:ℝ)) * (∑ y, m.potential y) + _ + _ at hb
  rw [hs,add_assoc _ (72*lam*H)] at hb
  have hdiv := div_le_div_of_nonneg_right hb m.scale_pos.le
  rw [add_div,add_div] at hdiv
  change m.avg (fun C => F C - g C - 18*k*pairCell univ C) ≤
    m.avg (fun C => g' C + 36*lam*S.square C) + _ + _ at hdiv
  rw [m.avg_sub,m.avg_sub,m.avg_mul,m.avg_add,m.avg_mul] at hdiv
  have hi : m.avg S.square ≤ M :=
    m.avg_joint S.joint M h.bound S.diag S.joint_total h.marg
  have h1 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 36*lam)
  have hk : 0 ≤ k := ShellLaw.fee_nn h.bound ht hl _ _
  have h2 := mul_le_mul_of_nonneg_left m.avg_pair (by positivity : 0 ≤ 18*k)
  have h3 : (c+c')*m.meanPotential / m.scale ≤ c+c' :=
    (div_le_iff₀ m.scale_pos).mpr (mul_le_mul_of_nonneg_left m.mean_le_scale hc)
  have h4 : (72*lam*H + 576*Real.exp (-H/2))/m.scale ≤ 72*lam*H + 576*Real.exp (-H/2) :=
    div_le_self (by positivity) m.scale_one
  unfold cellCost
  unfold k n at h2 hdiv
  linarith

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/Light.lean
section

/-! The small-mass part of the giant-complement case, for arbitrary marked
product laws. A source-dependent level is allowed. The only domination used
is on the target marginal of the mixture. -/
open Finset
open OAI.WeakPinned.Hierarchy
namespace Erdos1087.AxisComparison
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V]

def light (d : Depth V) (α : V → ℝ) (y : V) (T ε : ℝ) : Finset (Finset V) :=
  (d.smallCells y T).filter fun C => (∑ x ∈ C, α x) ≤ ε

def neighborhood (d : Depth V) (α : V → ℝ) (y : V) (T ε : ℝ) : Finset V :=
  (light d α y T ε).biUnion id

lemma light_mass (d : Depth V) (α : V → ℝ) (y : V) (T ε : ℝ) (hε : 0 ≤ ε) :
    ∑ x ∈ neighborhood d α y T ε, α x ≤ ε := by
  classical
  by_cases h : (light d α y T ε).Nonempty
  · obtain ⟨C,hc,hm⟩ := exists_max_image _ card h
    have he : neighborhood d α y T ε = C := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨E,he,hx⟩ := mem_biUnion.mp hx
        change x ∈ E at hx
        rcases d.smallCells_chain y T (mem_filter.mp he).1 (mem_filter.mp hc).1 with hle | hle
        · exact hle hx
        rw [eq_of_subset_of_card_le hle (hm E he)]
        exact hx
      · exact fun x hx => mem_biUnion.mpr ⟨C,hc,hx⟩
    rw [he]
    exact (mem_filter.mp hc).2
  · rw [neighborhood,not_nonempty_iff_eq_empty.mp h]
    simpa using hε

/-- The radius in this witness can be chosen separately for every x. -/
lemma cover_light {d : Depth V} {α : V → ℝ} {x y : V} {T ε : ℝ}
    (h : ∃ r : ℝ, x ∈ d.cell r y ∧ (#(d.cell r y):ℝ) < T ∧
      ∑ z ∈ d.cell r y, α z ≤ ε) :
    x ∈ neighborhood d α y T ε := by
  classical
  obtain ⟨r,hx,ht,he⟩ := h
  exact mem_biUnion.mpr ⟨d.cell r y,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,r,rfl,ht⟩,he⟩,hx⟩

theorem tilted_neighbor_bound (d : Depth V) (A : Finset I)
    (w : I → ℝ) (α β : I → V → ℝ) (S : V → ℝ)
    (F : I → V → Finset V) (T ε B : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i ∈ A, 0 ≤ w i)
    (ha : ∀ i ∈ A, ∀ x, 0 ≤ α i x) (hb : ∀ i ∈ A, ∀ y, 0 ≤ β i y)
    (hs : ∀ y, 0 ≤ S y)
    (hdom : ∀ y, ∑ i ∈ A, w i * β i y ≤ B)
    (hmark : ∀ i ∈ A, ∀ y, ∀ x ∈ F i y, ∃ r : ℝ,
      x ∈ d.cell r y ∧ (#(d.cell r y):ℝ) < T ∧ ∑ z ∈ d.cell r y, α i z ≤ ε) :
    (∑ i ∈ A, ∑ y, (w i * β i y) * (∑ x ∈ F i y, α i x) * S y) ≤
      ε * B * ∑ y, S y := by
  have hlocal (i : I) (hi : i ∈ A) (y : V) : ∑ x ∈ F i y, α i x ≤ ε := by
    have hsub : F i y ⊆ neighborhood d (α i) y T ε :=
      fun x hx => cover_light (hmark i hi y x hx)
    exact (sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => ha i hi x)).trans (light_mass d (α i) y T ε hε)
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hs y)
  refine le_trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hlocal i hi y) (mul_nonneg (hw i hi) (hb i hi y))) ?_
  rw [← sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hdom y) hε

end
end Erdos1087.AxisComparison

end

-- Adapted from Erdos1087/Restriction.lean
section

open OAI.WeakPinned.Hierarchy
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)

lemma tiny_product (i : I) (C : Finset V) (hc : #C ≤ 1) : T.u i C * T.v i C = 0 := by
  by_cases h : C.Nonempty
  · obtain ⟨x,hx⟩ := h
    have he : C = {x} := eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy => card_le_one.mp hc y hy x hx⟩
    simp [u,v,Law.full_mass,he,T.sep]
  · simp [u,v,Law.full_mass,not_nonempty_iff_eq_empty.mp h]

lemma tiny_distinct {s : ℝ} (p : Law (univ : Finset V) s) (C : Finset V) (hc : #C ≤ 1) :
    p.distinctMass C = 0 := by
  rw [Law.distinctMass,univ_inter,pairsWeight_eq]
  by_cases h : C.Nonempty
  · obtain ⟨x,hx⟩ := h
    have he : C = {x} := eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy => card_le_one.mp hc y hy x hx⟩
    simp [he]
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma same_test (hs : cap (Fintype.card V) d ≤ 1/2) : ShellLaw.Test T.same := by
  refine ⟨T.same_nn hs,fun C hc => ?_⟩
  simp only [same,D,E,tiny_distinct _ C hc,add_zero,mul_zero,sum_const_zero]

lemma abs_test : ShellLaw.Test T.absR := by
  refine ⟨T.abs_nn,fun C hc => ?_⟩
  refine sum_eq_zero fun i _ => ?_
  change A.w i * |T.D i C + T.E i C - 2*T.u i C*T.v i C| = _
  rw [mul_assoc,T.tiny_product i C hc,D,E,tiny_distinct _ C hc,tiny_distinct _ C hc]
  simp

/-- A restriction of each product measure, before taking its mixture. -/
def restrict (W : I → V → Finset V) (x y : V) : ℝ :=
  ∑ i, A.w i * (if x ∈ W i y then (T.p i).w x * (T.q i).w y else 0)

lemma restrict_nn (W : I → V → Finset V) (x y : V) : 0 ≤ T.restrict W x y := by
  refine sum_nonneg fun i _ => mul_nonneg (A.nn i) ?_
  split
  · exact mul_nonneg (T.p0 i x) (T.q0 i y)
  · exact le_rfl

lemma restrict_le (W : I → V → Finset V) (x y : V) : T.restrict W x y ≤ T.joint x y := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nn i)
  split
  · exact le_rfl
  · exact mul_nonneg (T.p0 i x) (T.q0 i y)

lemma restrict_formula (W : I → V → Finset V) (X Y : Finset V) :
    box (T.restrict W) X Y =
      ∑ i, A.w i * ∑ y ∈ Y, (T.q i).w y * ∑ x ∈ X ∩ W i y, (T.p i).w x := by
  rw [box,sum_comm]
  have he (y : V) : (∑ x ∈ X, T.restrict W x y) =
      ∑ i, A.w i * ((T.q i).w y * ∑ x ∈ X ∩ W i y, (T.p i).w x) := by
    unfold restrict
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,sum_ite_mem,← sum_mul,mul_comm _ ((T.q i).w y)]
  simp_rw [he]
  rw [sum_comm]
  simp only [← mul_sum]

lemma restrict_target (W : I → V → Finset V) (Y : Finset V) :
    (∑ y ∈ Y, ∑ x, T.restrict W x y) =
      ∑ i, A.w i * ∑ y ∈ Y, (T.q i).w y * ∑ x ∈ W i y, (T.p i).w x := by
  rw [sum_comm]
  simpa only [univ_inter,box] using T.restrict_formula W univ Y

lemma target_cell (h : A.Regular d M) (Y : Finset V) :
    (∑ i, A.w i * T.v i Y) ≤ 3*M*dens Y := by
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (T.u0 i Y)) (A.nn i)) (T.cell_marginal h Y)

def low (D : Depth V) (τ ε : ℝ) (i : I) (y : V) :=
  AxisComparison.neighborhood D (T.p i).w y (2*τ*Fintype.card V) ε

lemma low_mass (D : Depth V) (τ : ℝ) {ε : ℝ} (he : 0 ≤ ε) (i : I) (y : V) :
    ∑ x ∈ T.low D τ ε i y, (T.p i).w x ≤ ε :=
  AxisComparison.light_mass _ _ _ _ _ he

lemma low_target (h : A.Regular d M) (D : Depth V) (τ : ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (Y : Finset V) :
    (∑ y ∈ Y, ∑ x, T.restrict (T.low D τ ε) x y) ≤ 3*M*ε * dens Y := by
  rw [T.restrict_target]
  have heq : 3*M*ε * dens Y = ε * (3*M*dens Y) := by ring
  rw [heq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.target_cell h Y) he)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm ε,v,Law.full_mass]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (T.low_mass D τ he i y) (T.q0 i y)

lemma box_le (h : A.Regular d M) {τ : ℝ} {C : Finset V} (hc : dens C ≤ τ) :
    box T.joint C C ≤ (9*M*τ^d) * dens C := by
  have hm : 0 ≤ M := by linarith [h.bound]
  refine (T.square_bound h C).trans ?_
  rw [add_comm 1, Real.rpow_add_of_nonneg (dens_nonneg _) h.pos.le zero_le_one,Real.rpow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (dens_nonneg C) hc h.pos.le) (by positivity)) (dens_nonneg C)

lemma cell_lt (h : A.Regular d M) {τ : ℝ} (ht : 0 < τ) {C : Finset V} (hc : dens C ≤ τ) :
    (#C : ℝ) < 2*τ*Fintype.card V := by
  have hn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (by have := h.size; omega : 0 < Fintype.card V)
  rw [← div_lt_iff₀ hn]
  exact hc.trans_lt (by linarith)

lemma low_subset (h : A.Regular d M) (D : Depth V) {τ ε : ℝ} (ht : 0 < τ)
    {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ)
    (i : I) (he : T.u i C ≤ ε) (y : V) (hy : y ∈ C) :
    C ⊆ T.low D τ ε i y := by
  intro x hx
  apply AxisComparison.cover_light
  refine ⟨r,?_⟩
  rw [← D.cell_of_mem hC hy]
  rw [u,Law.full_mass] at he
  exact ⟨hx,cell_lt h ht hc,he⟩

lemma sum_contribution (W : I → V → Finset V) (i : I) (C : Finset V) :
    0 ≤ ∑ y ∈ C, (T.q i).w y * ∑ x ∈ C ∩ W i y, (T.p i).w x :=
  sum_nonneg fun y _ => mul_nonneg (T.q0 i y) (sum_nonneg fun x _ => T.p0 i x)

lemma sum_full (W : I → V → Finset V) (i : I) (C : Finset V)
    (hW : ∀ y ∈ C, C ⊆ W i y) :
    (∑ y ∈ C, (T.q i).w y * ∑ x ∈ C ∩ W i y, (T.p i).w x) = T.u i C * T.v i C := by
  rw [u,v,Law.full_mass,Law.full_mass,mul_comm, sum_mul]
  exact sum_congr rfl fun y hy => by rw [inter_eq_left.mpr (hW y hy)]

lemma low_old (h : A.Regular d M) (D : Depth V) {τ ε : ℝ} (ht : 0 < τ)
    {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ) :
    (∑ i, A.w i * (if T.u i C ≤ ε then T.u i C * T.v i C else 0)) ≤
      box (T.restrict (T.low D τ ε)) C C := by
  rw [T.restrict_formula]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nn i)
  split
  · rename_i hu
    exact (T.sum_full _ i C (T.low_subset h D ht hC hc i hu)).symm.le
  · exact T.sum_contribution _ _ _

lemma dominated_full {J : Type*} [Fintype J] (S : ShellLaw V J)
    (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y) (W : I → V → Finset V) (x y : V) :
    T.restrict W x y ≤ 18*S.joint x y :=
  (T.restrict_le W x y).trans ((T.dominated x y).trans (by linarith [ha x y]))

end
end Erdos1087.AxisFamily.Tilt

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
variable {I : Type*} [Fintype I] {A : AxisFamily m.Q I} {d M : ℝ} (T : A.Tilt d)
variable {J : Type*} [Fintype J] (S : ShellLaw m.Q J) {τ ε ρ η lam H : ℝ}

lemma light_cover (h : A.Regular d M) (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 ≤ ε) :
    S.Cover (m.lightPart T τ ε) (fun _ => 0) (fun _ => 0) τ (9*M*τ^d) (3*M*ε) := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hz : ShellLaw.Test (fun _ : Finset m.Q => (0:ℝ)) := ⟨fun _ => le_rfl,fun _ _ => rfl⟩
  refine ⟨⟨m.light_nn T τ ε,?_⟩,hz,hz,?_,?_⟩
  · intro C hc
    simp only [lightPart,T.tiny_product _ C hc,ite_self,mul_zero,sum_const_zero]
  · intro C
    rw [lightPart]
    split
    · rename_i hc
      refine le_trans ?_ (T.box_le h hc)
      rw [T.box_eq]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nn i)
      split
      · exact le_rfl
      · exact mul_nonneg (T.u0 i C) (T.v0 i C)
    · exact mul_nonneg (by positivity) (dens_nonneg _)
  · intro D D'
    refine ⟨T.restrict (T.low D τ ε),T.restrict_nn _,T.dominated_full S ha _,?_,?_⟩
    · intro r C hC
      rw [zero_add,lightPart]
      split
      · rename_i hc
        exact T.low_old h D ht hC hc
      · exact le_rfl
    · intro r G _
      rw [zero_add]
      exact T.low_target h D τ he Gᶜ

lemma avg_empty : m.avg (fun _ => 0) = 0 := by simp [avg,weightedIntegral]

theorem light_estimate {t : J → m.K}
    (h : A.Regular d M) (hr : S.Radial m.Z₁ m.Z₂ t) (hs : S.Control d M)
    (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 ≤ ε) (hl : 0 < lam) (hl' : lam ≤ 1/2) (hH : 0 ≤ H) :
    m.avg (m.lightPart T τ ε) ≤ 9*M*τ^d + 3*M*ε +
      cellCost (Fintype.card m.Q) d M τ lam H := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hb := m.release S hr hs (m.light_cover T S h ha ht he) ht hl hl' hH (by positivity)
  simpa only [m.avg_empty,zero_add] using hb

end
end Erdos1087.Model

end

-- Adapted from Erdos1087/Neighborhood.lean
section

open Finset OAI.WeakPinned.Hierarchy OAI.WeakPinned.Variance
namespace Erdos1087.AxisComparison
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Depth V)

lemma db_subset {x y : V} {z : ℝ} (hx : x ∈ D.smallNeighbors y z) :
    D.smallNeighbors x z ⊆ D.smallNeighbors y z := by
  classical
  obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
  change x ∈ C at hx
  obtain ⟨r,rfl,hr⟩ := (mem_filter.mp hC).2
  have he := D.cell_eq_of_share ((D.mem_cell r y x).mp hx)
  intro a ha
  obtain ⟨E,hE,ha⟩ := mem_biUnion.mp ha
  change a ∈ E at ha
  obtain ⟨t,rfl,ht⟩ := (mem_filter.mp hE).2
  rcases le_total r t with h | h
  · refine mem_biUnion.mpr ⟨D.cell r y,hC,?_⟩
    rw [he]
    exact D.cell_mono h x ha
  · have hh := D.cell_eq_of_share (D.share_mono h ((D.mem_cell r y x).mp hx))
    exact mem_biUnion.mpr ⟨D.cell t x,mem_filter.mpr ⟨mem_univ _,t,hh.symm,ht⟩,ha⟩

lemma db_eq {x y : V} {z : ℝ} (hx : x ∈ D.smallNeighbors y z) :
    D.smallNeighbors x z = D.smallNeighbors y z := by
  classical
  refine Subset.antisymm (db_subset D hx) (db_subset D ?_)
  obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
  obtain ⟨r,rfl,hr⟩ := (mem_filter.mp hC).2
  exact D.source_mem_smallNeighbors x y r z hx hr

lemma db_fiber {C : Finset V} (hC : C.Nonempty) (z : ℝ)
    (h : (univ.filter fun y => D.smallNeighbors y z = C).Nonempty) :
    (univ.filter fun y => D.smallNeighbors y z = C) = C := by
  obtain ⟨y,hy⟩ := h
  have he := (mem_filter.mp hy).2
  ext x
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro hx
    rw [← hx]
    exact D.smallNeighbors_self x z (hx.symm ▸ hC)
  · intro hx
    rw [← he] at hx
    exact (db_eq D hx).trans he

lemma dens_sum (f : V → Finset V) (hn : 0 < Fintype.card V) :
    ∑ C, dens (univ.filter fun y => f y = C) = 1 := by
  have hh := sum_fiberwise univ f (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at hh
  rw [show (∑ C, dens (univ.filter fun y => f y = C)) =
      (∑ C, (#(univ.filter fun y => f y = C):ℝ)) / Fintype.card V by rw [sum_div]; rfl]
  rw [hh,div_self (by exact_mod_cast hn.ne')]

lemma sparse (p : V → V → ℝ)
    (hn : 0 < Fintype.card V) {B τ : ℝ} (hb : 0 ≤ B) (ht : 0 < τ)
    (hs : ∀ C : Finset V, dens C ≤ 2*τ → box p C C ≤ B*dens C) :
    ∑ y, ∑ x ∈ D.smallNeighbors y (2*τ*Fintype.card V), p x y ≤ B := by
  let z := 2*τ*Fintype.card V
  let N := fun y => D.smallNeighbors y z
  let Y (C : Finset V) := univ.filter fun y => N y = C
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have hh : ∑ C, dens (Y C) = 1 := dens_sum N hn
  rw [← sum_fiberwise univ N]
  refine le_trans (b := ∑ C, B*dens (Y C)) ?_ (by rw [← mul_sum,hh,mul_one])
  refine sum_le_sum fun C _ => ?_
  change ∑ y ∈ Y C, ∑ x ∈ N y, p x y ≤ _
  have he : ∀ y ∈ Y C, N y = C := fun _ hy => (mem_filter.mp hy).2
  rw [sum_congr rfl (g := fun y => ∑ x ∈ C, p x y) (fun y hy => by rw [he y hy])]
  by_cases hy : (Y C).Nonempty
  · by_cases hc : C.Nonempty
    · obtain ⟨y,hY⟩ := hy
      have hz : dens C ≤ 2*τ := by
        rw [← he y hY,dens,div_le_iff₀ hn']
        exact (D.smallNeighbors_card y z (by unfold z; positivity)).le
      rw [show Y C = C from db_fiber D hc z ⟨y,hY⟩,sum_comm]
      exact hs C hz
    · rw [not_nonempty_iff_eq_empty.mp hc]
      simp only [sum_empty,sum_const_zero]
      exact mul_nonneg hb (dens_nonneg _)
  · rw [not_nonempty_iff_eq_empty.mp hy,sum_empty]
    exact mul_nonneg hb (dens_nonneg _)

lemma giant_mono {r t : ℝ} {G L : Finset V} (hr : G ∈ D.giants r)
    (ht : L ∈ D.giants t) (h : t ≤ r) : G ⊆ L := by
  intro x hx
  have hs : D.sourceGiant x r := (D.sourceGiant_mem_giant _ _).mpr
    ⟨⟨_,hr⟩,by rw [D.giant_eq hr]; exact hx⟩
  have hg := ((D.sourceGiant_mem_giant _ _).mp (D.sourceGiant_mono x h hs)).2
  rwa [D.giant_eq ht] at hg

def tails (q : V → ℝ) (ρ : ℝ) : Finset (Finset V) := by
  classical
  exact univ.filter fun C => ∃ r G, G ∈ D.giants r ∧ C = Gᶜ ∧ (∑ y ∈ C, q y) ≤ ρ

def early (q : V → ℝ) (ρ : ℝ) := (tails D q ρ).biUnion id

lemma early_cover (q : V → ℝ) {ρ r : ℝ} {G : Finset V} (hg : G ∈ D.giants r)
    (hv : (∑ y ∈ Gᶜ, q y) ≤ ρ) : Gᶜ ⊆ early D q ρ := by
  classical
  intro y hy
  exact mem_biUnion.mpr ⟨Gᶜ,mem_filter.mpr ⟨mem_univ _,r,G,hg,rfl,hv⟩,hy⟩

lemma early_bound (q : V → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ y ∈ early D q ρ, q y ≤ ρ := by
  classical
  by_cases h : (tails D q ρ).Nonempty
  · obtain ⟨C,hC,hm⟩ := exists_max_image _ card h
    obtain ⟨r,G,hG,hce,hv⟩ := (mem_filter.mp hC).2
    have he : early D q ρ = C := by
      apply Subset.antisymm
      · intro y hy
        obtain ⟨E,hE,hy⟩ := mem_biUnion.mp hy
        change y ∈ E at hy
        obtain ⟨t,L,hL,he,_⟩ := (mem_filter.mp hE).2
        rcases le_total t r with htr | hrt
        · rw [hce]
          rw [he] at hy
          exact compl_le_compl (giant_mono D hG hL htr) hy
        · have hsub : C ⊆ E := by
            rw [hce,he]
            exact compl_le_compl (giant_mono D hL hG hrt)
          rwa [eq_of_subset_of_card_le hsub (hm E hE)]
      · exact fun _ hy => mem_biUnion.mpr ⟨C,hC,hy⟩
    rw [he]
    exact hv
  · rw [early,not_nonempty_iff_eq_empty.mp h]
    simpa using hρ

end
end Erdos1087.AxisComparison

end

-- Adapted from Erdos1087/FullMarks.lean
section

open OAI.WeakPinned.Hierarchy
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)

open AxisComparison
variable {τ ε ρ η : ℝ}

def marks (D D' : Depth V) (τ ε ρ : ℝ) (i : I) (y : V) : Finset V :=
  T.low D τ ε i y ∪ if y ∈ early D' (T.q i).w ρ then ∅
    else D.smallNeighbors y (2*τ*Fintype.card V)

lemma marks_subset (D D' : Depth V) (τ ε ρ : ℝ) (i : I) (y : V) :
    T.marks D D' τ ε ρ i y ⊆ D.smallNeighbors y (2*τ*Fintype.card V) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨C,(mem_filter.mp hC).1,hx⟩
  · split at hx
    · exact (notMem_empty _ hx).elim
    · exact hx

lemma marks_late (h : A.Regular d M) (D D' : Depth V) (ε ρ : ℝ) (ht : 0 < τ)
    (i : I) {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ)
    (y : V) (hy : y ∈ C) (he : y ∉ early D' (T.q i).w ρ) :
    C ⊆ T.marks D D' τ ε ρ i y := by
  classical
  rw [marks,if_neg he]
  refine Subset.trans ?_ subset_union_right
  intro x hx
  have hh := cell_lt h ht hc
  rw [D.cell_of_mem hC hy] at hx hh
  exact mem_biUnion.mpr ⟨D.cell r y,mem_filter.mpr ⟨mem_univ _,r,rfl,hh⟩,hx⟩

lemma late_product (h : A.Regular d M) (D D' : Depth V) (ε : ℝ) (ht : 0 < τ)
    (hρ : 0 ≤ ρ) (i : I) {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ) :
    T.u i C * T.v i C ≤ ρ*T.u i C +
      ∑ y ∈ C, (T.q i).w y * ∑ x ∈ C ∩ T.marks D D' τ ε ρ i y, (T.p i).w x := by
  let E := early D' (T.q i).w ρ
  have hu := T.u0 i C
  have he : ∑ y ∈ C, (if y ∈ E then (T.q i).w y else 0) ≤ ρ := by
    rw [sum_ite_mem]
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun y _ _ => T.q0 i y)).trans (early_bound _ _ hρ)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right he hu) (le_refl _))
  rw [v,Law.full_mass,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  split
  · rw [mul_comm (T.u i C)]
    exact le_add_of_nonneg_right
      (mul_nonneg (T.q0 i y) (sum_nonneg fun x _ => T.p0 i x))
  · rename_i he'
    rw [zero_mul,zero_add,inter_eq_left.mpr (T.marks_late h D D' ε ρ ht i hC hc y hy he'),
      u,Law.full_mass,mul_comm]

lemma old_marks (h : A.Regular d M) (D D' : Depth V) (ht : 0 < τ)
    (hρ : 0 ≤ ρ) (he : 0 < ε) (hs : cap (Fintype.card V) d ≤ 1/2)
    (he' : 2 * cap (Fintype.card V) d ≤ ε)
    {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ) :
    box T.joint C C ≤ 2*ρ/ε*T.same C + box (T.restrict (T.marks D D' τ ε ρ)) C C := by
  rw [T.box_eq,T.restrict_formula,same,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (2*ρ/ε),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  have hp := (T.p i).distinct_bounds hs C
  have hq := (T.q i).distinct_bounds hs C
  by_cases hu : T.u i C ≤ ε
  · have hh (y : V) (hy : y ∈ C) : C ⊆ T.marks D D' τ ε ρ i y :=
      (T.low_subset h D ht hC hc i hu y hy).trans subset_union_left
    rw [T.sum_full _ _ _ hh]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (add_nonneg hp.1 hq.1))
  refine (T.late_product h D D' ε ht hρ i hC hc).trans (add_le_add ?_ le_rfl)
  have hu' := T.u0 i C
  have hs' : ε * T.u i C ≤ 2 * (T.D i C + T.E i C) := by
    have h1 : T.u i C^2 - cap (Fintype.card V) d * T.u i C ≤ T.D i C := hp.2.1
    have h2 : 0 ≤ T.E i C := hq.1
    linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hu) hu',
      mul_le_mul_of_nonneg_right he' hu']
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  linarith [mul_le_mul_of_nonneg_left hs' hρ]

lemma second_moment (h : A.Regular d M) (hs : cap (Fintype.card V) d ≤ 1/2)
    {C : Finset V} (hc : dens C ≤ η) :
    (∑ i, A.w i * (T.v i C)^2) ≤ T.absR C +
      (18*M*η^d + 3*M*cap (Fintype.card V) d) * dens C := by
  let s := cap (Fintype.card V) d
  have hs0 : 0 ≤ s := cap_nn _ _
  have hp : (∑ i, A.w i * (T.v i C)^2) ≤
      T.absR C + 2*box T.joint C C + s*∑ i, A.w i * T.v i C := by
    rw [absR,T.box_eq,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (2:ℝ),mul_left_comm s,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (A.nn i)
    have h1 : 0 ≤ T.D i C := ((T.p i).distinct_bounds hs C).1
    have h2 : (T.v i C)^2 - s*T.v i C ≤ T.E i C := ((T.q i).distinct_bounds hs C).2.1
    change _ ≤ |T.D i C + T.E i C - 2*T.u i C*T.v i C| + _ + _
    linarith [le_abs_self (T.D i C + T.E i C - 2*T.u i C*T.v i C)]
  refine hp.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (T.target_cell h C) hs0
  unfold s at h3 ⊢
  linarith [T.box_le h hc]

lemma small_marks (h : A.Regular d M) (D D' : Depth V) (τ : ℝ) (hρ : 0 < ρ)
    (he : 0 ≤ ε) (hs : cap (Fintype.card V) d ≤ 1/2)
    {r : ℝ} {G : Finset V} (hG : G ∈ D'.giants r) (hc : dens Gᶜ ≤ η) :
    (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤
      (1/ρ)*T.absR Gᶜ + (3*M*ε + (18*M*η^d + 3*M*cap (Fintype.card V) d)/ρ) * dens Gᶜ := by
  have hh : (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤
      (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.low D τ ε) x y) +
        (1/ρ) * (∑ i, A.w i * (T.v i Gᶜ)^2) := by
    rw [T.restrict_target,T.restrict_target,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (1/ρ),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (A.nn i)
    by_cases ht : T.v i Gᶜ ≤ ρ
    · rw [v,Law.full_mass] at ht
      refine le_add_of_le_of_nonneg (sum_le_sum fun y hy => ?_) (by positivity)
      rw [marks,if_pos (early_cover D' _ hG ht hy),union_empty]
    have hu : (∑ y ∈ Gᶜ, (T.q i).w y * ∑ x ∈ T.marks D D' τ ε ρ i y, (T.p i).w x) ≤
        T.v i Gᶜ := by
      rw [v,Law.full_mass]
      refine sum_le_sum fun y _ => mul_le_of_le_one_right (T.q0 i y) ?_
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => T.p0 i x)).trans
        (T.p i).total.le
    refine le_add_of_nonneg_of_le (sum_nonneg fun y _ => mul_nonneg (T.q0 i y)
      (sum_nonneg fun x _ => T.p0 i x)) (hu.trans ?_)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hρ,sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge ht) (T.v0 i _)
  refine hh.trans ((add_le_add (T.low_target h D τ he Gᶜ)
    (mul_le_mul_of_nonneg_left (T.second_moment h hs hc) (by positivity : 0 ≤ 1/ρ))).trans ?_)
  exact le_of_eq (by ring)

lemma all_marks (h : A.Regular d M) (D D' : Depth V) (ht : 0 < τ) (ε ρ : ℝ)
    (Y : Finset V) :
    (∑ y ∈ Y, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤ 9*M*(2*τ)^d := by
  let z := 2*τ*Fintype.card V
  have hm : 0 ≤ M := by linarith [h.bound]
  have hn : 0 < Fintype.card V := by have := h.size; omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun y _ _ => sum_nonneg fun x _ => T.restrict_nn _ x y)) ?_
  refine le_trans (sum_le_sum fun y _ => ?_)
    (sparse D T.joint hn (by positivity) ht (fun _ hc => T.box_le h hc))
  let N := D.smallNeighbors y z
  have htr : ∑ x, T.restrict (T.marks D D' τ ε ρ) x y =
      ∑ x ∈ N, T.restrict (T.marks D D' τ ε ρ) x y := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    refine sum_eq_zero fun i _ => ?_
    have hn' : x ∉ T.marks D D' τ ε ρ i y :=
      fun hh => hx (T.marks_subset D D' τ ε ρ i y hh)
    rw [if_neg hn',mul_zero]
  rw [htr]
  exact sum_le_sum fun x _ => T.restrict_le _ x y

def compCost (n : ℕ) (d M τ ε ρ η : ℝ) :=
  (3*M*ε + (18*M*η^d + 3*M*cap n d)/ρ) + 9*M*(2*τ)^d/η

lemma new_marks (h : A.Regular d M) (D D' : Depth V) (ht : 0 < τ) (hρ : 0 < ρ)
    (he : 0 ≤ ε) (hη : 0 < η) (hs : cap (Fintype.card V) d ≤ 1/2)
    {r : ℝ} {G : Finset V} (hG : G ∈ D'.giants r) :
    (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤
      (1/ρ)*T.absR Gᶜ + compCost (Fintype.card V) d M τ ε ρ η * dens Gᶜ := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hs0 := cap_nn (Fintype.card V) d
  have hd := dens_nonneg Gᶜ
  rw [compCost,add_mul,← add_assoc]
  rcases le_total (dens Gᶜ) η with hc|hc
  · exact le_add_of_le_of_nonneg (T.small_marks h D D' τ hρ he hs hG hc) (by positivity)
  · refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by positivity) (T.abs_nn _))
      (by positivity)) ((T.all_marks h D D' ht ε ρ Gᶜ).trans ?_)
    exact (div_mul_cancel₀ _ hη.ne').ge.trans (mul_le_mul_of_nonneg_left hc (by positivity))

end
end Erdos1087.AxisFamily.Tilt

open Finset OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def truncCell (τ : ℝ) (f : Finset V → ℝ) (C : Finset V) := if dens C ≤ τ then f C else 0
def squares (p : V → V → ℝ) (C : Finset V) := box p C C

omit [Fintype V] [DecidableEq V] in
lemma test_mul {f : Finset V → ℝ} (hf : ShellLaw.Test f) {a : ℝ} (ha : 0 ≤ a) :
    ShellLaw.Test (fun C => a * f C) :=
  ⟨fun C => mul_nonneg ha (hf.nn C),fun C hc => by rw [hf.zero C hc,mul_zero]⟩

omit [DecidableEq V] in
lemma test_trunc {f : Finset V → ℝ} (hf : ShellLaw.Test f) (τ : ℝ) :
    ShellLaw.Test (truncCell τ f) := by
  constructor
  · intro C
    rw [truncCell]
    split <;> first | exact hf.nn C | exact le_rfl
  · intro C hc
    simp [truncCell,hf.zero C hc]

omit [Fintype V] [DecidableEq V] in
lemma test_squares {p : V → V → ℝ} (hp : ∀ x y, 0 ≤ p x y) (hd : ∀ x, p x x = 0) :
    ShellLaw.Test (squares p) := by
  refine ⟨fun C => sum_nonneg fun x _ => sum_nonneg fun y _ => hp x y,?_⟩
  intro C hc
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  rw [card_le_one.mp hc y hy x hx,hd]

end
end Erdos1087

open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
variable {I : Type*} [Fintype I] {A : AxisFamily m.Q I} {d M : ℝ} (T : A.Tilt d)
variable {J : Type*} [Fintype J] (S : ShellLaw m.Q J) {τ ε ρ η lam H : ℝ}
open AxisFamily.Tilt

lemma full_cover (h : A.Regular d M) (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hs : cap (Fintype.card m.Q) d ≤ 1/2) (he' : 2*cap (Fintype.card m.Q) d ≤ ε) :
    S.Cover (truncCell τ (squares T.joint)) (fun C => 2*ρ/ε * T.same C)
      (fun C => 1/ρ*T.absR C) τ (9*M*τ^d) (compCost (Fintype.card m.Q) d M τ ε ρ η) := by
  have hm : 0 ≤ M := by linarith [h.bound]
  refine ⟨test_trunc (test_squares T.joint_nn T.diag) τ,
    test_mul (T.same_test hs) (by positivity),test_mul T.abs_test (by positivity),?_,?_⟩
  · intro C
    rw [truncCell]
    split
    · exact T.box_le h ‹dens C ≤ τ›
    · exact mul_nonneg (by positivity) (dens_nonneg C)
  · intro D D'
    refine ⟨T.restrict (T.marks D D' τ ε ρ),T.restrict_nn _,T.dominated_full S ha _,?_,?_⟩
    · intro r C hC
      rw [truncCell]
      split
      · exact T.old_marks h D D' ht hρ.le he hs he' hC ‹dens C ≤ τ›
      · rw [add_zero]
        exact mul_nonneg (by positivity) (T.same_nn hs C)
    · intro r G hG
      exact T.new_marks h D D' ht hρ he.le hη hs hG

theorem full_estimate {t : J → m.K}
    (h : A.Regular d M) (hr : S.Radial m.Z₁ m.Z₂ t) (hs : S.Control d M)
    (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hb : cap (Fintype.card m.Q) d ≤ 1/2) (he' : 2*cap (Fintype.card m.Q) d ≤ ε)
    (hl : 0 < lam) (hl' : lam ≤ 1/2) (hH : 0 ≤ H) :
    m.avg (truncCell τ (squares T.joint)) ≤ 2*ρ/ε * (12*M) + 1/ρ * m.avg T.absR +
      (9*M*τ^d + compCost (Fintype.card m.Q) d M τ ε ρ η) +
      cellCost (Fintype.card m.Q) d M τ lam H := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hs0 := cap_nn (Fintype.card m.Q) d
  have hh := m.release S hr hs (m.full_cover T S h ha ht he hρ hη hb he') ht hl hl' hH
    (by unfold compCost; positivity)
  rw [m.avg_mul,m.avg_mul] at hh
  exact hh.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (m.avg_same_le T h hb) (by positivity)) le_rfl) le_rfl) le_rfl)

end
end Erdos1087.Model

end

-- Adapted from Erdos1087/CellCost.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section

structure Model.Admissible {δ b : ℝ} (m : Model δ b) {I J : Type*} [Fintype I] [Fintype J]
    (A : AxisFamily m.Q I) (S : ShellLaw m.Q J) (d M : ℝ) : Prop where
  reg : A.Regular d M
  ctl : S.Control d M
  ha : ∀ x y, A.joint x y ≤ 2*S.joint x y
  radii : ∃ t : J → m.K, S.Radial m.Z₁ m.Z₂ t

lemma exp_charge {z : ℝ} (hz : 0 < z) : Real.exp (-(1/z)/2) ≤ 2*z := by
  rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (1/z/2)
  have he : (1/z/2)*(2*z) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hz.le]

lemma cost_bound {n : ℕ} {d M τ z : ℝ} (hM : 1 ≤ M) (hz : 0 < z)
    (hz1 : z ≤ 1) (hτ : τ ^ d ≤ z^4) (hs : decay n d ≤ z^4) :
    cellCost n d M τ (z^2) (1/z) ≤ 1400 * M * z := by
  have hm : 0 < M := by linarith
  have hk : ShellLaw.fee n d M τ (z^2) ≤ 2*M*z^2 := by
    rw [ShellLaw.fee,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hτ hs) hm.le]
  have he : z^2*(1/z) = z := by field_simp
  have h1 := mul_le_mul_of_nonneg_left (show z^2 ≤ z by nlinarith) hm.le
  have h2 := mul_le_mul_of_nonneg_right hM hz.le
  unfold cellCost
  rw [mul_assoc (72:ℝ),he]
  linarith [exp_charge hz]

def rate (d : ℝ) := d^2/16

lemma rate_pos {d : ℝ} (hd : 0 < d) : 0 < rate d := by unfold rate; positivity

lemma decay_mono {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    decay n b ≤ decay n a :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg hab)

lemma decay_one {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) : decay n d ≤ 1 := by
  simpa only [decay,neg_zero,Real.rpow_zero] using decay_mono hn hd

lemma decay_mul {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    decay n (a+b) = decay n a * decay n b := by
  unfold decay
  rw [neg_add,Real.rpow_add (by positivity)]

lemma decay_pow (n : ℕ) (a b : ℝ) : (decay n a)^b = decay n (a*b) := by
  unfold decay
  rw [← Real.rpow_mul (Nat.cast_nonneg _),neg_mul]

lemma decay_pow_nat (n : ℕ) (a : ℝ) (k : ℕ) : decay n a ^ k = decay n (a*k) := by
  rw [← Real.rpow_natCast,decay_pow]

lemma decay_lim {d : ℝ} (hd : 0 < d) : Tendsto (fun n => decay n d) atTop (𝓝 0) :=
  tendsto_power_decay hd

lemma cap_lim {d : ℝ} (hd : 0 < d) : Tendsto (fun n => cap n d) atTop (𝓝 0) := by
  simpa only [cap,mul_zero] using (decay_lim hd).const_mul 3

lemma tilt_scales {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let τ := decay n (d/4)
                      let z := decay n (rate d)
                      0 < τ ∧ τ ≤ z ∧ z ≤ 1/2 ∧ τ^d ≤ z^4 ∧ decay n d ≤ z^4 ∧
                        cap n d ≤ τ*z := by
  have he := (decay_lim (show 0 < d/4 by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))
  have hz := (decay_lim (rate_pos hd)).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [he,hz,eventually_gt_atTop 0] with n he' hz' hn
  have hle : rate d ≤ d/4 := by unfold rate; nlinarith
  refine ⟨decay_pos hn _,decay_mono hn hle,hz'.le,?_,?_,?_⟩
  · rw [decay_pow,decay_pow_nat]
    apply decay_mono hn
    unfold rate
    push_cast
    exact le_of_eq (by ring)
  · rw [decay_pow_nat]
    apply decay_mono hn
    push_cast
    linarith
  · rw [cap,← decay_mul hn]
    have hc := decay_mono hn (show d/4 + (d/4 + rate d) ≤ d by linarith)
    rw [decay_mul hn] at hc
    linarith [mul_le_mul_of_nonneg_right he'.le (decay_pos hn (d/4 + rate d)).le]

lemma abs_rate_math {τ z s M u r : ℝ} (hM : 1 ≤ M) (ht : 0 < τ) (htz : τ ≤ z)
    (hz : z ≤ 1/2) (hs : s ≤ τ*z) (hu : u ≤ 9*M*z^4 + 3*M*τ + 1400*M*z)
    (hr : r ≤ 12*M*s + 2*((4*s/τ)*(12*M)+2*u + s*(3*M)*(2/τ))) :
    r ≤ 6000 * M * z := by
  have hm : 0 < M := by linarith
  have hz0 := ht.trans_le htz
  have hs1 : s ≤ z := hs.trans (mul_le_of_le_one_left hz0.le (by linarith))
  have hs2 : s/τ ≤ z := (div_le_iff₀ ht).mpr (by rwa [mul_comm])
  have h1 : z^4 ≤ z := pow_le_of_le_one hz0.le (by linarith) (by decide)
  have h2 : s*(3*M)*(2/τ) = 6*M*(s/τ) := by ring
  rw [h2,mul_div_assoc] at hr
  linarith [mul_le_mul_of_nonneg_left hs1 hm.le,mul_le_mul_of_nonneg_left hs2 hm.le,
    mul_le_mul_of_nonneg_left h1 hm.le,mul_le_mul_of_nonneg_left htz hm.le,
    mul_nonneg hm.le hz0.le]

namespace Model.Admissible
variable {δ b d M : ℝ} {m : Model δ b} {I J : Type*} [Fintype I] [Fintype J]
  {A : AxisFamily m.Q I} {S : ShellLaw m.Q J} (h : m.Admissible A S d M)
include h

lemma abs_rate (T : A.Tilt d) {τ z : ℝ} (ht : 0 < τ) (htz : τ ≤ z) (hz : z ≤ 1/2)
    (htd : τ^d ≤ z^4) (hdec : decay (Fintype.card m.Q) d ≤ z^4)
    (hc : cap (Fintype.card m.Q) d ≤ τ*z) :
    m.avg T.absR ≤ 6000 * M * z := by
  have hm := h.reg.bound
  have hM : 0 < M := by linarith
  have hzp := ht.trans_le htz
  obtain ⟨t,hR⟩ := h.radii
  have hs : cap (Fintype.card m.Q) d ≤ 1/2 := by nlinarith
  have he : 2*cap (Fintype.card m.Q) d ≤ τ := by nlinarith
  have hh := m.light_estimate T S h.reg hR h.ctl h.ha ht ht.le
    (show 0 < z^2 by positivity) (by nlinarith) (show 0 ≤ 1/z by positivity)
  have hl := cost_bound hm hzp (show z ≤ 1 by linarith) htd hdec
  exact abs_rate_math hm ht htz hz hc (hh.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left htd (by positivity)) le_rfl) hl))
    (m.tilt_bound T h.reg hs ht ht he)

lemma variance_rate (T : A.Tilt d) {τ z η : ℝ} (he : 0 < η) (ht : 0 < τ)
    (htz : τ ≤ z) (hz : z ≤ 1/2) (htd : τ^d ≤ z^4)
    (hdec : decay (Fintype.card m.Q) d ≤ z^4) (hc : cap (Fintype.card m.Q) d ≤ τ*z) :
    (∑ C, m.largeWeight η C * T.variance C) ≤ (6000*M + 6*M/η)*z := by
  have hm : 0 < M := by linarith [h.reg.bound]
  have hz' := ht.trans_le htz
  have hs : cap (Fintype.card m.Q) d ≤ z := hc.trans (mul_le_of_le_one_left hz'.le (by linarith))
  refine (m.variance_bound T h.reg (by linarith) he).trans ?_
  refine (add_le_add (h.abs_rate T ht htz hz htd hdec hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 3*M))
      (by positivity : 0 ≤ 2/η))).trans ?_
  exact le_of_eq (by ring)

end Model.Admissible

end
end Erdos1087

end

-- Adapted from Erdos1087/SmallAxis.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
open AxisFamily.Tilt

lemma fourth {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ z : ℝ, 0 < z ∧ z ≤ a ∧ z^d = a^4 := by
  refine ⟨a^(4/d),by positivity,?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_ge ha ha'
      (show (1:ℝ) ≤ 4/d by rw [le_div_iff₀ hd]; linarith)).trans_eq (Real.rpow_one _)
  · rw [← Real.rpow_mul ha.le,div_mul_cancel₀ _ hd.ne']
    norm_cast

lemma full_cost_math {n : ℕ} {d M τ z a u r : ℝ} (hd' : d ≤ 1)
    (hm : 1 ≤ M) (ha : 0 < a) (ha' : a ≤ 1/2) (hz : 0 < z) (hza : z ≤ a)
    (hzd : z^d = a^4) (ht : 0 < τ) (htd : τ^d = z^4)
    (hc : cap n d ≤ a^3) (hs : decay n d ≤ z^4) (hu : u ≤ a^3)
    (hr : r ≤ 2*a^2/a * (12*M) + 1/a^2 * u +
      (9*M*τ^d + compCost n d M τ a (a^2) z) + cellCost n d M τ (z^2) (1/z)) :
    r ≤ 1600 * M * a := by
  have hM : 0 < M := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hz1 : z ≤ 1 := hza.trans ha1
  have h1 : 2*a^2/a * (12*M) = 24*M*a := by field_simp; ring
  have h2 : 1/a^2 * u ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h3 : (18*M*z^d + 3*M*cap n d) / a^2 ≤ 21*M*a := by
    rw [div_le_iff₀ (by positivity),hzd]
    have hs1 : a^4 ≤ a^3 := pow_le_pow_of_le_one ha.le ha1 (by decide)
    linarith [mul_le_mul_of_nonneg_left hs1 hM.le,mul_le_mul_of_nonneg_left hc hM.le]
  have h4 : 9*M*(2*τ)^d/z ≤ 18*M*a := by
    have hpow : (2:ℝ)^d ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd').trans_eq (Real.rpow_one _)
    rw [div_le_iff₀ hz,Real.mul_rpow (by norm_num) ht.le,htd]
    have hl : z^4 ≤ a*z := (pow_le_pow_of_le_one hz.le hz1 (show 2 ≤ 4 by decide)).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hza hz.le)
    linarith [mul_le_mul_of_nonneg_left hl hM.le,
      mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ M*z^4)]
  have h5 := cost_bound hm hz hz1 htd.le hs
  have h6 : τ^d ≤ a := htd.trans_le ((pow_le_of_le_one hz.le hz1 (by decide)).trans hza)
  rw [compCost] at hr
  linarith [mul_le_mul_of_nonneg_left h6 hM.le, mul_le_mul_of_nonneg_left hza hM.le,
    mul_le_mul_of_nonneg_right hm ha.le]

namespace Model.Admissible
variable {δ b d M : ℝ} {m : Model δ b} {I J : Type*} [Fintype I] [Fintype J]
  {A : AxisFamily m.Q I} {S : ShellLaw m.Q J} (h : m.Admissible A S d M)
include h

theorem small_axis {a z τ : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2) (hz : 0 < z) (hza : z ≤ a) (hzd : z^d = a^4)
    (ht : 0 < τ) (htd : τ^d = z^4)
    (hc : cap (Fintype.card m.Q) d ≤ a^3) (hs : decay (Fintype.card m.Q) d ≤ z^4)
    (hu : m.avg (A.neutral h.reg).absR ≤ a^3) :
    m.avg (truncCell τ (squares A.joint)) ≤ 1600 * M * a := by
  obtain ⟨t,hr⟩ := h.radii
  have hc1 : a^3 ≤ a/2 := by
    have hh := pow_le_pow_of_le_one ha.le (by linarith : a ≤ 1) (show 2 ≤ 3 by decide)
    nlinarith
  have hh := m.full_estimate (A.neutral h.reg) S h.reg hr h.ctl h.ha ht ha
    (show 0 < a^2 by positivity) hz (by linarith) (by linarith)
    (show 0 < z^2 by positivity) (by nlinarith) (show 0 ≤ 1/z by positivity)
  rw [A.neutral_joint] at hh
  exact full_cost_math h.reg.small h.reg.bound ha ha' hz hza hzd ht htd hc hs hu hh

end Model.Admissible

/-- Uniformly small retained overlap at a fixed positive cutoff, for large populations. -/
theorem eventual_small_axis {d M ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      m.avg (truncCell τ (squares A.joint)) < ε := by
  have hM : 0 < M := by linarith
  let a := min (1/2) (ε / (3200*M))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := min_le_left _ _
  have hl : 1600*M*a < ε := by
    have hs := (le_div_iff₀ (by positivity : 0 < 3200*M)).mp
      (min_le_right (1/2) (ε / (3200*M)))
    change a * (3200*M) ≤ ε at hs
    linarith
  obtain ⟨z,hz,hza,hzd⟩ := fourth hd hd' ha (by linarith)
  obtain ⟨τ,ht,_,htd⟩ := fourth hd hd' hz (by linarith)
  have hr := (decay_lim (rate_pos hd)).const_mul (6000*M)
  rw [mul_zero] at hr
  refine ⟨τ,ht,?_⟩
  filter_upwards [tilt_scales hd hd',
    (cap_lim hd).eventually (gt_mem_nhds (by positivity : 0 < a^3)),
    (decay_lim hd).eventually (gt_mem_nhds (by positivity : 0 < z^4)),
    hr.eventually (gt_mem_nhds (by positivity : 0 < a^3))] with n hn hc hs hu
  intro m I J iI iJ A S h hcard
  subst n
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hn
  have hu' := h.abs_rate (A.neutral h.reg) h1 h2 h3 h4 h5 h6
  exact (h.small_axis ha ha' hz hza hzd ht htd hc.le hs.le (hu'.trans hu.le)).trans_lt hl

theorem eventual_large_test {d M η ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      |m.avg (fun C => if η ≤ dens C then squares A.joint C -
        (∑ x ∈ C, row A.sym x)^2 else 0)| < ε := by
  have hM : 0 < M := by linarith
  filter_upwards [tilt_scales hd hd',
    eventual_axis_transfer M hd (by positivity : 0 < 2/η^2)
      (by positivity : 0 ≤ 6000*M + 6*M/η) (rate_pos hd) he] with n hn hw
  intro m I J iI iJ A S h hcard
  subst n
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hn
  have hh := hw m.Q I A h.reg (m.largeWeight η) rfl (m.largeWeight_nn η)
    (m.largeWeight_total hη) (fun T => h.variance_rate T hη h1 h2 h3 h4 h5 h6)
  rw [m.largeWeight_eval] at hh
  exact hh

end
end Erdos1087

end

-- Adapted from Erdos1087/Stationary.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section

def atomCost (n : ℕ) (M : ℝ) := 2*M / n

lemma atom_lim (M : ℝ) : Tendsto (fun n => atomCost n M) atTop (𝓝 0) := by
  unfold atomCost
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

namespace AxisFamily
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {d M : ℝ} (A : AxisFamily V I)

def stationary (h : A.Regular d M) :
    Law (univ : Finset V) (atomCost (Fintype.card V) M) where
  w := row A.sym
  low x _ := sum_nonneg fun y _ =>
    div_nonneg (add_nonneg (A.joint_nn x y) (A.joint_nn y x)) (by norm_num)
  high x _ := A.sym_upper h x
  total := A.sym_total

lemma stationary_dom (h : A.Regular d M) (x : V) :
    (A.stationary h).w x ≤ 2*M * prob univ x := by
  simpa only [prob,mem_univ,ite_true,card_univ,mul_one_div,stationary] using A.sym_upper h x

lemma stationary_mass (h : A.Regular d M) (C : Finset V) :
    (A.stationary h).mass C ≤ 2*M*dens C := by
  rw [Law.full_mass]
  have h1 := sum_le_sum (s:=C) fun x _ => A.stationary_dom h x
  rw [← mul_sum,sum_prob_cell,cellProb,univ_inter,card_univ] at h1
  exact h1

lemma stationary_pair (h : A.Regular d M) (hs : atomCost (Fintype.card V) M ≤ 1/2)
    (x y : V) : pairProb univ x y ≤ 8*M^2 * (A.stationary h).coupled x y := by
  let n := (Fintype.card V : ℝ)
  have hn : 2 ≤ n := by unfold n; exact_mod_cast h.size
  have hn0 : 0 < n := by linarith
  have hm : 0 < M := by linarith [h.bound]
  let p := A.stationary h
  by_cases hxy : x = y
  · simp [pairProb,hxy,Law.coupled]
  have ht : pairProb univ x y ≤ 2 * (1/n * (1/n)) := by
    simp only [pairProb,mem_univ,hxy,ne_eq,not_false_eq_true,true_and,ite_true,card_univ]
    change 1 / (n*(n-1)) ≤ _
    rw [div_mul_div_comm,← mul_div_assoc,div_le_div_iff₀
      (mul_pos hn0 (by linarith)) (by positivity)]
    nlinarith
  have hx : 1/n ≤ 2*M * p.w x := A.sym_lower h x
  have hy : 1/n ≤ 2*M * p.w y := A.sym_lower h y
  have hz := mul_le_mul hx hy (by positivity) (by linarith [show 0 < 1/n by positivity])
  have hpr : p.w x * p.w y ≤ p.coupled x y := by
    rw [Law.coupled,if_neg hxy]
    exact le_div_self (mul_nonneg (p.low x (mem_univ _)) (p.low y (mem_univ _)))
      (by linarith [p.denom.1]) p.denom.2
  change _ ≤ 8*M^2*p.coupled x y
  linarith [mul_le_mul_of_nonneg_left hpr (sq_nonneg M)]

lemma stationary_comp (h : A.Regular d M) (hs : atomCost (Fintype.card V) M ≤ 1/2)
    (C : Finset V) : pairCell univ C ≤ 8*M^2 * (A.stationary h).distinctMass C := by
  rw [← Law.coupled_square,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun y _ => A.stationary_pair h hs x y

end AxisFamily

namespace Model
variable {δ b : ℝ} (m : Model δ b) {I : Type*} [Fintype I]
variable {d M : ℝ} (A : AxisFamily m.Q I)

lemma stationary_bound (h : A.Regular d M) (hs : atomCost (Fintype.card m.Q) M ≤ 1/2) :
    m.avg (A.stationary h).distinctMass ≤
      m.avg (squares A.joint) + 8*M*atomCost (Fintype.card m.Q) M := by
  let p := A.stationary h
  let s := atomCost (Fintype.card m.Q) M
  have hm : 0 < M := by linarith [h.bound]
  have hs0 : 0 ≤ s := by unfold s atomCost; positivity
  have hh := m.weighted_identity
  have hi : weightedIntegral m.weight (squares A.joint) =
      m.offset + 2 * ∑ x, p.w x * m.potential x := by
    rw [show squares A.joint = fun C => ∑ x ∈ C, ∑ y ∈ C, A.joint x y from rfl,
      weighted_additive _ _ _ hh _ A.joint_diag A.joint_total,mul_sum]
    refine congrArg (m.offset + ·) (sum_congr rfl fun x _ => ?_)
    change _ = 2*(row A.sym x * m.potential x)
    rw [A.sym_row]
    ring
  have hv := (abs_le.mp (p.conditioning_error hs m.weight m.offset
    m.potential m.potential_nonneg hh)).2
  have hu : ∑ x, p.w x * m.potential x ≤ 2*M*m.scale := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m.mean_le_scale (by positivity : 0 ≤ 2*M))
    rw [meanPotential,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (A.stationary_dom h x) (m.potential_nonneg x)
  rw [avg,avg,hi,div_le_iff₀ m.scale_pos,add_mul,div_mul_cancel₀ _ m.scale_pos.ne']
  change weightedIntegral m.weight p.distinctMass ≤ _ + 8*M*s*m.scale
  change _ ≤ 4*s*_ at hv
  linarith [mul_le_mul_of_nonneg_left hu hs0]

lemma split_point (h : A.Regular d M) (hs : atomCost (Fintype.card m.Q) M ≤ 1/2)
    {T η : ℝ} (ht : T < η*Fintype.card m.Q) (C : Finset m.Q) :
    (if (#C:ℝ) ≤ T then pairCell univ C else 0) ≤
      8*M^2 * ((A.stationary h).distinctMass C -
        (if η ≤ dens C then (∑ x ∈ C, row A.sym x)^2 else 0) +
        (atomCost (Fintype.card m.Q) M * (2*M)) * (if η ≤ dens C then dens C else 0)) := by
  by_cases hc : η ≤ dens C
  · have hnc : 0 < (Fintype.card m.Q:ℝ) := by
      exact_mod_cast (by have := h.size; omega : 0 < Fintype.card m.Q)
    have hh := ht.trans_le ((le_div_iff₀ hnc).mp hc)
    simp only [hc,ite_true,not_le.mpr hh,ite_false]
    apply mul_nonneg (by positivity : 0 ≤ 8*M^2)
    have lo := ((A.stationary h).distinct_bounds hs C).2.1
    have hm : 0 < M := by linarith [h.bound]
    have hi := mul_le_mul_of_nonneg_left (A.stationary_mass h C)
      (by unfold atomCost; positivity : 0 ≤ atomCost (Fintype.card m.Q) M)
    have he : ∑ x ∈ C, row A.sym x = (A.stationary h).mass C := (Law.full_mass (A.stationary h) C).symm
    rw [he]
    linarith
  · simp only [hc,ite_false,mul_zero,sub_zero,add_zero]
    split
    · exact A.stationary_comp h hs C
    · exact mul_nonneg (by positivity) (((A.stationary h).distinct_bounds hs C).1)

theorem split_small (h : A.Regular d M) (hs : atomCost (Fintype.card m.Q) M ≤ 1/2)
    {T η : ℝ} (he : 0 < η) (ht : T < η*Fintype.card m.Q) :
    m.small T / m.scale ≤ 8*M^2 * (m.avg (truncCell η (squares A.joint)) +
      |m.avg (fun C => if η ≤ dens C then squares A.joint C -
        (∑ x ∈ C, row A.sym x)^2 else 0)| +
      (8*M + 4*M/η)*atomCost (Fintype.card m.Q) M) := by
  have hm : 0 < M := by linarith [h.bound]
  have hp := m.avg_mono (fun C _ => m.split_point A h hs ht C)
  rw [m.avg_mul,m.avg_add,m.avg_sub,m.avg_mul] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let r (C : Finset m.Q) := if η ≤ dens C then (∑ x ∈ C, row A.sym x)^2 else 0
  let e (C : Finset m.Q) := if η ≤ dens C then squares A.joint C -
      (∑ x ∈ C, row A.sym x)^2 else 0
  have hi : m.avg (squares A.joint) ≤ m.avg (truncCell η (squares A.joint)) + m.avg e +
      m.avg r := by
    rw [← m.avg_add,← m.avg_add]
    refine m.avg_mono fun C _ => ?_
    have h0 : 0 ≤ squares A.joint C :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => A.joint_nn x y
    unfold truncCell e r
    split_ifs <;> linarith
  have ht' := mul_le_mul_of_nonneg_left (m.avg_large he)
    (by unfold atomCost; positivity : 0 ≤ atomCost (Fintype.card m.Q) M * (2*M))
  have hv := le_abs_self (m.avg e)
  dsimp only [r,e] at hi hv
  rw [show atomCost (Fintype.card m.Q) M * (2*M) * (2/η) =
    4*M/η*atomCost (Fintype.card m.Q) M by ring] at ht'
  linarith [m.stationary_bound A h hs]

end Model
def cutoff (n : ℕ) (c : ℝ) := decay n c * n

theorem eventual_small_pair {d M ε c : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      m.small (cutoff n c) / m.scale < ε := by
  have hM : 0 < M := by linarith
  let z := ε / (32*M^2)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨η,hη,hq⟩ := eventual_small_axis δ b hd hd' hm hz
  have hh := (atom_lim M).const_mul (8*M+4*M/η)
  rw [mul_zero] at hh
  filter_upwards [hq,eventual_large_test δ b hd hd' hm hη hz,
    hh.eventually (gt_mem_nhds hz), (decay_lim hc).eventually (gt_mem_nhds hη),
    (atom_lim M).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n h1 h2 h3 h4 h5
  intro m I J iI iJ A S h hcard
  subst n
  have hn : 0 < (Fintype.card m.Q:ℝ) := by
    exact_mod_cast (by have := m.population; omega : 0 < Fintype.card m.Q)
  refine (m.split_small A h.reg h5.le hη
    (show cutoff (Fintype.card m.Q) c < η * Fintype.card m.Q by
      exact mul_lt_mul_of_pos_right h4 hn)).trans_lt ?_
  have hb : 8*M^2*(z+z+z) < ε := by
    have heq : z*(32*M^2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  exact lt_trans (mul_lt_mul_of_pos_left (add_lt_add
    (add_lt_add (h1 m I J A S h rfl) (h2 m I J A S h rfl)) h3) (by positivity)) hb

lemma cutoff_pow {n : ℕ} (hn : 0 < n) (c : ℝ) : cutoff n c = (n:ℝ)^(1-c) := by
  rw [cutoff,decay,sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one,mul_comm]

lemma cutoff_lim {c : ℝ} (hc : c < 1) : Tendsto (fun n => cutoff n c) atTop atTop := by
  refine Tendsto.congr' ?_ ((tendsto_rpow_atTop (by linarith : 0 < 1-c)).comp
    tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn using (cutoff_pow hn c).symm

end
end Erdos1087

end

-- Adapted from Erdos1087/Family.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section

structure Family {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (w : U → ℝ) (B : U → Finset V) (d L : ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : (∑ i, w i) = 1
  size : ∀ i, 2 ≤ #(B i)
  large : ∀ i, (Fintype.card V : ℝ)^d ≤ #(B i)
  dom : ∀ x, (∑ i, w i * prob (B i) x) ≤ L * prob univ x

namespace Family
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
variable {w : U → ℝ} {B : U → Finset V} {d L : ℝ} (f : Family w B d L)
include f

lemma ne (i : U) : (B i).Nonempty := card_pos.mp (by have := f.size i; omega)

lemma population : 2 ≤ Fintype.card V := by
  by_cases he : Nonempty U
  · obtain ⟨i⟩ := he
    exact (f.size i).trans (card_le_univ _)
  · have hz : (univ : Finset U) = ∅ := by ext i; exact (he ⟨i⟩).elim
    have hh := f.total
    rw [hz,sum_empty] at hh
    norm_num at hh

lemma atoms (i : U) : 2/(#(B i):ℝ) ≤ 2*decay (Fintype.card V) d := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (reciprocal_card (by have := f.population; omega)
    (f.large i)) (by norm_num)

lemma atom_prob (i : U) (x : V) : prob (B i) x ≤ decay (Fintype.card V) d := by
  have hn : 0 < Fintype.card V := by have := f.population; omega
  unfold prob
  split
  · exact reciprocal_card hn (f.large i)
  · exact (decay_pos hn d).le

lemma correction (i : U) : 1 / ((#(B i):ℝ)-1) ≤ 2*decay (Fintype.card V) d := by
  have hn : (2:ℝ) ≤ #(B i) := by exact_mod_cast f.size i
  exact le_trans ((div_le_div_iff₀ (by linarith : 0 < (#(B i) : ℝ)-1)
    (by linarith : 0 < (#(B i):ℝ))).mpr (by linarith)) (f.atoms i)

lemma correction_univ : 1 / ((Fintype.card V:ℝ)-1) ≤ 2*decay (Fintype.card V) d := by
  have he : Nonempty U := by
    by_contra h
    have hz : (univ : Finset U) = ∅ := by ext i; exact (h ⟨i⟩).elim
    have hh := f.total
    rw [hz,sum_empty] at hh
    norm_num at hh
  obtain ⟨i⟩ := he
  have h2 : (2:ℝ) ≤ #(B i) := by exact_mod_cast f.size i
  refine le_trans (one_div_le_one_div_of_le (by linarith : 0 < (#(B i):ℝ)-1) ?_) (f.correction i)
  gcongr
  exact card_le_univ _

end Family

namespace Model
variable {δ b : ℝ} (m : Model δ b)
variable {U : Type*} [Fintype U] {w : U → ℝ} {B : U → Finset m.Q} {d L : ℝ}

lemma family_bound (f : Family w B d L) (hl : 0 ≤ L)
    (ht : 1 ≤ cutoff (Fintype.card m.Q) (d/2)) :
    m.avg (varianceCell w B (cutoff (Fintype.card m.Q) (d/2))) ≤
      4*(L+1)*decay (Fintype.card m.Q) (d/2) +
      4*L*(m.small (cutoff (Fintype.card m.Q) (d/2))/m.scale) := by
  let n := Fintype.card m.Q
  have hn : 0 < n := by unfold n; have := m.population; omega
  have h0 := decay_pos hn (d/2)
  have h1 := decay_pos hn d
  have he := m.family_variance w B _ L (2*decay n d) (decay n (d/2)) f.nn f.total.le ht
    hl (by positivity) h0 le_rfl f.size f.correction f.correction_univ f.dom
  have hx : 2*(2*decay n d)*(L+1)/decay n (d/2) = 4*(L+1)*decay n (d/2) := by
    rw [div_eq_iff h0.ne']
    have hd : decay n d = decay n (d/2)*decay n (d/2) := by rw [← decay_mul hn,add_halves]
    rw [hd]
    ring
  rw [hx] at he
  refine (div_le_div_of_nonneg_right he m.scale_pos.le).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc (4*L)]
  exact add_le_add (mul_le_of_le_one_right (by positivity) m.avg_pair) le_rfl

end Model
/-- Both sampling families may use this estimate without a density hypothesis
on individual directed legs. -/
theorem eventual_family {d M L ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hl : 0 < L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      ∀ (U : Type*) [Fintype U] (w : U → ℝ) (B : U → Finset m.Q), Family w B d L →
        m.avg (varianceCell w B (cutoff n (d/2))) < ε := by
  have hp : 0 < d/2 := by positivity
  have h1 := (decay_lim hp).const_mul (4*(L+1))
  rw [mul_zero] at h1
  filter_upwards [(cutoff_lim (show d/2 < 1 by linarith)).eventually (eventually_ge_atTop 1),
    eventual_small_pair δ b hd hd' hm hp (by positivity : 0 < ε/(8*L)),
    h1.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with n hn hs h2
  intro m I J iI iJ A S h hcard U iU w B f
  subst n
  refine (m.family_bound f hl.le hn).trans_lt ?_
  have h3 := (lt_div_iff₀ (by positivity : 0 < 8*L)).mp (hs m I J A S h rfl)
  linarith

namespace Model
variable {δ b : ℝ} (m : Model δ b)

theorem uniform_control (p : m.Q → m.Q → ℝ) (M : ℝ)
    (hd : ∀ x, p x x = 0) (h1 : (∑ x, ∑ y, p x y) = 1)
    (hm : ∀ x, (∑ y, p x y) + (∑ y, p y x) ≤ M * prob univ x) :
    weightedIntegral m.weight (squares p) ≤ (1 + 2*M)*m.W₂ := by
  let c := m.meanPotential - 2*m.W₂
  let r := fun x => ((∑ y, p x y) + (∑ y, p y x))
  have hr : ∑ x, r x = 2 := by
    unfold r
    rw [sum_add_distrib,h1,sum_comm,h1]
    norm_num
  have hp : ∑ x, prob (univ : Finset m.Q) x = 1 := by
    have : Nonempty m.Q := Fintype.card_pos_iff.mp (by have := m.population; omega)
    exact sum_prob _ univ_nonempty
  have hu : ∑ x, r x * (m.potential x-c) ≤ M * ∑ x, prob univ x * (m.potential x-c) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm x) (sub_nonneg.mpr (m.point_lower x))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hr,hp,one_mul] at hu
  have hb := weighted_additive _ _ _ m.weighted_identity p hd h1
  change weightedIntegral m.weight (squares p) = m.offset + ∑ x, r x * m.potential x at hb
  change _ ≤ M*m.meanPotential - M*c at hu
  unfold c at hu
  linarith [m.normalization,m.w_nonneg]

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/ScaleLemmas.lean
section

/-
Adapted in part from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ArithmeticGraphs.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: keep only the general scale definitions and elementary estimates.
-/

namespace OAI
noncomputable section
namespace WeakPinned
open NumberField Variance Global
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type*} [Field K] [NumberField K]
variable (Z₁ Z₂ : V → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

def overlapScale : ℝ := weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (pairCell Finset.univ)
def potentialScale : ℝ := ∑ x, prob Finset.univ x * totalPotential Z₁ Z₂ h₁ h₂ x

lemma overlapScale_nonneg : 0 ≤ overlapScale Z₁ Z₂ h₁ h₂ := by
  exact Finset.sum_nonneg (fun C _ => mul_nonneg (totalMass_nonneg Z₁ Z₂ h₁ h₂ C) (pairCell_nonneg _ _))

lemma potentialScale_nonneg : 0 ≤ potentialScale Z₁ Z₂ h₁ h₂ := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (totalPotential_nonneg Z₁ Z₂ h₁ h₂ x)
  simp only [prob,Finset.mem_univ,ite_true]
  positivity

namespace Variance
variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I]

lemma varianceCell_nonneg (w : I → ℝ) (B : I → Finset P) (T : ℝ)
    (hw : ∀ i, 0≤w i) (C : Finset P) : 0≤varianceCell w B T C := by
  unfold varianceCell
  split_ifs
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  · apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    split_ifs <;> positivity

end Variance
end WeakPinned
end
end OAI

end

-- Adapted from Erdos1087/MinPotentials.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/MinPotentials.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology

namespace WeakPinned.Variance
open scoped BigOperators
variable {P : Type u1} {I : Type u2} [Fintype P] [DecidableEq P] [Fintype I]

/-- The giant-complement second moment estimate needed to compare W and W₂.
The linear error, unlike an absolute singleton error, can be integrated. -/
lemma cell_second_moment (w : I → ℝ) (B : I → Finset P) (T M κ : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)≤1) (hT : 1≤T) (hκ : 0≤κ)
    (hk : ∀ i, 2/((B i).card:ℝ)≤κ)
    (hdom : ∀ x, (∑ i, w i*prob (B i) x)≤M*prob Finset.univ x) (C : Finset P) :
    (∑ i, w i*(cellProb (B i) C)^2) ≤
      2*varianceCell w B T C + 4*pairCell Finset.univ C + κ*M*cellProb Finset.univ C := by
  have hmean := mean_cell_bound w B C M hdom
  have hm : 0≤M*cellProb Finset.univ C := (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (cellProb_nonneg _ _))).trans hmean
  unfold varianceCell
  split_ifs with hlarge
  · have hmC : 2≤C.card := by have : (1:ℝ)<C.card := hT.trans_lt hlarge; exact_mod_cast this
    have hcomp := (uniform_pair_comparison C hmC).1
    have hb : (∑ i, w i*(cellProb Finset.univ C)^2) ≤ (cellProb Finset.univ C)^2 := by
      rw [← Finset.sum_mul]
      nlinarith [sq_nonneg (cellProb Finset.univ C)]
    have hh : (∑ i, w i*(cellProb (B i) C)^2) ≤
        2*(∑ i, w i*(cellProb (B i) C-cellProb Finset.univ C)^2) +
        2*(∑ i, w i*(cellProb Finset.univ C)^2) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (show (cellProb (B i) C)^2 ≤
        2*(cellProb (B i) C-cellProb Finset.univ C)^2+2*(cellProb Finset.univ C)^2 by
          nlinarith [sq_nonneg (cellProb (B i) C-2*cellProb Finset.univ C)]) (hw i)
      nlinarith
    nlinarith [mul_nonneg hκ hm]
  · have hh : (∑ i, w i*(cellProb (B i) C)^2) ≤
        (∑ i, w i*(if 2/((B i).card:ℝ)≤cellProb (B i) C then (cellProb (B i) C)^2 else 0)) +
        κ*(∑ i, w i*cellProb (B i) C) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · nlinarith [mul_nonneg hκ (mul_nonneg (hw i) (cellProb_nonneg (B i) C))]
      · have hp : cellProb (B i) C≤κ := (le_of_lt (lt_of_not_ge hi)).trans (hk i)
        have h := mul_le_mul_of_nonneg_left hp (mul_nonneg (hw i) (cellProb_nonneg (B i) C))
        nlinarith
    have hκmean := mul_le_mul_of_nonneg_left hmean hκ
    nlinarith [pairCell_nonneg Finset.univ C]

/-- Small positive-mass cut contributions are slice contributions or variance. -/
lemma small_mass_qCell {w : I → ℝ} {B : I → Finset P} (src : I → P) (T δ : ℝ)
    (hw : ∀ i, 0≤w i) (hδ : 0<δ) (hk : ∀ i, 2/((B i).card:ℝ)≤2*δ)
    (C : Finset P) (hC : cellProb Finset.univ C≤δ) :
    (∑ i, w i*(if src i ∈ C then cellProb (B i) C else 0)) ≤
      (∑ i, w i*(if src i ∈ C ∧ cellProb (B i) C<2*δ then cellProb (B i) C else 0)) +
      (2/δ)*varianceCell w B T C := by
  let err := fun i => if T<C.card then (cellProb (B i) C-cellProb Finset.univ C)^2
    else (1/2)*(if 2/((B i).card:ℝ)≤cellProb (B i) C then (cellProb (B i) C)^2 else 0)
  have he : varianceCell w B T C=∑ i, w i*err i := by
    unfold varianceCell err
    split_ifs <;> simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hnon (i) : 0≤err i := by dsimp [err]; split_ifs <;> positivity
  have hpoint (i) : (if src i ∈ C then cellProb (B i) C else 0) ≤
      (if src i ∈ C ∧ cellProb (B i) C<2*δ then cellProb (B i) C else 0)+(2/δ)*err i := by
    by_cases hs : src i ∈ C
    · by_cases hsmall : cellProb (B i) C<2*δ
      · simp only [hs,hsmall,true_and,ite_true]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hnon i))
      · have hp2 : 2*δ≤cellProb (B i) C := le_of_not_gt hsmall
        simp only [hs,hsmall,true_and,ite_true,ite_false,zero_add]
        rw [show (2/δ)*err i=2*err i/δ by ring]
        apply (le_div_iff₀ hδ).mpr
        dsimp [err]
        split_ifs with hl hp
        · have hd : δ≤cellProb (B i) C-cellProb Finset.univ C := by linarith
          have hp := cellProb_nonneg (B i) C
          nlinarith [mul_nonneg (by linarith : 0≤cellProb (B i) C-2*cellProb Finset.univ C)
            (by linarith : 0≤cellProb (B i) C-cellProb Finset.univ C),
            mul_nonneg hp (sub_nonneg.mpr hd)]
        · nlinarith [mul_nonneg (cellProb_nonneg (B i) C)
            (by linarith : 0≤cellProb (B i) C-δ)]
        · exact False.elim (hp ((hk i).trans hp2))
    · simp only [hs,false_and,ite_false,zero_add]
      exact mul_nonneg (by positivity) (hnon i)
  rw [he,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_left (hpoint i) (hw i)
  convert hh using 1; ring

end WeakPinned.Variance

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
open scoped BigOperators
variable {P : Type u3} [Fintype P] [DecidableEq P] (d : Depth P)

lemma mem_giant_iff_cell (r : ℝ) (x : P) :
    x ∈ d.giant r ↔ Fintype.card P < 2*(d.cell r x).card := by
  constructor
  · intro hx
    obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
    have hc := (d.mem_giants r C).mp hC
    simpa only [d.cell_of_mem hc.1 hx] using hc.2
  · intro hx
    have hc : d.cell r x ∈ d.giants r := (d.mem_giants r _).mpr ⟨d.cell_mem_cells _ _,hx⟩
    rw [d.giant_eq hc]
    exact d.self_mem_cell r x

lemma mem_giant_exists (r : ℝ) (x : P) :
    x ∈ d.giant r ↔ ∃ C : Finset P, Fintype.card P < 2*C.card ∧ ∀ y ∈ C, d.share r x y := by
  rw [d.mem_giant_iff_cell]
  constructor
  · intro hc
    exact ⟨d.cell r x,hc,fun y hy => (d.mem_cell r x y).mp hy⟩
  · rintro ⟨C,hc,hs⟩
    have hsub : C ⊆ d.cell r x := fun y hy => (d.mem_cell r x y).mpr (hs y hy)
    have := Finset.card_le_card hsub
    omega

lemma mem_giant_mono {r t : ℝ} (htr : t ≤ r) {x : P} (hx : x ∈ d.giant r) : x ∈ d.giant t := by
  rw [d.mem_giant_iff_cell] at hx ⊢
  have := Finset.card_le_card (d.cell_mono htr x)
  omega

lemma isClosed_mem_giant (x : P) : IsClosed {r : ℝ | x ∈ d.giant r} := by
  simp_rw [d.mem_giant_exists,Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro C
  simp only [Set.ofPred_and]
  apply IsClosed.inter
  · by_cases h : Fintype.card P < 2*C.card <;> simp [h]
  · simp_rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    apply isClosed_iInter
    intro hy
    by_cases hxy : x=y
    · simp [share,hxy]
    · simp only [share,hxy,false_or]
      exact isClosed_le continuous_id continuous_const

lemma mem_giant_low (hn : 2 ≤ Fintype.card P) (x : P) : x ∈ d.giant (-d.radius) := by
  rw [d.mem_giant_iff_cell,d.cell_of_low le_rfl,Finset.card_univ]
  omega

lemma mem_giant_le_M (hn : 2 ≤ Fintype.card P) {r : ℝ} {x : P} (hx : x ∈ d.giant r) : r ≤ d.M := by
  obtain ⟨C,hC,_⟩ := Finset.mem_biUnion.mp hx
  exact (d.giants_cutoff hn r).mp ⟨C,hC⟩

/-- The last level at which the vertex belongs to the nested giant. -/
def departure (x : P) : ℝ := sSup {r : ℝ | x ∈ d.giant r}

lemma departure_cutoff (hn : 2 ≤ Fintype.card P) (x : P) (r : ℝ) :
    x ∈ d.giant r ↔ r ≤ d.departure x := by
  have hne : Set.Nonempty {t : ℝ | x ∈ d.giant t} := ⟨-d.radius,d.mem_giant_low hn x⟩
  have hbd : BddAbove {t : ℝ | x ∈ d.giant t} := ⟨d.M,fun t ht => d.mem_giant_le_M hn ht⟩
  exact ⟨fun hx => le_csSup hbd hx,fun hr => d.mem_giant_mono hr ((d.isClosed_mem_giant x).csSup_mem hne hbd)⟩

lemma departure_le_M (hn : 2 ≤ Fintype.card P) (x : P) : d.departure x ≤ d.M :=
  d.mem_giant_le_M hn ((d.departure_cutoff hn x _).mpr le_rfl)

lemma outside_departure (hn : 2 ≤ Fintype.card P) (x : P) :
    (fun r => d.outsideIndicator r x) = (Set.Ioc (d.departure x) d.M).indicator (fun _ => (1:ℝ)) := by
  funext r
  simp only [outsideIndicator,d.giants_cutoff hn,d.departure_cutoff hn,not_le,Set.indicator,Set.mem_Ioc]
  congr 1
  exact propext and_comm

lemma integral_one_Ioc {a b : ℝ} (hab : a ≤ b) :
    (∫ r : ℝ, (Set.Ioc a b).indicator (fun _ => (1:ℝ)) r)=b-a := by
  rw [integral_indicator measurableSet_Ioc,integral_const]
  simp [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma potential_departure (hn : 2 ≤ Fintype.card P) (x : P) : d.potential x = d.M-d.departure x := by
  unfold potential
  rw [d.outside_departure hn x,integral_one_Ioc (d.departure_le_M hn x)]

lemma outside_product (hn : 2 ≤ Fintype.card P) (x y : P) :
    (fun r => d.outsideIndicator r x*d.outsideIndicator r y) =
      (Set.Ioc (max (d.departure x) (d.departure y)) d.M).indicator (fun _ => (1:ℝ)) := by
  funext r
  rw [congrFun (d.outside_departure hn x) r,congrFun (d.outside_departure hn y) r]
  simp only [Set.indicator,Set.mem_Ioc,max_lt_iff]
  split_ifs <;> simp_all

/-- Exact layer-cake identity, including the finite set of threshold ties. -/
lemma min_potential (hn : 2 ≤ Fintype.card P) (x y : P) :
    min (d.potential x) (d.potential y) = ∫ r, d.outsideIndicator r x*d.outsideIndicator r y := by
  rw [d.outside_product hn x y,integral_one_Ioc (max_le (d.departure_le_M hn x) (d.departure_le_M hn y)),
    d.potential_departure hn x,d.potential_departure hn y]
  exact min_sub_sub_left d.M (d.departure x) (d.departure y)

end WeakPinned.Hierarchy.Depth

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace WeakPinned.MinKernel
variable {P : Type u4} [Fintype P]

def step (a : ℝ) : ℝ → ℝ := (Set.Ioc 0 a).indicator (fun _ => 1)

lemma integrable_step (a : ℝ) : Integrable (step a) := by
  rw [step,integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma step_mul (a b : ℝ) : (fun r => step a r*step b r)=step (min a b) := by
  funext r
  simp only [step,Set.indicator,Set.mem_Ioc,le_min_iff]
  split_ifs <;> simp_all

lemma integral_step (a : ℝ) (ha : 0≤a) : (∫ r, step a r)=a := by
  rw [step,integral_indicator measurableSet_Ioc]
  simp [integral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal ha]

def tail (p a : P → ℝ) (r : ℝ) : ℝ := ∑ x, p x*step (a x) r

def energy (p a b : P → ℝ) : ℝ := ∑ x, ∑ y, p x*p y*min (a x) (b y)

lemma tail_product (p a b : P → ℝ) :
    (fun r => tail p a r*tail p b r) = fun r => ∑ x, ∑ y, (p x*p y)*step (min (a x) (b y)) r := by
  funext r
  simp only [tail]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← congrFun (step_mul (a x) (b y)) r]
  ring

lemma integrable_tail_product (p a b : P → ℝ) : Integrable (fun r => tail p a r*tail p b r) := by
  rw [tail_product]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (integrable_step _).const_mul _

lemma energy_integral (p a b : P → ℝ) (ha : ∀ x, 0≤a x) (hb : ∀ x, 0≤b x) :
    energy p a b = ∫ r, tail p a r*tail p b r := by
  rw [tail_product,integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => (integrable_step _).const_mul _)]
  simp_rw [integral_finsetSum _ (fun y _ => (integrable_step _).const_mul _),integral_const_mul]
  simp only [integral_step _ (le_min (ha _) (hb _)),energy]

lemma energy_cross (p a b : P → ℝ) (ha : ∀ x, 0≤a x) (hb : ∀ x, 0≤b x) :
    2*energy p a b ≤ energy p a a+energy p b b := by
  rw [energy_integral p a b ha hb,energy_integral p a a ha ha,energy_integral p b b hb hb]
  rw [← integral_const_mul,← integral_add (integrable_tail_product p a a) (integrable_tail_product p b b)]
  apply integral_mono ((integrable_tail_product p a b).const_mul 2)
    ((integrable_tail_product p a a).add (integrable_tail_product p b b))
  intro r
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (tail p a r-tail p b r)]

lemma min_add_four (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    min (a+b) (c+d) ≤ min a c+min a d+min b c+min b d := by
  simp only [min_def]
  split_ifs <;> linarith

lemma energy_sum (p a b : P → ℝ) (hp : ∀ x, 0≤p x) (ha : ∀ x, 0≤a x) (hb : ∀ x, 0≤b x) :
    energy p (a+b) (a+b) ≤ 2*(energy p a a+energy p b b) := by
  have hh : energy p (a+b) (a+b) ≤ energy p a a+energy p a b+energy p b a+energy p b b := by
    unfold energy
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    have h := mul_le_mul_of_nonneg_left (min_add_four (a x) (b x) (a y) (b y) (ha x) (hb x) (ha y) (hb y))
      (mul_nonneg (hp x) (hp y))
    simpa only [Pi.add_apply,mul_add] using h
  nlinarith [energy_cross p a b ha hb,energy_cross p b a hb ha]
end WeakPinned.MinKernel

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
open scoped BigOperators
variable {P : Type u5} [Fintype P] [DecidableEq P]
variable (d : Depth P)

def outsideMass (p : P → ℝ) (r : ℝ) : ℝ := ∑ x, p x*d.outsideIndicator r x

lemma integrable_outside_product (hn : 2 ≤ Fintype.card P) (x y : P) :
    Integrable (fun r => d.outsideIndicator r x*d.outsideIndicator r y) := by
  rw [d.outside_product hn x y,integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma outsideMass_square (p : P → ℝ) (r : ℝ) :
    (d.outsideMass p r)^2 = ∑ x, ∑ y, p x*p y*(d.outsideIndicator r x*d.outsideIndicator r y) := by
  unfold outsideMass
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma iid_min_potential (hn : 2 ≤ Fintype.card P) (p : P → ℝ) :
    MinKernel.energy p d.potential d.potential = ∫ r, (d.outsideMass p r)^2 := by
  simp only [d.outsideMass_square]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => (d.integrable_outside_product hn x y).const_mul _)]
  simp_rw [integral_finsetSum _ (fun y _ => (d.integrable_outside_product hn _ y).const_mul _),integral_const_mul]
  simp only [MinKernel.energy,d.min_potential hn]

/-- The source min-potential upper bound before averaging places and grids. -/

theorem iid_min_two_potentials (d' : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ x, 0≤p x) :
    (∑ x, ∑ y, p x*p y*min (d.potential x+d'.potential x) (d.potential y+d'.potential y)) ≤
      2*((∫ r, (d.outsideMass p r)^2)+(∫ r, (d'.outsideMass p r)^2)) := by
  rw [← d.iid_min_potential hn p,← d'.iid_min_potential hn p]
  exact MinKernel.energy_sum p d.potential d'.potential hp d.potential_nonneg d'.potential_nonneg
end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory Variance
open scoped BigOperators
variable {P : Type u6} {I : Type u7} [Fintype P] [DecidableEq P] [Fintype I]
variable (d : Depth P)

lemma outsideMass_prob (B : Finset P) {r : ℝ} {G : Finset P} (hG : G∈d.giants r) :
    d.outsideMass (prob B) r=cellProb B Gᶜ := by
  have hne : (d.giants r).Nonempty := ⟨G,hG⟩
  have he (x) : prob B x*d.outsideIndicator r x=if x∈Gᶜ then prob B x else 0 := by
    simp only [outsideIndicator,hne,d.giant_eq hG,true_and]
    by_cases hx : x∈G <;> simp [hx]
  simp only [outsideMass,he,Finset.sum_ite_mem,Finset.univ_inter,sum_prob_cell]

lemma outsideMass_zero (p : P → ℝ) {r : ℝ} (hG : ¬(d.giants r).Nonempty) : d.outsideMass p r=0 := by
  simp [outsideMass,outsideIndicator,hG]

lemma sumCells_nonneg (f : Finset P → ℝ) (hf : ∀ C, 0≤f C) (r : ℝ) : 0≤d.sumCells f r := by
  rw [d.sumCells_count]
  exact Finset.sum_nonneg (fun C _ => mul_nonneg (by unfold count; positivity) (hf C))

lemma complement_le_sumCells (f : Finset P → ℝ) (hf : ∀ C, 0≤f C) {r : ℝ} {G : Finset P}
    (hG : G∈d.giants r) : f Gᶜ≤d.sumCells f r := by
  have hs : d.giants r={G} := Finset.ext fun C => by
    simp only [Finset.mem_singleton]
    exact ⟨fun hC => d.giants_unique hC hG,fun h => h ▸ hG⟩
  rw [d.sumCells_split,hs,Finset.sum_singleton]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun C _ => by split_ifs <;> simp_all only [le_refl]))

lemma outside_square_bound (w : I → ℝ) (B : I → Finset P) (T M κ : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)≤1) (hT : 1≤T) (hκ : 0≤κ)
    (hk : ∀ i, 2/((B i).card:ℝ)≤κ)
    (hdom : ∀ x, (∑ i, w i*prob (B i) x)≤M*prob Finset.univ x) (r : ℝ) :
    (∑ i, w i*(d.outsideMass (prob (B i)) r)^2) ≤
      d.sumCells (fun C => 2*varianceCell w B T C+4*pairCell Finset.univ C) r +
      κ*M*d.outsideMass (prob Finset.univ) r := by
  have hf (C : Finset P) : 0≤2*varianceCell w B T C+4*pairCell Finset.univ C :=
    add_nonneg (mul_nonneg (by norm_num) (varianceCell_nonneg w B T hw C))
      (mul_nonneg (by norm_num) (pairCell_nonneg _ _))
  by_cases hg : (d.giants r).Nonempty
  · obtain ⟨G,hG⟩ := hg
    simp_rw [d.outsideMass_prob _ hG]
    exact (cell_second_moment w B T M κ hw hW hT hκ hk hdom Gᶜ).trans
      (add_le_add (d.complement_le_sumCells _ hf hG) le_rfl)
  · simp only [d.outsideMass_zero _ hg,zero_pow (by norm_num : 2≠0),mul_zero,Finset.sum_const_zero,add_zero]
    exact d.sumCells_nonneg _ hf r

lemma integrable_outsideMass_square (hn : 2≤Fintype.card P) (p : P → ℝ) :
    Integrable (fun r => (d.outsideMass p r)^2) := by
  simp only [d.outsideMass_square]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (d.integrable_outside_product hn x y).const_mul _

lemma integral_outsideMass (hn : 2≤Fintype.card P) (p : P → ℝ) :
    (∫ r, d.outsideMass p r)=∑ x, p x*d.potential x := by
  simp only [outsideMass]
  rw [integral_finsetSum _ (fun x _ => (d.integrable_outsideIndicator hn x).const_mul _)]
  simp only [integral_const_mul,potential]

/-- The integrable complement second moment estimate. All singleton terms
are charged to the finite potential, not integrated as constant errors. -/
theorem integrated_outside_square (hn : 2≤Fintype.card P)
    (w : I → ℝ) (B : I → Finset P) (T M κ : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)≤1) (hT : 1≤T) (hκ : 0≤κ)
    (hB : ∀ i, 2≤(B i).card) (hk : ∀ i, 2/((B i).card:ℝ)≤κ)
    (hdom : ∀ x, (∑ i, w i*prob (B i) x)≤M*prob Finset.univ x) :
    (∑ i, w i*(∫ r, (d.outsideMass (prob (B i)) r)^2)) ≤
      2*weightedIntegral d.mass (varianceCell w B T) +
      4*weightedIntegral d.mass (pairCell Finset.univ) +
      κ*M*(∑ x, prob Finset.univ x*d.potential x) := by
  let f := fun C => 2*varianceCell w B T C+4*pairCell Finset.univ C
  have hf : ∀ C, C.card≤1 → f C=0 := by
    intro C hC
    simp [f,varianceCell_singleton w B T hT hB C hC,singleton_pairCell Finset.univ C hC]
  have hi₁ : Integrable (fun r => ∑ i, w i*(d.outsideMass (prob (B i)) r)^2) :=
    integrable_finsetSum _ (fun i _ => (d.integrable_outsideMass_square hn _).const_mul _)
  have hi₂ : Integrable (fun r => d.sumCells f r) := d.integrable_sumCells hn f hf
  have hi₃ : Integrable (fun r => κ*M*d.outsideMass (prob Finset.univ) r) :=
    (integrable_finsetSum _ (fun x _ => (d.integrable_outsideIndicator hn x).const_mul _)).const_mul _
  have hh := integral_mono hi₁ (hi₂.add hi₃) (d.outside_square_bound w B T M κ hw hW hT hκ hk hdom)
  simp only [Pi.add_apply] at hh
  rw [integral_finsetSum _ (fun i _ => (d.integrable_outsideMass_square hn _).const_mul _),
    integral_add hi₂ hi₃,integral_const_mul,d.integral_outsideMass hn _,d.integral_sumCells hn f hf] at hh
  try simp only [integral_const_mul] at hh
  have he : (∑ C, d.mass C*f C)=
      2*weightedIntegral d.mass (varianceCell w B T)+4*weightedIntegral d.mass (pairCell Finset.univ) := by
    simp only [weightedIntegral,f,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl; intro C _; ring
    · apply Finset.sum_congr rfl; intro C _; ring
  rwa [he] at hh

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.MinKernel
open scoped BigOperators
variable {P : Type u8} [Fintype P]

/-- A fiber whose potential is a constant plus nonnegative overlap and a
small signed grid error has a large iid minimum. This preserves self-pairs
in the sampling, exactly as in the unbounded-scale argument. -/
lemma energy_lower (p S L E : P → ℝ) (c : ℝ)
    (hp : ∀ x, 0≤p x) (hsum : (∑ x, p x)=1)
    (hL : ∀ x, 0≤L x)
    (hS : ∀ x, p x≠0 → S x=c+L x-E x) :
    (∑ x, p x*S x)-(∑ x, p x*L x)-(∑ x, p x*|E x|)≤energy p S S := by
  have hpair (x y : P) :
      p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2) ≤
        p x*p y*min (S x) (S y) := by
    by_cases hx : p x=0
    · simp [hx]
    by_cases hy : p y=0
    · simp [hy]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp x) (hp y))
    have hxS := hS x hx
    have hyS := hS y hy
    apply le_min <;> linarith [hL x,hL y,le_abs_self (E x),le_abs_self (E y),neg_abs_le (E x),neg_abs_le (E y)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hpair x y))
  change _≤energy p S S at hh
  have he : (∑ x, ∑ y, p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2))=
      (∑ x, p x*S x)-(∑ x, p x*L x)-(∑ x, p x*|E x|) := by
    have hform (x y : P) : p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2)=
        (p x*S x)*p y/2+p x*(p y*S y)/2-
        ((p x*L x)*p y/2+p x*(p y*L y)/2+(p x*|E x|)*p y/2+p x*(p y*|E y|)/2) := by ring
    simp_rw [hform,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
      ← Finset.mul_sum,← Finset.sum_mul,hsum,mul_one,one_mul]
    ring
  rwa [he] at hh
end WeakPinned.MinKernel

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory Variance
open scoped BigOperators
variable {P : Type u9} {I : Type u10} [Fintype P] [DecidableEq P] [Fintype I]

lemma min_upper_family (d d' : Depth P) (hn : 2≤Fintype.card P)
    (w : I → ℝ) (B : I → Finset P) (T M κ : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)≤1) (hT : 1≤T) (hκ : 0≤κ)
    (hB : ∀ i, 2≤(B i).card) (hk : ∀ i, 2/((B i).card:ℝ)≤κ)
    (hdom : ∀ x, (∑ i, w i*prob (B i) x)≤M*prob Finset.univ x) :
    (∑ i, w i*MinKernel.energy (prob (B i)) (d.potential+d'.potential) (d.potential+d'.potential)) ≤
      4*(weightedIntegral d.mass (varianceCell w B T)+weightedIntegral d'.mass (varianceCell w B T))+
      8*(weightedIntegral d.mass (pairCell Finset.univ)+weightedIntegral d'.mass (pairCell Finset.univ))+
      2*κ*M*(∑ x, prob Finset.univ x*(d.potential x+d'.potential x)) := by
  have hm (i) := d.iid_min_two_potentials d' hn (prob (B i))
    (fun x => by unfold prob; split_ifs <;> positivity)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hm i) (hw i))
  change (∑ i, w i*MinKernel.energy (prob (B i)) (d.potential+d'.potential) (d.potential+d'.potential))≤_ at hsum
  have h₁ := d.integrated_outside_square hn w B T M κ hw hW hT hκ hB hk hdom
  have h₂ := d'.integrated_outside_square hn w B T M κ hw hW hT hκ hB hk hdom
  have hr : (∑ i, w i*(2*((∫ r, (d.outsideMass (prob (B i)) r)^2)+
      (∫ r, (d'.outsideMass (prob (B i)) r)^2))))=
      2*((∑ i, w i*(∫ r, (d.outsideMass (prob (B i)) r)^2))+
      (∑ i, w i*(∫ r, (d'.outsideMass (prob (B i)) r)^2))) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hr] at hsum
  simp only [mul_add,Finset.sum_add_distrib]
  linarith

lemma local_potential_fiber_bound (d d' : Depth P) (hn : 2≤Fintype.card P)
    (w : I → ℝ) (B : I → Finset P) (src : I → P) (t : I → ℝ) (T M κ : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)≤1) (hT : 1≤T) (hκ : 0≤κ)
    (hB : ∀ i, 2≤(B i).card) (hk : ∀ i, 2/((B i).card:ℝ)≤κ)
    (hsrc : ∀ i, src i∉B i)
    (hdom : ∀ x, (∑ i, w i*prob (B i) x)≤M*prob Finset.univ x) :
    (∑ i, w i*∑ y, prob (B i) y*(d.potential y+d'.potential y)) ≤
      4*(weightedIntegral d.mass (varianceCell w B T)+weightedIntegral d'.mass (varianceCell w B T))+
      8*(weightedIntegral d.mass (pairCell Finset.univ)+weightedIntegral d'.mass (pairCell Finset.univ))+
      2*κ*M*(∑ x, prob Finset.univ x*(d.potential x+d'.potential x))+
      (∑ i, w i*∑ y, prob (B i) y*(weightedOverlap d.mass (src i) y+weightedOverlap d'.mass (src i) y))+
      (∑ i, w i*∑ y, prob (B i) y*|d.value (src i) y+d'.value (src i) y-t i|) := by
  have hp (i : I) (y : P) : 0≤prob (B i) y := by unfold prob; split_ifs <;> positivity
  have hL (dd : Depth P) (x y : P) : 0≤weightedOverlap dd.mass x y := by
    apply Finset.sum_nonneg; intro C _
    exact mul_nonneg (dd.mass_nonneg C) (by dsimp; split_ifs <;> norm_num)
  have hs (i : I) (y : P) (hy : prob (B i) y≠0) : y∈B i := by
    by_contra hh; exact hy (by simp [prob,hh])
  have hv (dd : Depth P) (i : I) (y : P) (hy : prob (B i) y≠0) :
      weightedOverlap dd.mass (src i) y=dd.overlapLength (src i) y (fun he => hsrc i (he ▸ hs i y hy)) :=
    dd.mass_overlap hn _ _ _
  have he (i : I) := MinKernel.energy_lower (prob (B i))
    (d.potential+d'.potential)
    (fun y => weightedOverlap d.mass (src i) y+weightedOverlap d'.mass (src i) y)
    (fun y => d.value (src i) y+d'.value (src i) y-t i)
    (d.M+d'.M-d.potential (src i)-d'.potential (src i)-t i)
    (hp i) (sum_prob (B i) (Finset.card_pos.mp (by have := hB i; omega)))
    (fun y => add_nonneg (hL d _ _) (hL d' _ _)) (by
      intro y hy
      have hxy : src i≠y := fun h => hsrc i (h ▸ hs i y hy)
      have hx := d.depth_identity hn (src i) y hxy
      have hx' := d'.depth_identity hn (src i) y hxy
      rw [hv d i y hy,hv d' i y hy]
      simp only [Pi.add_apply]
      linarith)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (he i) (hw i))
  have hu := min_upper_family d d' hn w B T M κ hw hW hT hκ hB hk hdom
  simp only [Pi.add_apply,mul_sub,Finset.sum_sub_distrib] at hh
  linarith

end WeakPinned.Hierarchy.Depth
noncomputable section

end
end
end
end
end
end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/GlobalPotentials.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/GlobalPotentials.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: extract general results, excluding graph applications.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15 u16

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section

namespace WeakPinned.Global
open Hierarchy MeasureTheory Variance
open scoped BigOperators
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable {K : Type u2} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

def placeUnion : Finset (NumberField.FinitePlace K)  := by
  classical
  exact badPlaces Z₁ h₁ ∪ badPlaces Z₂ h₂

def average (f : Depth P → Depth P → ℝ) : ℝ :=
  (∑ v : NumberField.InfinitePlace K, Arithmetic.archWeight v *
    ∫ ω, f (arch Z₁ v ω) (arch Z₂ v ω) ∂Grid.fullLaw) +
  (Module.finrank ℚ K : ℝ)⁻¹ * ∑ v ∈ placeUnion Z₁ Z₂ h₁ h₂,
    f (finite Z₁ h₁ v) (finite Z₂ h₂ v)

def AverageIntegrable (f : Depth P → Depth P → ℝ) : Prop :=
  ∀ v : NumberField.InfinitePlace K,
    Integrable (fun ω => f (arch Z₁ v ω) (arch Z₂ v ω)) Grid.fullLaw

lemma average_mono {f g : Depth P → Depth P → ℝ}
    (hi : AverageIntegrable Z₁ Z₂ f) (hj : AverageIntegrable Z₁ Z₂ g)
    (hfg : ∀ d d', f d d'≤g d d') :
    average Z₁ Z₂ h₁ h₂ f≤average Z₁ Z₂ h₁ h₂ g  := by
  classical
  apply add_le_add
  · apply Finset.sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_left (integral_mono (hi v) (hj v) (fun ω => hfg _ _))
      (Arithmetic.archWeight_nonneg v)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum (fun v _ => hfg _ _)

lemma average_add {f g : Depth P → Depth P → ℝ}
    (hi : AverageIntegrable Z₁ Z₂ f) (hj : AverageIntegrable Z₁ Z₂ g) :
    average Z₁ Z₂ h₁ h₂ (fun d d' => f d d'+g d d')=
      average Z₁ Z₂ h₁ h₂ f+average Z₁ Z₂ h₁ h₂ g  := by
  classical
  unfold average
  simp only [integral_add (hi _) (hj _),mul_add,Finset.sum_add_distrib]
  ring

lemma average_mul (f : Depth P → Depth P → ℝ) (c : ℝ) :
    average Z₁ Z₂ h₁ h₂ (fun d d' => c*f d d')=c*average Z₁ Z₂ h₁ h₂ f  := by
  classical
  unfold average
  simp only [integral_const_mul,Finset.mul_sum,mul_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro v _ <;> ring

lemma average_sum {J : Type u3} [Fintype J] (f : J → Depth P → Depth P → ℝ)
    (hi : ∀ j, AverageIntegrable Z₁ Z₂ (f j)) :
    average Z₁ Z₂ h₁ h₂ (fun d d' => ∑ j, f j d d')=
      ∑ j, average Z₁ Z₂ h₁ h₂ (f j)  := by
  classical
  unfold average
  simp_rw [integral_finsetSum _ (fun j _ => hi j _),Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=placeUnion Z₁ Z₂ h₁ h₂)]
  simp only [Finset.sum_add_distrib]

lemma average_potential_left (hn : 2≤Fintype.card P) (x : P) :
    average Z₁ Z₂ h₁ h₂ (fun d _ => d.potential x)=S Z₁ h₁ x  := by
  classical
  unfold average S
  congr 2
  exact sum_finite_potential h₁ hn _ Finset.subset_union_left x

lemma average_potential_right (hn : 2≤Fintype.card P) (x : P) :
    average Z₁ Z₂ h₁ h₂ (fun _ d' => d'.potential x)=S Z₂ h₂ x  := by
  classical
  unfold average S
  congr 2
  exact sum_finite_potential h₂ hn _ Finset.subset_union_right x

lemma average_mass_left (hn : 2≤Fintype.card P) (C : Finset P) :
    average Z₁ Z₂ h₁ h₂ (fun d _ => d.mass C)=cellMass Z₁ h₁ C  := by
  classical
  unfold average cellMass
  congr 2
  exact sum_finite_mass h₁ hn _ Finset.subset_union_left C

lemma average_mass_right (hn : 2≤Fintype.card P) (C : Finset P) :
    average Z₁ Z₂ h₁ h₂ (fun _ d' => d'.mass C)=cellMass Z₂ h₂ C  := by
  classical
  unfold average cellMass
  congr 2
  exact sum_finite_mass h₂ hn _ Finset.subset_union_right C

omit [NumberField K] in
include h₁ in
lemma integrable_potential_left (hn : 2≤Fintype.card P) (x : P) :
    AverageIntegrable Z₁ Z₂ (fun d _ => d.potential x) :=
  fun v => Depth.integrable_potential_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn x

omit [NumberField K] in
include h₂ in
lemma integrable_potential_right (hn : 2≤Fintype.card P) (x : P) :
    AverageIntegrable Z₁ Z₂ (fun _ d' => d'.potential x) :=
  fun v => Depth.integrable_potential_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn x

omit [NumberField K] in
include h₁ in
lemma integrable_mass_left (hn : 2≤Fintype.card P) (C : Finset P) :
    AverageIntegrable Z₁ Z₂ (fun d _ => d.mass C) :=
  fun v => Depth.integrable_mass_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn C

omit [NumberField K] in
include h₂ in
lemma integrable_mass_right (hn : 2≤Fintype.card P) (C : Finset P) :
    AverageIntegrable Z₁ Z₂ (fun _ d' => d'.mass C) :=
  fun v => Depth.integrable_mass_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn C

end WeakPinned.Global

namespace WeakPinned.Global
open Hierarchy MeasureTheory Variance
open scoped BigOperators
variable {P : Type u4} [Fintype P] [DecidableEq P]
variable {K : Type u5} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

omit Z₁ Z₂ h₁ h₂ in
def potentialEval (p : P → ℝ) (d d' : Depth P) : ℝ := ∑ y, p y*(d.potential y+d'.potential y)
omit Z₁ Z₂ h₁ h₂ in
def massEval (q : Finset P → ℝ) (d d' : Depth P) : ℝ :=
  weightedIntegral d.mass q+weightedIntegral d'.mass q

omit [NumberField K] in
include h₁ h₂ in
lemma integrable_potentialEval (hn : 2≤Fintype.card P) (p : P → ℝ) :
    AverageIntegrable Z₁ Z₂ (potentialEval p) := by
  intro v
  exact integrable_finsetSum (s:=Finset.univ) (fun y _ =>
    ((integrable_potential_left Z₁ Z₂ h₁ hn y v).add
      (integrable_potential_right Z₁ Z₂ h₂ hn y v)).const_mul (p y))

omit [NumberField K] in
include h₁ h₂ in
lemma integrable_massEval (hn : 2≤Fintype.card P) (q : Finset P → ℝ) :
    AverageIntegrable Z₁ Z₂ (massEval q) := by
  intro v
  exact (integrable_finsetSum (s:=Finset.univ) (fun C _ =>
      (integrable_mass_left Z₁ Z₂ h₁ hn C v).mul_const (q C))).add
    (integrable_finsetSum (s:=Finset.univ) (fun C _ =>
      (integrable_mass_right Z₁ Z₂ h₂ hn C v).mul_const (q C)))

lemma average_potentialEval (hn : 2≤Fintype.card P) (p : P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (potentialEval p)=∑ y, p y*totalPotential Z₁ Z₂ h₁ h₂ y := by
  unfold potentialEval
  rw [average_sum Z₁ Z₂ h₁ h₂ _ (fun y v =>
    ((integrable_potential_left Z₁ Z₂ h₁ hn y v).add
      (integrable_potential_right Z₁ Z₂ h₂ hn y v)).const_mul (p y))]
  apply Finset.sum_congr rfl
  intro y _
  rw [average_mul,average_add Z₁ Z₂ h₁ h₂
    (integrable_potential_left Z₁ Z₂ h₁ hn y) (integrable_potential_right Z₁ Z₂ h₂ hn y),
    average_potential_left Z₁ Z₂ h₁ h₂ hn,average_potential_right Z₁ Z₂ h₁ h₂ hn]
  rfl

lemma average_massEval (hn : 2≤Fintype.card P) (q : Finset P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (massEval q)=weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) q := by
  have he : massEval q=(fun d d' => ∑ C, q C*(d.mass C+d'.mass C)) := by
    funext d d'
    simp only [massEval,weightedIntegral,mul_add,Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro C _ <;> ring
  rw [he,average_sum Z₁ Z₂ h₁ h₂ _ (fun C v =>
    ((integrable_mass_left Z₁ Z₂ h₁ hn C v).add
      (integrable_mass_right Z₁ Z₂ h₂ hn C v)).const_mul (q C))]
  apply Finset.sum_congr rfl
  intro C _
  rw [average_mul,average_add Z₁ Z₂ h₁ h₂
    (integrable_mass_left Z₁ Z₂ h₁ hn C) (integrable_mass_right Z₁ Z₂ h₂ hn C),
    average_mass_left Z₁ Z₂ h₁ h₂ hn,average_mass_right Z₁ Z₂ h₁ h₂ hn]
  simp only [totalMass]; ring

omit Z₁ Z₂ h₁ h₂ in
lemma massEval_edge {I : Type u6} [Fintype I] (w : I → ℝ) (p : I → P → ℝ) (x : I → P)
    (d d' : Depth P) :
    massEval (SmallFiber.edgeCell w p x) d d'=
      ∑ i, w i*∑ y, p i y*(weightedOverlap d.mass (x i) y+weightedOverlap d'.mass (x i) y) := by
  have he (m : Finset P → ℝ) : weightedIntegral m (SmallFiber.edgeCell w p x)=
      ∑ i, w i*∑ y, p i y*weightedOverlap m (x i) y := by
    unfold SmallFiber.edgeCell
    rw [weighted_pair]
    unfold SmallFiber.edgeLaw
    simp only [Finset.sum_mul]
    calc
      _ = ∑ a, ∑ i, ∑ y, (if x i=a then w i*p i y else 0)*weightedOverlap m a y := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ y, (if x i=a then w i*p i y else 0)*weightedOverlap m a y := Finset.sum_comm
      _ = _ := by
        simp only [ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
        simp [Finset.mul_sum,mul_assoc]
  -- commute the source sum after inserting the indicator
  simp only [massEval,he,mul_add,Finset.sum_add_distrib]
end WeakPinned.Global

namespace WeakPinned.Global
open Hierarchy MeasureTheory Variance
open scoped BigOperators
variable {P : Type u7} {I : Type u8} [Fintype P] [DecidableEq P] [Fintype I]
variable {K : Type u9} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

omit Z₁ Z₂ h₁ h₂ in
lemma potentialEval_mixture (w : I → ℝ) (p : I → P → ℝ) (d d' : Depth P) :
    potentialEval (fun y => ∑ i, w i*p i y) d d'=∑ i, w i*∑ y, p i y*(d.potential y+d'.potential y) := by
  simp only [potentialEval,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

lemma average_sub {f g : Depth P → Depth P → ℝ}
    (hi : AverageIntegrable Z₁ Z₂ f) (hj : AverageIntegrable Z₁ Z₂ g) :
    average Z₁ Z₂ h₁ h₂ (fun d d' => f d d'-g d d')=
      average Z₁ Z₂ h₁ h₂ f-average Z₁ Z₂ h₁ h₂ g := by
  classical
  unfold average
  simp only [integral_sub (hi _) (hj _),mul_sub,Finset.sum_sub_distrib]
  ring

/-- The first-moment raw-depth error is archimedean only. Its global constant
is independent of the degree and all coordinates. -/
lemma arithmetic_potential_fiber_bound (hn : 2≤Fintype.card P)
    (w : I → ℝ) (B : I → Finset P) (src : I → P) (t : I → K) (T M κ : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)=1) (hT : 1≤T) (hκ : 0≤κ)
    (hB : ∀ i, 2≤(B i).card) (hk : ∀ i, 2/((B i).card:ℝ)≤κ)
    (hsrc : ∀ i, src i∉B i)
    (hdom : ∀ x, (∑ i, w i*prob (B i) x)≤M*prob Finset.univ x)
    (ht : ∀ i y, y∈B i → (Z₁ (src i)-Z₁ y)*(Z₂ (src i)-Z₂ y)=t i) :
    (∑ y, (∑ i, w i*prob (B i) y)*totalPotential Z₁ Z₂ h₁ h₂ y) ≤
      4*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (varianceCell w B T)+
      8*overlapScale Z₁ Z₂ h₁ h₂+
      2*κ*M*potentialScale Z₁ Z₂ h₁ h₂+
      weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (SmallFiber.edgeCell w (fun i => prob (B i)) src)+16 := by
  classical
  let p : I → P → ℝ := fun i => prob (B i)
  let r : P → ℝ := fun y => ∑ i, w i*p i y
  let q := SmallFiber.edgeCell w p src
  let vcell := varianceCell w B T
  let pc := pairCell (Finset.univ : Finset P)
  let unif := prob (Finset.univ : Finset P)
  let R : Depth P → Depth P → ℝ := fun d d' =>
    4*massEval vcell d d'+8*massEval pc d d'+2*κ*M*potentialEval unif d d'+massEval q d d'
  let f : Depth P → Depth P → ℝ := fun d d' => potentialEval r d d'-R d d'
  have hp (i y) : 0≤p i y := by dsimp [p,prob]; split_ifs <;> positivity
  have hp1 (i) : ∑ y, p i y=1 := sum_prob (B i) (Finset.card_pos.mp (by have := hB i; omega))
  have hx (i) : p i (src i)=0 := by simp [p,prob,hsrc i]
  have ht' (i y) (hy : p i y≠0) : (Z₁ (src i)-Z₁ y)*(Z₂ (src i)-Z₂ y)=t i := by
    apply ht i y
    by_contra hn'; exact hy (by simp [p,prob,hn'])
  have hL := integrable_potentialEval Z₁ Z₂ h₁ h₂ hn r
  have hV := integrable_massEval Z₁ Z₂ h₁ h₂ hn vcell
  have hP := integrable_massEval Z₁ Z₂ h₁ h₂ hn pc
  have hA := integrable_potentialEval Z₁ Z₂ h₁ h₂ hn unif
  have hQ := integrable_massEval Z₁ Z₂ h₁ h₂ hn q
  have hR : AverageIntegrable Z₁ Z₂ R := fun v =>
    ((((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ*M))).add (hQ v)
  have hf : AverageIntegrable Z₁ Z₂ f := fun v => (hL v).sub (hR v)
  have hb (d d' : Depth P) (a : I → ℝ) :
      f d d'≤∑ i, w i*∑ y, p i y*|d.value (src i) y+d'.value (src i) y-a i| := by
    have hh := d.local_potential_fiber_bound d' hn w B src a T M κ hw hW.le hT hκ hB hk hsrc hdom
    rw [← potentialEval_mixture,← massEval_edge] at hh
    change potentialEval r d d'≤R d d'+_ at hh
    exact sub_le_iff_le_add'.mpr hh
  have ha (v : NumberField.InfinitePlace K) :
      (∫ ω, f (arch Z₁ v ω) (arch Z₂ v ω) ∂Grid.fullLaw)≤16 := by
    let E : Grid.FullSample → ℝ := fun ω => ∑ i, w i*∑ y, p i y*
      |(arch Z₁ v ω).value (src i) y+(arch Z₂ v ω).value (src i) y+Real.log (v (t i))|
    have hi : Integrable E Grid.fullLaw := integrable_finsetSum (s:=Finset.univ) (fun i _ =>
      (integrable_finsetSum (s:=Finset.univ) (fun y _ =>
        ((((arch_integrable Z₁ h₁ v _ _).add (arch_integrable Z₂ h₂ v _ _)).add
          (integrable_const _)).abs.const_mul (p i y)))).const_mul (w i))
    have hu : (∫ ω, E ω ∂Grid.fullLaw)≤16 := by
      simpa only [E,sub_zero,max_eq_left (abs_nonneg (_ : ℝ)),neg_zero,zero_div,Real.exp_zero,mul_one]
        using arch_weighted_defect Z₁ Z₂ h₁ h₂ v w p src t hw hW hp hp1 hx ht' 0 (by norm_num)
    exact (integral_mono (hf v) hi (fun ω => by
      simpa only [sub_neg_eq_add] using hb (arch Z₁ v ω) (arch Z₂ v ω) (fun i => -Real.log (v (t i))))).trans hu
  have hv (v : NumberField.FinitePlace K) : f (finite Z₁ h₁ v) (finite Z₂ h₂ v)≤0 := by
    have he (i y) : p i y*|(finite Z₁ h₁ v).value (src i) y+
        (finite Z₂ h₂ v).value (src i) y-(-Real.log (v (t i)))|=0 := by
      by_cases hy : p i y=0
      · simp [hy]
      · have hxy : src i≠y := by intro hh; exact hsrc i (hh ▸ (by
          by_contra hm; exact hy (by simp [p,prob,hm])))
        have hh := Arithmetic.raw_fiber_identity v.val (Z₁ (src i)-Z₁ y) (Z₂ (src i)-Z₂ y)
          (sub_ne_zero.mpr (h₁.ne hxy)) (sub_ne_zero.mpr (h₂.ne hxy))
        rw [ht' i y hy] at hh
        change -Real.log (v (Z₁ (src i)-Z₁ y)) + -Real.log (v (Z₂ (src i)-Z₂ y)) = -Real.log (v (t i)) at hh
        simp only [finite,if_neg hxy,hh,sub_self,abs_zero,mul_zero]
    simpa only [he,Finset.sum_const_zero,mul_zero] using
      hb (finite Z₁ h₁ v) (finite Z₂ h₂ v) (fun i => -Real.log (v (t i)))
  have hg : average Z₁ Z₂ h₁ h₂ f≤16 := by
    change placeAverage (placeUnion Z₁ Z₂ h₁ h₂) _ _≤16
    have hh := placeAverage_mono (placeUnion Z₁ Z₂ h₁ h₂) ha (fun v _ => hv v)
    rwa [placeAverage_arch_const] at hh
  have hRe : average Z₁ Z₂ h₁ h₂ R =
      4*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) vcell+
      8*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) pc+
      2*κ*M*(∑ y, unif y*totalPotential Z₁ Z₂ h₁ h₂ y)+
      weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) q := by
    unfold R
    rw [average_add Z₁ Z₂ h₁ h₂ (fun v => (((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ*M))) hQ,
      average_add Z₁ Z₂ h₁ h₂ (fun v => ((hV v).const_mul 4).add ((hP v).const_mul 8)) (fun v => (hA v).const_mul (2*κ*M)),
      average_add Z₁ Z₂ h₁ h₂ (fun v => (hV v).const_mul 4) (fun v => (hP v).const_mul 8)]
    simp only [average_mul,average_massEval Z₁ Z₂ h₁ h₂ hn,average_potentialEval Z₁ Z₂ h₁ h₂ hn]
  change average Z₁ Z₂ h₁ h₂ (fun d d' => potentialEval r d d'-R d d')≤16 at hg
  rw [average_sub Z₁ Z₂ h₁ h₂ hL hR,average_potentialEval Z₁ Z₂ h₁ h₂ hn,hRe] at hg
  exact sub_le_iff_le_add'.mp hg
end WeakPinned.Global

end
end
end
end
end
end
end
end
end
end
end
end OAI

end

-- Adapted from Erdos1087/CutApproximation.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/CutApproximation.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: extract general results, excluding graph applications.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section

namespace WeakPinned.Cuts
open scoped BigOperators

def tent (δ u : ℝ) : ℝ := max 0 (min (u-δ) (1-δ-u))
lemma tent_nonneg (δ u : ℝ) : 0≤tent δ u := le_max_left _ _
lemma tent_symm (δ u : ℝ) : tent δ (1-u)=tent δ u := by
  unfold tent
  rw [show 1-u-δ=1-δ-u by ring,show 1-δ-(1-u)=u-δ by ring,min_comm]
lemma tent_zero_left {δ u : ℝ} (hu : u≤δ) : tent δ u=0 := by
  unfold tent
  exact max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hu))
lemma tent_zero_right {δ u : ℝ} (hu : 1-δ≤u) : tent δ u=0 := by
  rw [← tent_symm]
  exact tent_zero_left (by linarith)
lemma tent_le_one {δ u : ℝ} (hδ : 0≤δ) (hu : u≤1) : tent δ u≤1 := by
  exact max_le (by norm_num) ((min_le_left _ _).trans (by linarith))
lemma tent_lipschitz (δ u v : ℝ) : |tent δ u-tent δ v|≤|u-v| := by
  have hm := abs_max_sub_max_le_max (0:ℝ) (min (u-δ) (1-δ-u)) 0 (min (v-δ) (1-δ-v))
  have hn := abs_min_sub_min_le_max (u-δ) (1-δ-u) (v-δ) (1-δ-v)
  have he : 1-δ-u-(1-δ-v)=-(u-v) := by ring
  have hf : u-δ-(v-δ)=u-v := by ring
  simp only [he,hf,abs_neg,max_self] at hn
  exact hm.trans (max_le (by simp [abs_nonneg]) hn)
lemma tent_positive {δ u : ℝ} (hu : 0<tent δ u) : δ<u ∧ u<1-δ := by
  have h : 0 < min (u-δ) (1-δ-u) := (lt_max_iff.mp hu).resolve_left (lt_irrefl _)
  have := lt_min_iff.mp h
  constructor <;> linarith
lemma tent_lower {δ u : ℝ} (hu : 2*δ≤u) (hu' : u≤1-2*δ) : δ≤tent δ u := by
  exact le_max_iff.mpr (Or.inr (le_min (by linarith) (by linarith)))

def cutError (δ p a : ℝ) : ℝ := |tent δ p-tent δ a|+tent δ a*|p-a|
lemma cutError_nonneg (δ p a : ℝ) : 0≤cutError δ p a :=
  add_nonneg (abs_nonneg _) (mul_nonneg (tent_nonneg _ _) (abs_nonneg _))
lemma cutError_symm (δ p a : ℝ) : cutError δ (1-p) (1-a)=cutError δ p a := by
  simp only [cutError,tent_symm,show 1-p-(1-a)=-(p-a) by ring,abs_neg]
lemma cutError_le {δ p a : ℝ} (hδ : 0≤δ) (ha : a≤1) : cutError δ p a≤2*|p-a| := by
  have := tent_lipschitz δ p a
  have := mul_le_mul_of_nonneg_right (tent_le_one hδ ha) (abs_nonneg (p-a))
  unfold cutError
  linarith
lemma cutError_young {δ p a ε : ℝ} (hδ : 0≤δ) (ha : a≤1) (hε : 0<ε) :
    cutError δ p a≤ε+(p-a)^2/ε := by
  apply (cutError_le hδ ha).trans
  apply (mul_le_mul_iff_left₀ hε).mp
  have he : (ε+(p-a)^2/ε)*ε=ε^2+(p-a)^2 := by field_simp
  rw [he]
  nlinarith [sq_nonneg (|p-a|-ε),sq_abs (p-a)]

/-- Tiny uniform cells have nonzero balanced-cut weight only if their sampled
mass is separated from zero. The variance quadratic then pays the cut error. -/
lemma cutError_tiny {δ p a : ℝ} (hδ : 0<δ) (ha : a<δ/2) (hp : p≤1) :
    cutError δ p a≤(4/δ^2)*(p-a)^2 ∧ cutError δ p a≤(4/δ^2)*(p^2/2) := by
  have hz : tent δ a=0 := tent_zero_left (by linarith)
  rw [cutError,hz,sub_zero,abs_of_nonneg (tent_nonneg _ _),zero_mul,add_zero]
  by_cases hh : tent δ p=0
  · rw [hh]; constructor <;> positivity
  · have ht : 0<tent δ p := lt_of_le_of_ne (tent_nonneg _ _) (Ne.symm hh)
    have hpd := (tent_positive ht).1
    have ht1 := tent_le_one hδ.le hp
    have hd2 : 0<δ^2 := sq_pos_of_pos hδ
    constructor
    · apply ht1.trans
      apply (mul_le_mul_iff_left₀ hd2).mp
      have he : ((4/δ^2)*(p-a)^2)*δ^2=4*(p-a)^2 := by field_simp
      rw [he]
      nlinarith [sq_nonneg (p-a-δ/2),mul_nonneg (by linarith : 0≤p-a-δ/2) hδ.le]
    · apply ht1.trans
      apply (mul_le_mul_iff_left₀ hd2).mp
      have he : ((4/δ^2)*(p^2/2))*δ^2=2*p^2 := by field_simp; ring
      rw [he]
      nlinarith [sq_nonneg (p-δ),mul_nonneg (by linarith : 0≤p-δ) hδ.le]
end WeakPinned.Cuts

namespace WeakPinned.Variance
open scoped BigOperators
open Cuts
variable {P : Type u1} {I : Type u2} [Fintype P] [Fintype I] [DecidableEq P]

noncomputable def familyCutError (w : I → ℝ) (B : I → Finset P) (δ : ℝ) (C : Finset P) : ℝ :=
  ∑ i, w i*cutError δ (cellProb (B i) C) (cellProb Finset.univ C)

lemma familyCutError_bound (w : I → ℝ) (B : I → Finset P) (T δ ε : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)≤1) (hδ : 0<δ) (hε : 0<ε)
    (hk : ∀ i, 2/((B i).card:ℝ)≤δ) (C : Finset P)
    (hlarge : δ/2≤cellProb Finset.univ C → T<C.card)
    (hpair : δ/2≤cellProb Finset.univ C → 1≤(8/δ^2)*pairCell Finset.univ C) :
    familyCutError w B δ C≤(8*ε/δ^2)*pairCell Finset.univ C+
      (1/ε+4/δ^2)*varianceCell w B T C := by
  have hv : 0≤varianceCell w B T C := varianceCell_nonneg w B T hw C
  by_cases ha : δ/2≤cellProb Finset.univ C
  · have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (cutError_young (p:=cellProb (B i) C) hδ.le (cellProb_le_one (Finset.univ : Finset P) C) hε) (hw i))
    change familyCutError w B δ C≤_ at he
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← mul_div_assoc,← Finset.sum_div] at he
    have hvf : varianceCell w B T C=∑ i, w i*(cellProb (B i) C-cellProb Finset.univ C)^2 := by
      simp only [varianceCell,if_pos (hlarge ha)]
    rw [← hvf] at he
    have he2 : (∑ i, w i)*ε≤ε := by nlinarith
    have he3 : ε≤(8*ε/δ^2)*pairCell Finset.univ C := by
      have hh := mul_le_mul_of_nonneg_left (hpair ha) hε.le
      calc
        ε = ε*1 := by ring
        _ ≤ ε*((8/δ^2)*pairCell Finset.univ C) := hh
        _ = _ := by ring
    have hx : 0≤(4/δ^2)*varianceCell w B T C := mul_nonneg (by positivity) hv
    have hh : varianceCell w B T C/ε=(1/ε)*varianceCell w B T C := by ring
    rw [hh] at he
    nlinarith
  · have hat : cellProb Finset.univ C<δ/2 := lt_of_not_ge ha
    have hb : familyCutError w B δ C≤(4/δ^2)*varianceCell w B T C := by
      unfold familyCutError varianceCell
      split_ifs with hl
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hh := (cutError_tiny hδ hat (cellProb_le_one (B i) C)).1
        have hm := mul_le_mul_of_nonneg_left hh (hw i)
        convert hm using 1; ring
      · simp only [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        by_cases hpk : 2/((B i).card:ℝ)≤cellProb (B i) C
        · rw [if_pos hpk]
          have hh := (cutError_tiny hδ hat (cellProb_le_one (B i) C)).2
          have hm := mul_le_mul_of_nonneg_left hh (hw i)
          convert hm using 1; ring
        · rw [if_neg hpk]
          have hp : cellProb (B i) C≤δ := (le_of_lt (lt_of_not_ge hpk)).trans (hk i)
          simp only [cutError,tent_zero_left hp,tent_zero_left (show cellProb Finset.univ C≤δ by linarith),
            sub_self,abs_zero,zero_mul,add_zero,mul_zero]
          norm_num
    have hx : 0≤(8*ε/δ^2)*pairCell Finset.univ C := mul_nonneg (by positivity) (pairCell_nonneg _ _)
    have hy : 0≤(1/ε)*varianceCell w B T C := mul_nonneg (by positivity) hv
    nlinarith
end WeakPinned.Variance

namespace WeakPinned.Variance
open scoped BigOperators
variable {P : Type u3} {I : Type u4} [Fintype P] [Fintype I] [DecidableEq P]

lemma balanced_cell_size (δ : ℝ) (hδ : 0<δ) (hn : 4≤δ*(Fintype.card P:ℝ))
    (C : Finset P) (ha : δ/2≤cellProb Finset.univ C) : 2≤C.card := by
  have hn0 : (0:ℝ)<Fintype.card P := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  simp only [cellProb,Finset.univ_inter,Finset.card_univ] at ha
  have hh := (le_div_iff₀ hn0).mp ha
  exact_mod_cast (show (2:ℝ)≤C.card by nlinarith)

lemma balanced_cell_pair (δ : ℝ) (hδ : 0<δ) (hn : 4≤δ*(Fintype.card P:ℝ))
    (C : Finset P) (ha : δ/2≤cellProb Finset.univ C) :
    1≤(8/δ^2)*pairCell Finset.univ C := by
  have hpair := (uniform_pair_comparison C (balanced_cell_size δ hδ hn C ha)).1
  have han := cellProb_nonneg (Finset.univ : Finset P) C
  have hh : δ^2≤8*pairCell Finset.univ C := by nlinarith
  have he : (8/δ^2)*pairCell Finset.univ C=(8*pairCell Finset.univ C)/δ^2 := by ring
  rw [he]
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa using hh)

/-- Integrated approximation to balanced tree cuts, quantitatively, with no
selection of a realizing grid and no hidden count of occurrence multiplicities. -/
lemma weighted_cut_approximation (m : Finset P → ℝ) (hm : ∀ C, 0 ≤ m C)
    (w : I → ℝ) (B : I → Finset P) (T δ ε : ℝ)
    (hw : ∀ i, 0≤w i) (hW : (∑ i, w i)≤1) (hδ : 0<δ) (hε : 0<ε)
    (hn : 4≤δ*(Fintype.card P:ℝ)) (hT : T<δ*(Fintype.card P:ℝ)/2)
    (hk : ∀ i, 2/((B i).card:ℝ)≤δ) :
    weightedIntegral m (familyCutError w B δ)≤
      (8*ε/δ^2)*weightedIntegral m (pairCell Finset.univ)+
      (1/ε+4/δ^2)*weightedIntegral m (varianceCell w B T) := by
  have hn0 : (0:ℝ)<Fintype.card P := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  have hpoint (C : Finset P) := familyCutError_bound w B T δ ε hw hW hδ hε hk C
    (fun ha => by
      simp only [cellProb,Finset.univ_inter,Finset.card_univ] at ha
      have hh := (le_div_iff₀ hn0).mp ha
      linarith) (balanced_cell_pair δ hδ hn C)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun C _ =>
    mul_le_mul_of_nonneg_left (hpoint C) (hm C))
  change weightedIntegral m (familyCutError w B δ)≤_ at hh
  convert hh using 1
  simp only [weightedIntegral,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro C _ <;> ring

end WeakPinned.Variance

end
end
end
end
end
end
end
end
end
end
end
end OAI

end

-- Adapted from Erdos1087/TreeTransport.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/TreeTransport.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section

/- Finite tree transport by laminar-cut telescoping, without optimal-coupling selection. -/

noncomputable section
open scoped BigOperators
namespace WeakPinned.Cuts
variable {P : Type u1} [Fintype P] [DecidableEq P]

def Laminar (s : Finset (Finset P)) : Prop :=
  ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def value (s : Finset (Finset P)) (d : Finset P → ℝ) (a : ℝ) (x : P) : ℝ :=
  a + ∑ C ∈ s, if x ∈ C then d C else 0

def mass (b : P → ℝ) (C : Finset P) : ℝ := ∑ x ∈ C, b x

omit [Fintype P] in
lemma laminar_erase {s : Finset (Finset P)} (hs : Laminar s) (C : Finset P) : Laminar (s.erase C) :=
  fun _ hA _ hB => hs _ (Finset.mem_of_mem_erase hA) _ (Finset.mem_of_mem_erase hB)

omit [Fintype P] in
lemma minimal_constant {s : Finset (Finset P)} (hs : Laminar s)
    (C : Finset P) (hC : C ∈ s) (hmin : ∀ D ∈ s, C.card ≤ D.card)
    (d : Finset P → ℝ) (a : ℝ) :
    ∀ x ∈ C, value (s.erase C) d a x = a+∑ D ∈ s.erase C, if C ⊆ D then d D else 0 := by
  intro x hx
  unfold value
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  have hDs := Finset.mem_of_mem_erase hD
  have hDC : D ≠ C := (Finset.mem_erase.mp hD).1
  have hnot : ¬D ⊆ C := by
    intro hh
    exact hDC (Finset.eq_of_subset_of_card_le hh (hmin D hDs))
  by_cases hCD : C ⊆ D
  · simp [hCD,hCD hx]
  · have hd : Disjoint C D := (hs C hC D hDs).resolve_left hCD |>.resolve_left hnot
    have hxD : x ∉ D := fun hxD => Finset.disjoint_left.mp hd hx hxD
    simp [hCD,hxD]

omit [Fintype P] in
lemma value_erase {s : Finset (Finset P)} (C : Finset P) (hC : C ∈ s)
    (d : Finset P → ℝ) (a : ℝ) (x : P) :
    value s d a x = value (s.erase C) d a x + (if x ∈ C then d C else 0) := by
  unfold value
  rw [← Finset.add_sum_erase _ _ hC]
  ring

/-- Dual tree transport with completely explicit cut cost. The signed measure
    b has total mass zero. Neither nonnegativity nor coupling existence is needed. -/
lemma signed_lipschitz_bound (s : Finset (Finset P)) (hs : Laminar s)
    (b : P → ℝ) (hb : ∑ x, b x=0) (d : Finset P → ℝ) (a : ℝ)
    (g : ℝ → ℝ) (hg : ∀ u v, |g u-g v| ≤ |u-v|) :
    |∑ x, b x*g (value s d a x)| ≤ ∑ C ∈ s, |d C| * |mass b C| := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hsn : s.Nonempty
    · obtain ⟨C,hC,hmin⟩ := Finset.exists_min_image s Finset.card hsn
      let q := a+∑ D ∈ s.erase C, if C ⊆ D then d D else 0
      let Δ := g (q+d C)-g q
      have hΔ : |Δ| ≤ |d C| := by
        simpa only [Δ,add_sub_cancel_left] using hg (q+d C) q
      have he (x : P) : g (value s d a x) =
          g (value (s.erase C) d a x)+(if x ∈ C then Δ else 0) := by
        rw [value_erase C hC]
        by_cases hx : x ∈ C
        · rw [if_pos hx,if_pos hx,minimal_constant hs C hC hmin d a x hx]
          dsimp only [Δ,q]
          ring
        · simp [hx]
      have hi := ih (s.erase C) (Finset.erase_ssubset hC) (laminar_erase hs C)
      have he' : (∑ x, b x*g (value s d a x)) =
          (∑ x, b x*g (value (s.erase C) d a x))+Δ*mass b C := by
        simp_rw [he,mul_add,Finset.sum_add_distrib]
        congr 1
        simp only [mul_ite,mul_zero,mass,Finset.mul_sum]
        simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [he',← Finset.add_sum_erase _ _ hC]
      calc
        _ ≤ |∑ x, b x*g (value (s.erase C) d a x)|+|Δ*mass b C| := abs_add_le _ _
        _ ≤ (∑ D ∈ s.erase C, |d D| * |mass b D|)+|d C| * |mass b C| := by
          apply add_le_add hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hΔ (abs_nonneg _)
        _ = _ := by ring
    · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hsn
      simp only [hs0,value,Finset.sum_empty,add_zero,← Finset.sum_mul,hb,zero_mul,abs_zero,le_refl]

def ind (C : Finset P) (x : P) : ℝ := if x ∈ C then 1 else 0

def distance (s : Finset (Finset P)) (l : Finset P → ℝ) (x y : P) : ℝ :=
  ∑ C ∈ s, l C*|ind C x-ind C y|

def rootDistance (s : Finset (Finset P)) (l : Finset P → ℝ) (y : P) : ℝ :=
  ∑ C ∈ s, l C*ind C y

def coeff (l : Finset P → ℝ) (y : P) (C : Finset P) : ℝ :=
  if y ∈ C then -l C else l C

def cost (s : Finset (Finset P)) (l : Finset P → ℝ) (p q : P → ℝ) : ℝ :=
  ∑ C ∈ s, l C*|mass p C-mass q C|

omit [Fintype P] in
lemma distance_symm (s : Finset (Finset P)) (l : Finset P → ℝ) (x y : P) :
    distance s l x y=distance s l y x := by
  simp only [distance,abs_sub_comm]

omit [Fintype P] in
lemma distance_nonneg (s : Finset (Finset P)) (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C)
    (x y : P) : 0 ≤ distance s l x y :=
  Finset.sum_nonneg (fun C hC => mul_nonneg (hl C hC) (abs_nonneg _))

omit [Fintype P] in
lemma distance_as_value (s : Finset (Finset P)) (l : Finset P → ℝ) (x y : P) :
    distance s l x y=value s (coeff l y) (rootDistance s l y) x := by
  simp only [distance,value,rootDistance,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [ind,coeff,hx,hy]

omit [Fintype P] in
lemma abs_coeff (l : Finset P → ℝ) (y : P) (C : Finset P) (hC : 0 ≤ l C) :
    |coeff l y C|=l C := by
  unfold coeff
  split_ifs <;> simp [abs_of_nonneg hC]

lemma function_transfer (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C) (p q : P → ℝ)
    (hpq : ∑ x, p x=∑ x, q x) (y : P) (g : ℝ → ℝ)
    (hg : ∀ u v, |g u-g v| ≤ |u-v|) :
    |(∑ x, p x*g (distance s l x y))-(∑ x, q x*g (distance s l x y))| ≤ cost s l p q := by
  have hb : (∑ x, (p x-q x))=0 := by rw [Finset.sum_sub_distrib,hpq,sub_self]
  have hh := signed_lipschitz_bound s hs (fun x => p x-q x) hb (coeff l y) (rootDistance s l y) g hg
  simp only [← distance_as_value,sub_mul,Finset.sum_sub_distrib,mass] at hh
  simp only [cost,mass]
  convert hh using 1
  exact Finset.sum_congr rfl (fun C hC => by rw [abs_coeff l y C (hl C hC)])

lemma first_fluctuation_transfer (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C) (p q : P → ℝ)
    (hpq : ∑ x, p x=∑ x, q x) (x' y : P) :
    |(∑ x, p x*|distance s l x y-distance s l x' y|)-
      (∑ x, q x*|distance s l x y-distance s l x' y|)| ≤ cost s l p q := by
  apply function_transfer s hs l hl p q hpq y (fun u => |u-distance s l x' y|)
  intro u v
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u-distance s l x' y) (v-distance s l x' y)

omit [Fintype P] in
lemma value_sub (s : Finset (Finset P)) (d e : Finset P → ℝ) (a b : ℝ) (x : P) :
    value s d a x-value s e b x=value s (fun C => d C-e C) (a-b) x := by
  simp only [value]
  have he : (∑ C ∈ s, if x ∈ C then d C-e C else 0) =
      (∑ C ∈ s, if x ∈ C then d C else 0)-(∑ C ∈ s, if x ∈ C then e C else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun C _ => by split_ifs <;> ring)
  rw [he]
  ring

lemma last_fluctuation_transfer (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C) (p q : P → ℝ)
    (hpq : ∑ x, p x=∑ x, q x) (x x' : P) :
    |(∑ y, p y*|distance s l x y-distance s l x' y|)-
      (∑ y, q y*|distance s l x y-distance s l x' y|)| ≤ 2*cost s l p q := by
  have hb : (∑ y, (p y-q y))=0 := by rw [Finset.sum_sub_distrib,hpq,sub_self]
  have hh := signed_lipschitz_bound s hs (fun y => p y-q y) hb
    (fun C => coeff l x C-coeff l x' C) (rootDistance s l x-rootDistance s l x') abs abs_abs_sub_abs_le_abs_sub
  have he (y : P) : value s (fun C => coeff l x C-coeff l x' C) (rootDistance s l x-rootDistance s l x') y =
      distance s l x y-distance s l x' y := by
    rw [← value_sub,← distance_as_value,← distance_as_value,distance_symm s l y x,distance_symm s l y x']
  simp only [he,sub_mul,Finset.sum_sub_distrib,mass] at hh
  refine hh.trans ?_
  simp only [cost,mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C hC
  have hc : |coeff l x C-coeff l x' C| ≤ 2*l C := by
    calc
      _ ≤ |coeff l x C|+|coeff l x' C| := abs_sub _ _
      _ = _ := by rw [abs_coeff l x C (hl C hC),abs_coeff l x' C (hl C hC)]; ring
  calc
    _ ≤ (2*l C)*|∑ y ∈ C, p y-∑ y ∈ C, q y| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ = _ := by ring

omit [Fintype P] [DecidableEq P] in
lemma mass_nonneg (p : P → ℝ) (hp : ∀ x, 0 ≤ p x) (C : Finset P) : 0 ≤ mass p C :=
  Finset.sum_nonneg (fun x _ => hp x)

lemma expected_cut (p : P → ℝ) (hp : ∑ x, p x=1) (C : Finset P) (y : P) :
    (∑ x, p x*|ind C x-ind C y|) = if y ∈ C then 1-mass p C else mass p C := by
  by_cases hy : y ∈ C
  · have he (x : P) : p x*|ind C x-ind C y|=p x-(if x ∈ C then p x else 0) := by
      by_cases hx : x ∈ C <;> simp [ind,hx,hy]
    simp_rw [he]
    simp only [Finset.sum_sub_distrib,hp,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,if_pos hy,mass]
  · have he (x : P) : p x*|ind C x-ind C y|=if x ∈ C then p x else 0 := by
      by_cases hx : x ∈ C <;> simp [ind,hx,hy]
    simp_rw [he]
    simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,if_neg hy,mass]

lemma expected_distance_ge (s : Finset (Finset P)) (l : Finset P → ℝ)
    (hl : ∀ C ∈ s, 0 ≤ l C) (p : P → ℝ) (hp : ∑ x, p x=1) (η : ℝ)
    (hbal : ∀ C ∈ s, 0 < l C → η ≤ mass p C ∧ η ≤ 1-mass p C) (y : P) :
    η*(∑ C ∈ s, l C) ≤ ∑ x, p x*distance s l x y := by
  simp only [distance,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro C hC
  have he : (∑ x, p x*(l C*|ind C x-ind C y|)) =
      l C*(∑ x, p x*|ind C x-ind C y|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [he,expected_cut p hp]
  by_cases hpos : 0 < l C
  · rcases hbal C hC hpos with ⟨h1,h2⟩
    have hh : η ≤ if y ∈ C then 1-mass p C else mass p C := by split_ifs <;> assumption
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (hl C hC)
  · have hz : l C=0 := le_antisymm (le_of_not_gt hpos) (hl C hC)
    simp [hz]

omit [Fintype P] in
lemma exists_zero_cell (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C)
    (hn : (s.filter (fun C => 0 < l C)).Nonempty) :
    ∃ C ∈ s, 0 < l C ∧ ∀ x ∈ C, ∀ y ∈ C, distance s l x y=0 := by
  obtain ⟨C,hC,hmin⟩ := Finset.exists_min_image (s.filter (fun C => 0 < l C)) Finset.card hn
  rcases Finset.mem_filter.mp hC with ⟨hCs,hCl⟩
  refine ⟨C,hCs,hCl,?_⟩
  intro x hx y hy
  unfold distance
  apply Finset.sum_eq_zero
  intro D hD
  by_cases hd : 0 < l D
  · have hcD : C.card ≤ D.card := hmin D (Finset.mem_filter.mpr ⟨hD,hd⟩)
    rcases hs C hCs D hD with hCD | hDC | hdis
    · simp [ind,hCD hx,hCD hy]
    · have he : C=D := (Finset.eq_of_subset_of_card_le hDC hcD).symm
      simp [ind,← he,hx,hy]
    · have hxD : x ∉ D := fun h => Finset.disjoint_left.mp hdis hx h
      have hyD : y ∉ D := fun h => Finset.disjoint_left.mp hdis hy h
      simp [ind,hxD,hyD]
  · have hz : l D=0 := le_antisymm (le_of_not_gt hd) (hl D hD)
    simp [hz]

/-- A minimal positive cut collapses a set of mass at least η to a single
    pseudometric point. This gives a direct fluctuation bound without
    constructing a tree graph. -/
lemma fluctuation_lower (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C) (p : P → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x=1) (η : ℝ) (hη : 0 ≤ η)
    (hbal : ∀ C ∈ s, 0 < l C → η ≤ mass p C ∧ η ≤ 1-mass p C) :
    η^3*(∑ C ∈ s, l C) ≤
      ∑ y, p y*∑ x', p x'*∑ x, p x*|distance s l x y-distance s l x' y| := by
  let L := ∑ C ∈ s, l C
  have hL : 0 ≤ L := Finset.sum_nonneg hl
  have hf0 (y x' : P) : 0 ≤ ∑ x, p x*|distance s l x y-distance s l x' y| :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hp0 x) (abs_nonneg _))
  by_cases hn : (s.filter (fun C => 0 < l C)).Nonempty
  · obtain ⟨C,hC,hCl,hzero⟩ := exists_zero_cell s hs l hl hn
    have hm : η ≤ mass p C := (hbal C hC hCl).1
    have hc0 := mass_nonneg p hp0 C
    have hy (y : P) (hy : y ∈ C) : mass p C*(η*L) ≤
        ∑ x', p x'*∑ x, p x*|distance s l x y-distance s l x' y| := by
      calc
        _ = ∑ x' ∈ C, p x'*(η*L) := by simp only [mass,Finset.sum_mul]
        _ ≤ ∑ x' ∈ C, p x'*∑ x, p x*|distance s l x y-distance s l x' y| := by
          apply Finset.sum_le_sum
          intro x' hx'
          apply mul_le_mul_of_nonneg_left _ (hp0 x')
          simp only [hzero x' hx' y hy,sub_zero,abs_of_nonneg (distance_nonneg s l hl _ _)]
          exact expected_distance_ge s l hl p hp η hbal y
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
          (fun x' _ _ => mul_nonneg (hp0 x') (hf0 y x'))
    calc
      _ ≤ mass p C*(mass p C*(η*L)) := by
        have hsq : η*η ≤ mass p C*mass p C := mul_le_mul hm hm hη hc0
        have hmL := mul_le_mul_of_nonneg_right hsq (mul_nonneg hη hL)
        dsimp only [L] at hmL
        nlinarith only [hmL]
      _ = ∑ y ∈ C, p y*(mass p C*(η*L)) := by simp only [mass,Finset.sum_mul]
      _ ≤ ∑ y ∈ C, p y*∑ x', p x'*∑ x, p x*|distance s l x y-distance s l x' y| :=
        Finset.sum_le_sum (fun y hyC => mul_le_mul_of_nonneg_left (hy y hyC) (hp0 y))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun y _ _ => mul_nonneg (hp0 y) (Finset.sum_nonneg (fun x' _ => mul_nonneg (hp0 x') (hf0 y x'))))
  · have hz : ∑ C ∈ s, l C=0 := by
      apply Finset.sum_eq_zero
      intro C hC
      have hnot : ¬0 < l C := fun hc => hn ⟨C,Finset.mem_filter.mpr ⟨hC,hc⟩⟩
      exact le_antisymm (le_of_not_gt hnot) (hl C hC)
    rw [hz,mul_zero]
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (hp0 y)
      (Finset.sum_nonneg (fun x' _ => mul_nonneg (hp0 x') (hf0 y x'))))

omit [Fintype P] [DecidableEq P] in
lemma cost_symm (s : Finset (Finset P)) (l : Finset P → ℝ) (p q : P → ℝ) :
    cost s l p q=cost s l q p := by simp only [cost,abs_sub_comm]

def fluctuation (s : Finset (Finset P)) (l : Finset P → ℝ) (x x' y : P) : ℝ :=
  |distance s l x y-distance s l x' y|

def doubleMean (s : Finset (Finset P)) (l : Finset P → ℝ) (p : P → ℝ) (y : P) : ℝ :=
  ∑ x', p x'*∑ x, p x*fluctuation s l x x' y

omit [Fintype P] in
lemma fluctuation_symm (s : Finset (Finset P)) (l : Finset P → ℝ) (x x' y : P) :
    fluctuation s l x x' y=fluctuation s l x' x y := abs_sub_comm _ _

lemma sum_le_add_of_abs {a b c : ℝ} (h : |a-b| ≤ c) : a ≤ b+c :=
  by have := (abs_le.mp h).2; linarith

lemma doubleMean_transfer (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C) (p q : P → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∑ x, p x=1) (hq : ∑ x, q x=1) (y : P) :
    doubleMean s l p y ≤ doubleMean s l q y+2*cost s l p q := by
  have h1 (x' : P) : (∑ x, p x*fluctuation s l x x' y) ≤
      (∑ x, q x*fluctuation s l x x' y)+cost s l p q :=
    sum_le_add_of_abs (first_fluctuation_transfer s hs l hl p q (hp.trans hq.symm) x' y)
  have h2 (x : P) : (∑ x', p x'*fluctuation s l x x' y) ≤
      (∑ x', q x'*fluctuation s l x x' y)+cost s l p q := by
    simpa only [fluctuation,abs_sub_comm] using
      sum_le_add_of_abs (first_fluctuation_transfer s hs l hl p q (hp.trans hq.symm) x y)
  calc
    _ ≤ ∑ x', p x'*((∑ x, q x*fluctuation s l x x' y)+cost s l p q) :=
      Finset.sum_le_sum (fun x' _ => mul_le_mul_of_nonneg_left (h1 x') (hp0 x'))
    _ = (∑ x, q x*∑ x', p x'*fluctuation s l x x' y)+cost s l p q := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => by ring))
    _ ≤ (∑ x, q x*((∑ x', q x'*fluctuation s l x x' y)+cost s l p q))+cost s l p q := by
      exact add_le_add (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h2 x) (hq0 x))) le_rfl
    _ = doubleMean s l q y+2*cost s l p q := by
      simp only [doubleMean,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hq,one_mul]
      rw [show (∑ x, q x*∑ x', q x'*fluctuation s l x x' y) =
          ∑ x, q x*∑ x', q x'*fluctuation s l x' x y from by simp_rw [fluctuation_symm s l _ _ y]]
      ring

lemma doubleMean_fiber (s : Finset (Finset P)) (l : Finset P → ℝ) (p : P → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x=1) (y : P) (R : ℝ) :
    doubleMean s l p y ≤ 2*∑ x, p x*|distance s l x y-R| := by
  have ht (x x' : P) : fluctuation s l x x' y ≤
      |distance s l x y-R|+|distance s l x' y-R| := by
    simpa only [fluctuation,abs_sub_comm (R : ℝ)] using abs_sub_le (distance s l x y) R (distance s l x' y)
  calc
    _ ≤ ∑ x', p x'*∑ x, p x*(|distance s l x y-R|+|distance s l x' y-R|) := by
      apply Finset.sum_le_sum
      intro x' _
      apply mul_le_mul_of_nonneg_left _ (hp0 x')
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ht x x') (hp0 x))
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]
      ring

lemma last_doubleMean_transfer (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C) (a p q : P → ℝ)
    (ha0 : ∀ x, 0 ≤ a x) (ha : ∑ x, a x=1) (hpq : ∑ x, p x=∑ x, q x) :
    (∑ y, p y*doubleMean s l a y) ≤
      (∑ y, q y*doubleMean s l a y)+2*cost s l p q := by
  have ht (x x' : P) : (∑ y, p y*fluctuation s l x x' y) ≤
      (∑ y, q y*fluctuation s l x x' y)+2*cost s l p q :=
    sum_le_add_of_abs (last_fluctuation_transfer s hs l hl p q hpq x x')
  have he (b : P → ℝ) : (∑ y, b y*doubleMean s l a y) =
      ∑ x', a x'*∑ x, a x*∑ y, b y*fluctuation s l x x' y := by
    simp only [doubleMean,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [he p,he q]
  calc
    _ ≤ ∑ x', a x'*∑ x, a x*((∑ y, q y*fluctuation s l x x' y)+2*cost s l p q) := by
      apply Finset.sum_le_sum
      intro x' _
      apply mul_le_mul_of_nonneg_left _ (ha0 x')
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ht x x') (ha0 x))
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ha,one_mul]

/-- Finite transport to independent sampling with explicit cut costs. -/

lemma iid_transfer (s : Finset (Finset P)) (hs : Laminar s)
    (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C) (a t : P → ℝ) (ρ : P → P → ℝ)
    (ha0 : ∀ x, 0 ≤ a x) (ht0 : ∀ y, 0 ≤ t y) (hρ0 : ∀ y x, 0 ≤ ρ y x)
    (ha : ∑ x, a x=1) (ht : ∑ y, t y=1) (hρ : ∀ y, ∑ x, ρ y x=1) (R : P → ℝ) :
    (∑ y, a y*doubleMean s l a y) ≤
      2*(∑ y, t y*∑ x, ρ y x*|distance s l x y-R y|)+
      2*(∑ y, t y*cost s l (ρ y) a)+2*cost s l t a := by
  have hlast := last_doubleMean_transfer s hs l hl a a t ha0 ha (ha.trans ht.symm)
  rw [cost_symm s l a t] at hlast
  have hy (y : P) : doubleMean s l a y ≤
      2*(∑ x, ρ y x*|distance s l x y-R y|)+2*cost s l (ρ y) a := by
    have h1 := doubleMean_transfer s hs l hl a (ρ y) ha0 (hρ0 y) ha (hρ y) y
    rw [cost_symm s l a (ρ y)] at h1
    exact h1.trans (add_le_add (doubleMean_fiber s l (ρ y) (hρ0 y) (hρ y) y (R y)) le_rfl)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left (hy y) (ht0 y))
  have he : (∑ y, t y*(2*(∑ x, ρ y x*|distance s l x y-R y|)+2*cost s l (ρ y) a)) =
      2*(∑ y, t y*∑ x, ρ y x*|distance s l x y-R y|)+2*(∑ y, t y*cost s l (ρ y) a) := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [he] at hsum
  linarith

end WeakPinned.Cuts

end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/CutGeometry.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/CutGeometry.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable (d : Depth P)

def allCuts : Finset (Finset P) := by
  classical
  exact Finset.univ.filter (fun C => ∃ r : ℝ, C ∈ d.cells r)

lemma mem_allCuts (C : Finset P) : C ∈ d.allCuts ↔ ∃ r : ℝ, C ∈ d.cells r := by
  classical
  simp [allCuts]

lemma cells_subset_allCuts (r : ℝ) : d.cells r ⊆ d.allCuts :=
  fun C hC => (d.mem_allCuts C).mpr ⟨r,hC⟩

lemma allCuts_laminar : Cuts.Laminar d.allCuts := by
  intro C hC B hB
  obtain ⟨r,hr⟩ := (d.mem_allCuts C).mp hC
  obtain ⟨t,ht⟩ := (d.mem_allCuts B).mp hB
  by_cases hi : Disjoint C B
  · exact Or.inr (Or.inr hi)
  · obtain ⟨x,hxC,hxB⟩ := Finset.not_disjoint_iff.mp hi
    rw [d.cell_of_mem hr hxC,d.cell_of_mem ht hxB]
    rcases le_total t r with h | h
    · exact Or.inl (d.cell_mono h x)
    · exact Or.inr (Or.inl (d.cell_mono h x))

def cutAt (f : Finset P → ℝ) (C : Finset P) (r : ℝ) : ℝ :=
  if C ∈ d.cells r then f C else 0

def cutLength (f : Finset P → ℝ) (C : Finset P) : ℝ := ∫ r, d.cutAt f C r

lemma measurable_cutAt (f : Finset P → ℝ) (C : Finset P) : Measurable (d.cutAt f C) :=
  (measurable_of_finite (fun s : Finset (Finset P) => if C ∈ s then f C else 0)).comp d.measurable_cells

lemma cutAt_bound (f : Finset P → ℝ) (C : Finset P) (r : ℝ) : ‖d.cutAt f C r‖ ≤ |f C| := by
  unfold cutAt
  split_ifs <;> simp [Real.norm_eq_abs,abs_nonneg]

lemma cutAt_vanish (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (C : Finset P) (r : ℝ) (hr : r ∉ Set.Icc (-d.radius) d.radius) :
    d.cutAt f C r=0 := by
  unfold cutAt
  split_ifs with hc
  · obtain ⟨x,rfl⟩ := (d.mem_cells r C).mp hc
    rcases not_and_or.mp hr with hlo | hhi
    · rw [d.cell_of_low (le_of_lt (lt_of_not_ge hlo)),hfu]
    · rw [d.cell_of_high (lt_of_not_ge hhi),hfs]
  · rfl

lemma integrable_cutAt (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (C : Finset P) : Integrable (d.cutAt f C) := by
  exact integrable_supported_Icc (d.measurable_cutAt f C) (d.cutAt_bound f C)
    (d.cutAt_vanish f hfu hfs C)

lemma cutLength_nonneg (f : Finset P → ℝ) (hf : ∀ C, 0 ≤ f C) (C : Finset P) :
    0 ≤ d.cutLength f C := by
  apply integral_nonneg
  intro r
  unfold cutAt
  split_ifs
  · exact hf C
  · exact le_rfl

lemma cutLength_eq_zero (f : Finset P → ℝ) (C : Finset P) (hC : f C=0) :
    d.cutLength f C=0 := by simp [cutLength,cutAt,hC]

lemma cutLength_outside (f : Finset P → ℝ) (C : Finset P) (hC : C ∉ d.allCuts) :
    d.cutLength f C=0 := by
  have hh (r : ℝ) : C ∉ d.cells r := fun hc => hC ((d.mem_allCuts C).mpr ⟨r,hc⟩)
  simp [cutLength,cutAt,hh]

lemma integral_cut_sum (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (g : Finset P → ℝ) :
    (∫ r, ∑ C ∈ d.cells r, f C*g C) = ∑ C ∈ d.allCuts, d.cutLength f C*g C := by
  have he (r : ℝ) : (∑ C ∈ d.cells r, f C*g C) =
      ∑ C ∈ d.allCuts, d.cutAt f C r*g C := by
    simp only [cutAt,ite_mul,zero_mul,← Finset.sum_filter]
    congr 1
    ext C
    simp only [Finset.mem_filter]
    exact ⟨fun hc => ⟨d.cells_subset_allCuts r hc,hc⟩,fun hc => hc.2⟩
  simp only [he]
  rw [integral_finsetSum _ (fun C _ => (d.integrable_cutAt f hfu hfs C).mul_const (g C))]
  exact Finset.sum_congr rfl (fun C _ => by rw [integral_mul_const]; rfl)

lemma symmetric_integral_cut_sum (hn : 2 ≤ Fintype.card P) (f : Finset P → ℝ)
    (hfs : ∀ C, C.card ≤ 1 → f C=0) (hsym : ∀ C, f Cᶜ=f C) :
    (∑ C, d.mass C*f C) = ∑ C ∈ d.allCuts, d.cutLength f C := by
  have hu : f Finset.univ=0 := by simpa using (hsym ∅).trans (hfs ∅ (by simp))
  rw [← d.integral_sumCells hn f hfs]
  have he (r : ℝ) : d.sumCells f r=∑ C ∈ d.cells r, f C := by
    simp only [d.sumCells_formula,hsym,sub_self,Finset.sum_const_zero,add_zero]
  simp only [he]
  simpa using d.integral_cut_sum f hu (fun x => hfs {x} (by simp)) (fun _ => 1)

lemma cutLength_balanced (p : P → ℝ) (w : ℝ → ℝ) (η : ℝ)
    (hws : ∀ u, ¬(η ≤ u ∧ η ≤ 1-u) → w u=0) (C : Finset P)
    (hC : 0 < d.cutLength (fun B => w (Cuts.mass p B)) C) :
    η ≤ Cuts.mass p C ∧ η ≤ 1-Cuts.mass p C := by
  by_contra hn
  have hz := d.cutLength_eq_zero (fun B => w (Cuts.mass p B)) C (hws _ hn)
  linarith

lemma actual_cut_fluctuation (p : P → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x=1)
    (w : ℝ → ℝ) (hw : ∀ u, 0 ≤ w u) (η : ℝ) (hη : 0 ≤ η)
    (hws : ∀ u, ¬(η ≤ u ∧ η ≤ 1-u) → w u=0) :
    η^3*(∑ C ∈ d.allCuts, d.cutLength (fun B => w (Cuts.mass p B)) C) ≤
      ∑ y, p y*Cuts.doubleMean d.allCuts (d.cutLength (fun B => w (Cuts.mass p B))) p y := by
  exact Cuts.fluctuation_lower d.allCuts d.allCuts_laminar _
    (fun C _ => d.cutLength_nonneg _ (fun C => hw _) C) p hp0 hp η hη
    (fun C _ hC => d.cutLength_balanced p w η hws C hC)

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u2} [Fintype P] [DecidableEq P]
variable (d : Depth P)

omit [Fintype P] [DecidableEq P] in
lemma value_eq_of_lt (x y z : P) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hlt : d.value x y < d.value y z) : d.value x z=d.value x y := by
  have h1 := d.ultra x y z hxy hyz hxz
  rw [min_eq_left (le_of_lt hlt)] at h1
  apply le_antisymm _ h1
  by_contra! hn
  have h2 := d.ultra x z y hxz hyz.symm hxy
  rw [d.symm z y] at h2
  exact (lt_min hn hlt).not_ge h2

def differenceTail (x y : P) (u : ℝ) : Finset P :=
  Finset.univ.filter (fun z => z=y ∨ (z ≠ x ∧ u ≤ d.value y z-d.value x z))

lemma differenceTail_pos (x y : P) (hxy : x ≠ y) (u : ℝ) (hu : 0 < u) :
    d.differenceTail x y u=d.cell (d.value x y+u) y := by
  ext z
  simp only [differenceTail,Finset.mem_filter,Finset.mem_univ,true_and,mem_cell,share]
  by_cases hzy : z=y
  · simp [hzy]
  by_cases hzx : z=x
  · subst z
    have hlt : ¬d.value x y+u ≤ d.value y x := by rw [d.symm y x]; linarith
    simp [hxy,hxy.symm,hlt]
  · simp only [hzx,ne_eq,false_or,not_false_eq_true,true_and,eq_comm (a:=y) (b:=z),hzy]
    constructor
    · intro h
      have hlt : d.value x z < d.value z y := by rw [d.symm z y]; linarith
      have he := d.value_eq_of_lt x z y (Ne.symm hzx) hzy hxy hlt
      linarith
    · intro h
      have hlt : d.value x y < d.value y z := by linarith
      rw [d.value_eq_of_lt x y z hxy (Ne.symm hzy) (Ne.symm hzx) hlt]
      linarith

lemma differenceTail_neg_compl (x y : P) (hxy : x ≠ y) (u : ℝ) (hu : u < 0)
    (hne : ∀ z, u ≠ d.value x y-d.value x z) :
    (d.differenceTail x y u)ᶜ=d.cell (d.value x y-u) x := by
  ext z
  simp only [Finset.mem_compl,differenceTail,Finset.mem_filter,Finset.mem_univ,true_and,mem_cell,share]
  by_cases hzx : z=x
  · subst z
    simp [hxy]
  by_cases hzy : z=y
  · subst z
    have hlt : ¬d.value x y-u ≤ d.value x y := by linarith
    simp [hxy,hxy.symm,hlt]
  · simp only [hzy,false_or,ne_eq,not_false_eq_true,true_and,eq_comm (a:=x) (b:=z),hzx,not_le]
    constructor
    · intro h
      have hlt : d.value y z < d.value z x := by rw [d.symm z x]; linarith
      have he := d.value_eq_of_lt y z x (Ne.symm hzy) hzx hxy.symm hlt
      rw [d.symm y x] at he
      linarith
    · intro h
      have hlt : d.value y x < d.value x z := by rw [d.symm y x]; linarith
      have he := d.value_eq_of_lt y x z hxy.symm (Ne.symm hzx) (Ne.symm hzy) hlt
      rw [d.symm y x] at he
      have hn := hne z
      rw [he]
      rcases lt_or_eq_of_le h with h | h
      · linarith
      · exfalso
        apply hn
        linarith

lemma mass_compl (p : P → ℝ) (hp : ∑ x, p x=1) (C : Finset P) :
    Cuts.mass p Cᶜ=1-Cuts.mass p C := by
  have hh := Finset.sum_add_sum_compl C p
  simp only [Cuts.mass]
  rw [hp] at hh
  linarith

lemma ae_differenceTail_formula (p : P → ℝ) (hp : ∑ x, p x=1) (w : ℝ → ℝ)
    (hw : ∀ u, w (1-u)=w u) (x y : P) (hxy : x ≠ y) :
    ∀ᵐ u : ℝ, w (Cuts.mass p (d.differenceTail x y u)) =
      (if d.value x y < d.value x y+u then w (Cuts.mass p (d.cell (d.value x y+u) y)) else 0)+
      (if d.value x y < d.value x y-u then w (Cuts.mass p (d.cell (d.value x y-u) x)) else 0) := by
  have hn : ∀ᵐ u : ℝ, ∀ z : P, u ≠ d.value x y-d.value x z :=
    ae_all_iff.mpr (fun z => volume.ae_ne _)
  filter_upwards [hn,volume.ae_ne (0 : ℝ)] with u hne hu
  rcases lt_or_gt_of_ne hu with hu | hu
  · have he := d.differenceTail_neg_compl x y hxy u hu hne
    have hm := mass_compl p hp (d.differenceTail x y u)
    rw [he] at hm
    rw [if_neg (by linarith),if_pos (by linarith),zero_add,hm,hw]
  · rw [d.differenceTail_pos x y hxy u hu,if_pos (by linarith),if_neg (by linarith),add_zero]

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u3} [Fintype P] [DecidableEq P]
variable (d : Depth P)

def aboveCell (f : Finset P → ℝ) (a : ℝ) (x : P) (r : ℝ) : ℝ :=
  if a < r then f (d.cell r x) else 0

omit [DecidableEq P] in
lemma measurable_aboveCell (f : Finset P → ℝ) (a : ℝ) (x : P) :
    Measurable (d.aboveCell f a x) := by
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
  · exact (measurable_of_finite f).comp (d.measurable_cell x)
  · exact measurable_const

omit [DecidableEq P] in
lemma integrable_aboveCell (f : Finset P → ℝ) (hfs : ∀ x, f {x}=0)
    (a : ℝ) (ha : -d.radius ≤ a) (x : P) : Integrable (d.aboveCell f a x) := by
  apply integrable_supported_Icc (d.measurable_aboveCell f a x)
      (C:=∑ C : Finset P, |f C|) (a:= -d.radius) (b:=d.radius)
  · intro r
    unfold aboveCell
    split_ifs
    · simpa only [Real.norm_eq_abs] using (Finset.single_le_sum (s:=Finset.univ) (f:=fun C : Finset P => |f C|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (d.cell r x)))
    · simpa using Finset.sum_nonneg (fun C (_ : C ∈ (Finset.univ : Finset (Finset P))) => abs_nonneg (f C))
  · intro r hr
    rcases not_and_or.mp hr with hlo | hhi
    · have hh : ¬a < r := by have := lt_of_not_ge hlo; linarith
      simp [aboveCell,hh]
    · simp [aboveCell,d.cell_of_high (lt_of_not_ge hhi) x,hfs]

lemma sum_cut_separation (f : Finset P → ℝ) (r : ℝ) (x y : P) (hxy : x ≠ y) :
    (∑ C ∈ d.cells r, f C*|Cuts.ind C x-Cuts.ind C y|) =
      d.aboveCell f (d.value x y) x r+d.aboveCell f (d.value x y) y r := by
  have hmem (z : P) (C : Finset P) (hC : C ∈ d.cells r) : z ∈ C ↔ C=d.cell r z :=
    ⟨fun hz => d.cell_of_mem hC hz,fun he => by rw [he]; exact d.self_mem_cell r z⟩
  by_cases hr : r ≤ d.value x y
  · have hce : d.cell r x=d.cell r y := d.cell_eq_of_share (Or.inr hr)
    have hz : ∑ C ∈ d.cells r, f C*|Cuts.ind C x-Cuts.ind C y|=0 := by
      apply Finset.sum_eq_zero
      intro C hC
      have hm : x ∈ C ↔ y ∈ C := by rw [hmem x C hC,hmem y C hC,hce]
      simp only [Cuts.ind,hm,sub_self,abs_zero,mul_zero]
    simp [hz,aboveCell,not_lt.mpr hr]
  · have hlt : d.value x y < r := lt_of_not_ge hr
    have hns : ¬d.share r x y := by simpa [share,hxy] using hr
    have he (C : Finset P) (hC : C ∈ d.cells r) :
        f C*|Cuts.ind C x-Cuts.ind C y| =
          (if C=d.cell r x then f (d.cell r x) else 0)+
          (if C=d.cell r y then f (d.cell r y) else 0) := by
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · have hc := d.cell_of_mem hC hx
        have hh : d.share r x y := by rwa [hc,d.mem_cell] at hy
        exact (hns hh).elim
      · have hc := (hmem x C hC).mp hx
        have hn : C ≠ d.cell r y := fun h => hy ((hmem y C hC).mpr h)
        simp only [Cuts.ind,if_pos hx,if_neg hy,sub_zero,abs_one,mul_one,if_pos hc,if_neg hn,add_zero]
        rw [hc]
      · have hc := (hmem y C hC).mp hy
        have hn : C ≠ d.cell r x := fun h => hx ((hmem x C hC).mpr h)
        simp only [Cuts.ind,if_neg hx,if_pos hy,zero_sub,abs_neg,abs_one,mul_one,if_pos hc,if_neg hn,zero_add]
        rw [hc]
      · have hn1 : C ≠ d.cell r x := fun h => hx ((hmem x C hC).mpr h)
        have hn2 : C ≠ d.cell r y := fun h => hy ((hmem y C hC).mpr h)
        simp [Cuts.ind,hx,hy,hn1,hn2]
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]
    simp [d.cell_mem_cells,aboveCell,hlt]

lemma cut_distance_two_integrals (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (x y : P) (hxy : x ≠ y) :
    Cuts.distance d.allCuts (d.cutLength f) x y =
      (∫ r, d.aboveCell f (d.value x y) x r)+(∫ r, d.aboveCell f (d.value x y) y r) := by
  rw [Cuts.distance,← d.integral_cut_sum f hfu hfs (fun C => |Cuts.ind C x-Cuts.ind C y|)]
  simp only [d.sum_cut_separation f _ x y hxy]
  exact integral_add (d.integrable_aboveCell f hfs _ (abs_le.mp (d.abs_value_le_radius x y)).1 x)
    (d.integrable_aboveCell f hfs _ (abs_le.mp (d.abs_value_le_radius x y)).1 y)

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u4} [Fintype P] [DecidableEq P]
variable (d : Depth P)

/-- Exact projection identity, including the formal infinite values at the
    two endpoints, represented by their tail-set membership. -/
lemma cut_projection (p : P → ℝ) (hp : ∑ x, p x=1) (w : ℝ → ℝ)
    (hwu : w 1=0) (hws : ∀ x, w (p x)=0) (hwsym : ∀ u, w (1-u)=w u)
    (x y : P) (hxy : x ≠ y) :
    Cuts.distance d.allCuts (d.cutLength (fun C => w (Cuts.mass p C))) x y =
      ∫ u, w (Cuts.mass p (d.differenceTail x y u)) := by
  let f : Finset P → ℝ := fun C => w (Cuts.mass p C)
  have hfu : f Finset.univ=0 := by simpa [f,Cuts.mass,hp] using hwu
  have hfs : ∀ z, f {z}=0 := by intro z; simpa [f,Cuts.mass] using hws z
  have hi (z : P) := d.integrable_aboveCell f hfs (d.value x y)
    (abs_le.mp (d.abs_value_le_radius x y)).1 z
  have hiY : Integrable (fun u => d.aboveCell f (d.value x y) y (d.value x y+u)) := by
    exact ((measurePreserving_add_left volume (d.value x y)).integrable_comp (hi y).aestronglyMeasurable).mpr (hi y)
  have hiX : Integrable (fun u => d.aboveCell f (d.value x y) x (d.value x y-u)) :=
    (integrable_comp_sub_left _ _).mpr (hi x)
  rw [d.cut_distance_two_integrals f hfu hfs x y hxy]
  have he := integral_congr_ae (d.ae_differenceTail_formula p hp w hwsym x y hxy)
  change (∫ u, w (Cuts.mass p (d.differenceTail x y u))) =
    ∫ u, d.aboveCell f (d.value x y) y (d.value x y+u)+d.aboveCell f (d.value x y) x (d.value x y-u) at he
  rw [he,integral_add hiY hiX,integral_add_left_eq_self,integral_sub_left_eq_self]
  exact add_comm _ _

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Tail
open MeasureTheory
open scoped NNReal
variable {P : Type u5} [Fintype P]

def step (a u : ℝ) : ℝ := if u ≤ a then 1 else 0

def law (b : ℝ) (p : P → ℝ) (f : P → ℝ) (u : ℝ) : ℝ := b+∑ z, p z*step (f z) u

lemma measurable_step (a : ℝ) : Measurable (step a) := by
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

lemma measurable_law (b : ℝ) (p f : P → ℝ) : Measurable (law b p f) :=
  measurable_const.add (Finset.measurable_sum _ (fun _z _ => measurable_const.mul (measurable_step _)))

lemma step_difference (a b u : ℝ) : |step a u-step b u| =
    if min a b < u ∧ u ≤ max a b then 1 else 0 := by
  unfold step
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
    by_cases hua : u ≤ a
    · have hub : u ≤ b := hua.trans h
      simp [hua,hub,not_lt.mpr hua]
    · have hau : a < u := lt_of_not_ge hua
      by_cases hub : u ≤ b <;> simp [hua,hub,hau]
  · rw [min_eq_right h,max_eq_left h]
    by_cases hub : u ≤ b
    · have hua : u ≤ a := hub.trans h
      simp [hua,hub,not_lt.mpr hub]
    · have hbu : b < u := lt_of_not_ge hub
      by_cases hua : u ≤ a <;> simp [hua,hub,hbu]

lemma step_difference_indicator (a b : ℝ) : (fun u => |step a u-step b u|) =
    (Set.Ioc (min a b) (max a b)).indicator (fun _ : ℝ => 1) := by
  funext u
  simp [step_difference,Set.indicator_apply]

lemma integrable_step_difference (a b : ℝ) : Integrable (fun u => |step a u-step b u|) := by
  rw [step_difference_indicator,integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma integral_step_difference (a b : ℝ) : (∫ u, |step a u-step b u|) = |a-b| := by
  rw [step_difference_indicator,integral_indicator measurableSet_Ioc]
  simp only [integral_const,Measure.restrict_apply_univ,smul_eq_mul,mul_one,measureReal_def,Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max (a:=a) (b:=b)))]
  rcases le_total a b with hh | hh
  · simp [max_eq_right hh,min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]
  · simp [max_eq_left hh,min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]

lemma law_difference_bound (b : ℝ) (p f g : P → ℝ) (hp : ∀ z, 0 ≤ p z) (u : ℝ) :
    |law b p f u-law b p g u| ≤ ∑ z, p z*|step (f z) u-step (g z) u| := by
  have he : law b p f u-law b p g u=∑ z, p z*(step (f z) u-step (g z) u) := by
    simp only [law,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    _ ≤ ∑ z, |p z*(step (f z) u-step (g z) u)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul,abs_of_nonneg (hp _)]

lemma lipschitz_tail_bound (b : ℝ) (p f g : P → ℝ) (hp : ∀ z, 0 ≤ p z)
    (w : ℝ → ℝ) (Λ : ℝ≥0) (hw : LipschitzWith Λ w) :
    (∫ u, |w (law b p f u)-w (law b p g u)|) ≤ (Λ:ℝ)*∑ z, p z*|f z-g z| := by
  let h : ℝ → ℝ := fun u => (Λ:ℝ)*∑ z, p z*|step (f z) u-step (g z) u|
  have hi : Integrable h := (integrable_finsetSum (s:=Finset.univ)
    (fun z _ => (integrable_step_difference (f z) (g z)).const_mul (p z))).const_mul _
  have hb (u : ℝ) : |w (law b p f u)-w (law b p g u)| ≤ h u := by
    have hh := hw.norm_sub_le (law b p f u) (law b p g u)
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (law_difference_bound b p f g hp u) Λ.coe_nonneg)
  have hm : Measurable (fun u => |w (law b p f u)-w (law b p g u)|) :=
    ((hw.continuous.measurable.comp (measurable_law b p f)).sub
      (hw.continuous.measurable.comp (measurable_law b p g))).abs
  have hi' := hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => by
    simpa only [Real.norm_eq_abs,abs_abs] using hb u))
  calc
    _ ≤ ∫ u, h u := integral_mono hi' hi hb
    _ = _ := by
      simp only [h,integral_const_mul]
      rw [integral_finsetSum _ (fun z _ => (integrable_step_difference (f z) (g z)).const_mul (p z))]
      simp only [integral_const_mul,integral_step_difference]

end WeakPinned.Tail

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u6} [Fintype P] [DecidableEq P]
variable (d : Depth P)

omit [DecidableEq P] in
lemma integrable_cellWeight (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (x : P) : Integrable (fun r => f (d.cell r x)) := by
  apply integrable_supported_Icc ((measurable_of_finite f).comp (d.measurable_cell x))
    (C:=∑ C : Finset P, |f C|) (a:= -d.radius) (b:=d.radius)
  · intro r
    simpa only [Function.comp_def,Real.norm_eq_abs] using (Finset.single_le_sum (s:=Finset.univ) (f:=fun C : Finset P => |f C|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (d.cell r x)))
  · intro r hr
    change f (d.cell r x)=0
    rcases not_and_or.mp hr with hlo | hhi
    · rw [d.cell_of_low (le_of_lt (lt_of_not_ge hlo)),hfu]
    · rw [d.cell_of_high (lt_of_not_ge hhi),hfs]

lemma cut_root_projection (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (y : P) :
    Cuts.rootDistance d.allCuts (d.cutLength f) y = ∫ r, f (d.cell r y) := by
  rw [Cuts.rootDistance,← d.integral_cut_sum f hfu hfs (fun C => Cuts.ind C y)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  have he (C : Finset P) (hC : C ∈ d.cells r) : f C*Cuts.ind C y =
      if C=d.cell r y then f (d.cell r y) else 0 := by
    by_cases hy : y ∈ C
    · have hc := d.cell_of_mem hC hy
      subst C
      simp [Cuts.ind,d.self_mem_cell]
    · have hn : C ≠ d.cell r y := fun h => hy (h ▸ d.self_mem_cell r y)
      simp [Cuts.ind,hy,hn]
  change (∑ C ∈ d.cells r, f C*Cuts.ind C y)=f (d.cell r y)
  rw [Finset.sum_congr rfl he]
  simp [d.cell_mem_cells]

lemma integrable_differenceTail (p : P → ℝ) (hp : ∑ x, p x=1) (w : ℝ → ℝ)
    (hws : ∀ x, w (p x)=0) (hwsym : ∀ u, w (1-u)=w u)
    (x y : P) (hxy : x ≠ y) : Integrable (fun u => w (Cuts.mass p (d.differenceTail x y u))) := by
  let f : Finset P → ℝ := fun C => w (Cuts.mass p C)
  have hfs : ∀ z, f {z}=0 := by intro z; simpa [f,Cuts.mass] using hws z
  have hi (z : P) := d.integrable_aboveCell f hfs (d.value x y)
    (abs_le.mp (d.abs_value_le_radius x y)).1 z
  have hiY : Integrable (fun u => d.aboveCell f (d.value x y) y (d.value x y+u)) :=
    ((measurePreserving_add_left volume (d.value x y)).integrable_comp (hi y).aestronglyMeasurable).mpr (hi y)
  have hiX : Integrable (fun u => d.aboveCell f (d.value x y) x (d.value x y-u)) :=
    (integrable_comp_sub_left _ _).mpr (hi x)
  apply (hiY.add hiX).congr
  filter_upwards [d.ae_differenceTail_formula p hp w hwsym x y hxy] with u hu
  exact hu.symm

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Tail
open MeasureTheory Hierarchy
open scoped NNReal
variable {P : Type u7} [Fintype P] [DecidableEq P]

def offTwo (p : P → ℝ) (x y z : P) : ℝ := if z=x ∨ z=y then 0 else p z

omit [Fintype P] in
lemma offTwo_nonneg (p : P → ℝ) (hp : ∀ z, 0 ≤ p z) (x y z : P) : 0 ≤ offTwo p x y z := by
  unfold offTwo
  split_ifs <;> simp [hp]

lemma mass_as_sum (p : P → ℝ) (C : Finset P) : Cuts.mass p C=∑ z, if z ∈ C then p z else 0 := by
  simp [Cuts.mass]

lemma differenceTail_law (d : Depth P) (p : P → ℝ) (x y : P) (hxy : x ≠ y) (u : ℝ) :
    Cuts.mass p (d.differenceTail x y u)=
      law (p y) (offTwo p x y) (fun z => d.value y z-d.value x z) u := by
  rw [mass_as_sum]
  have he (z : P) : (if z ∈ d.differenceTail x y u then p z else 0)=
      (if z=y then p y else 0)+offTwo p x y z*step (d.value y z-d.value x z) u := by
    by_cases hy : z=y
    · subst z; simp [Depth.differenceTail,offTwo]
    by_cases hx : z=x
    · subst z; simp [Depth.differenceTail,offTwo,hxy]
    · simp [Depth.differenceTail,offTwo,step,hx,hy,mul_ite]
  simp only [he,Finset.sum_add_distrib]
  simp [law]

lemma rootTail_law (d : Depth P) (p : P → ℝ) (x y : P) (hx : p x=0) (hxy : x ≠ y) (c u : ℝ) :
    Cuts.mass p (d.cell (u-c) y)=law (p y) (offTwo p x y) (fun z => d.value y z+c) u := by
  rw [mass_as_sum]
  have he (z : P) : (if z ∈ d.cell (u-c) y then p z else 0)=
      (if z=y then p y else 0)+offTwo p x y z*step (d.value y z+c) u := by
    by_cases hy : z=y
    · subst z; simp [offTwo,d.self_mem_cell]
    by_cases hz : z=x
    · subst z; simp [offTwo,hx,hxy]
    · have hh : u-c ≤ d.value y z ↔ u ≤ d.value y z+c := by constructor <;> intro hh <;> linarith
      simp [Depth.mem_cell,Depth.share,offTwo,step,hz,hy,Ne.symm hy,hh,mul_ite]
  simp only [he,Finset.sum_add_distrib]
  simp [law]

/-- Quantitative fiber-tree comparison, before inserting the arithmetic
    raw-depth equation. The y endpoint is included; x has zero fiber mass. -/
lemma fiber_cut_error (d d' : Depth P) (p : P → ℝ) (hp0 : ∀ z, 0 ≤ p z) (hp : ∑ z, p z=1)
    (w : ℝ → ℝ) (Λ : ℝ≥0) (hw : LipschitzWith Λ w)
    (hwu : w 1=0) (hws : ∀ z, w (p z)=0) (hwsym : ∀ u, w (1-u)=w u)
    (x y : P) (hpx : p x=0) (hxy : x ≠ y) (c : ℝ) :
    |Cuts.distance d.allCuts (d.cutLength (fun C => w (Cuts.mass p C))) x y-
      Cuts.rootDistance d'.allCuts (d'.cutLength (fun C => w (Cuts.mass p C))) y| ≤
      (Λ:ℝ)*∑ z, offTwo p x y z*|d.value y z-d.value x z-(d'.value y z+c)| := by
  let f : Finset P → ℝ := fun C => w (Cuts.mass p C)
  have hfu : f Finset.univ=0 := by simpa [f,Cuts.mass,hp] using hwu
  have hfs : ∀ z, f {z}=0 := by intro z; simpa [f,Cuts.mass] using hws z
  let a := law (p y) (offTwo p x y) (fun z => d.value y z-d.value x z)
  let b := law (p y) (offTwo p x y) (fun z => d'.value y z+c)
  have hia : Integrable (fun u => w (a u)) := by
    simpa only [differenceTail_law d p x y hxy] using
      d.integrable_differenceTail p hp w hws hwsym x y hxy
  have hib0 := d'.integrable_cellWeight f hfu hfs y
  have hib : Integrable (fun u => w (b u)) := by
    have hh := ((measurePreserving_add_right volume (-c)).integrable_comp hib0.aestronglyMeasurable).mpr hib0
    simpa only [Function.comp_def,f,← sub_eq_add_neg,rootTail_law d' p x y hpx hxy c] using hh
  have he : (∫ u, w (b u))=Cuts.rootDistance d'.allCuts (d'.cutLength f) y := by
    rw [d'.cut_root_projection f hfu hfs y]
    have hh := integral_add_right_eq_self (μ:=volume) (fun r => f (d'.cell r y)) (-c)
    simpa only [f,← sub_eq_add_neg,rootTail_law d' p x y hpx hxy c] using hh
  rw [d.cut_projection p hp w hwu hws hwsym x y hxy,← he]
  simp only [differenceTail_law d p x y hxy]
  change |(∫ u, w (a u))-(∫ u, w (b u))| ≤ _
  rw [← integral_sub hia hib]
  calc
    _ ≤ ∫ u, |w (a u)-w (b u)| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => w (a u)-w (b u))
    _ ≤ _ := lipschitz_tail_bound (p y) (offTwo p x y) _ _ (offTwo_nonneg p hp0 x y) w Λ hw

end WeakPinned.Tail

namespace WeakPinned.Arithmetic
variable {K : Type u8} [Field K]

lemma paired_log (v : AbsoluteValue K ℝ) (a b c d z w t : K)
    (hc : c ≠ a) (hz : z ≠ a) (hcz : c ≠ z) (ht : t ≠ 0)
    (hcd : (c-a)*(d-b)=t) (hzw : (z-a)*(w-b)=t) :
    -Real.log (v (w-d)) = -Real.log (v (c-z))+Real.log (v (z-a))-
      Real.log (v t)+Real.log (v (c-a)) := by
  rw [paired_difference a b c d z w t hc hz hcd hzw,
    map_div₀,map_mul,map_mul,
    Real.log_div (mul_ne_zero (v.pos ht).ne' (v.pos (sub_ne_zero.mpr hcz)).ne')
      (mul_ne_zero (v.pos (sub_ne_zero.mpr hz)).ne' (v.pos (sub_ne_zero.mpr hc)).ne'),
    Real.log_mul (v.pos ht).ne' (v.pos (sub_ne_zero.mpr hcz)).ne',
    Real.log_mul (v.pos (sub_ne_zero.mpr hz)).ne' (v.pos (sub_ne_zero.mpr hc)).ne']
  ring

lemma absval_sub_symm (v : AbsoluteValue K ℝ) (a b : K) : v (a-b)=v (b-a) := by
  rw [← neg_sub b a,map_neg_eq_map]

/-- The raw cross-fiber identity at every place. The three points are distinct
    and the source is outside its fiber. -/
lemma raw_cross_fiber {P : Type u9} (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁)
    (h₂ : Function.Injective Z₂) (v : AbsoluteValue K ℝ) (x y z : P)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (t : K)
    (hy : (Z₁ x-Z₁ y)*(Z₂ x-Z₂ y)=t)
    (hz : (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t) :
    -Real.log (v (Z₂ y-Z₂ z)) = -Real.log (v (Z₁ y-Z₁ z))-
      (-Real.log (v (Z₁ x-Z₁ z)))-Real.log (v t)-(-Real.log (v (Z₁ x-Z₁ y))) := by
  have ht : t ≠ 0 := by rw [← hy]; exact mul_ne_zero (sub_ne_zero.mpr (h₁.ne hxy)) (sub_ne_zero.mpr (h₂.ne hxy))
  have hh := paired_log v (Z₁ x) (Z₂ x) (Z₁ y) (Z₂ y) (Z₁ z) (Z₂ z) t
    (h₁.ne hxy.symm) (h₁.ne hxz.symm) (h₁.ne hyz) ht
    (by convert hy using 1; ring) (by convert hz using 1; ring)
  rw [absval_sub_symm v (Z₂ z) (Z₂ y),absval_sub_symm v (Z₁ z) (Z₁ x),
    absval_sub_symm v (Z₁ y) (Z₁ x)] at hh
  linarith
end WeakPinned.Arithmetic

end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/FiberTransport.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/FiberTransport.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators

namespace WeakPinned.Hierarchy.Depth
open MeasureTheory Cuts
open scoped BigOperators
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable (d : Depth P)

lemma cutLength_bound (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (C : Finset P) :
    |d.cutLength f C|≤2*d.radius*|f C| := by
  rw [← Real.norm_eq_abs,cutLength]
  apply (norm_integral_le_integral_norm _).trans
  exact integral_bound_supported d.radius_nonneg (d.integrable_cutAt f hfu hfs C).norm
    (d.cutAt_bound f C) (fun r hr => by rw [d.cutAt_vanish f hfu hfs C r hr,norm_zero])

lemma sum_cutLength_univ (f : Finset P → ℝ) (g : Finset P → ℝ) :
    (∑ C ∈ d.allCuts, d.cutLength f C*g C)=∑ C, d.cutLength f C*g C := by
  exact Finset.sum_subset (Finset.subset_univ _) (fun C _ hC => by rw [d.cutLength_outside f C hC,zero_mul])

lemma cutLength_mul (f g : Finset P → ℝ) (C : Finset P) :
    d.cutLength (fun B => f B*g B) C=d.cutLength f C*g C := by
  unfold cutLength
  rw [← integral_mul_const]
  congr 1
  funext r
  simp only [cutAt,ite_mul,zero_mul]

lemma cutLength_difference_le (f g : Finset P → ℝ)
    (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0)
    (hgu : g Finset.univ=0) (hgs : ∀ x, g {x}=0) (C : Finset P) :
    |d.cutLength f C-d.cutLength g C|≤d.cutLength (fun B => |f B-g B|) C := by
  rw [cutLength,cutLength,← integral_sub (d.integrable_cutAt f hfu hfs C) (d.integrable_cutAt g hgu hgs C)]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans_eq
  congr 1
  funext r
  simp only [cutAt,Real.norm_eq_abs]
  split_ifs <;> simp

lemma distance_cut_difference (f g : Finset P → ℝ)
    (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0)
    (hgu : g Finset.univ=0) (hgs : ∀ x, g {x}=0) (x y : P) :
    |distance d.allCuts (d.cutLength f) x y-distance d.allCuts (d.cutLength g) x y|≤
      ∑ C ∈ d.allCuts, d.cutLength (fun B => |f B-g B|) C := by
  unfold distance
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro C hC
  rw [← sub_mul,abs_mul,abs_abs]
  have hi : |ind C x-ind C y|≤1 := by unfold ind; split_ifs <;> norm_num
  have h1 := mul_le_mul_of_nonneg_right (d.cutLength_difference_le f g hfu hfs hgu hgs C) (abs_nonneg (ind C x-ind C y))
  exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hi (d.cutLength_nonneg _ (fun B => abs_nonneg _) C))

lemma root_cut_difference (f g : Finset P → ℝ)
    (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0)
    (hgu : g Finset.univ=0) (hgs : ∀ x, g {x}=0) (y : P) :
    |rootDistance d.allCuts (d.cutLength f) y-rootDistance d.allCuts (d.cutLength g) y|≤
      ∑ C ∈ d.allCuts, d.cutLength (fun B => |f B-g B|) C := by
  unfold rootDistance
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro C hC
  rw [← sub_mul,abs_mul]
  have hi : |ind C y|≤1 := by unfold ind; split_ifs <;> norm_num
  have h1 := mul_le_mul_of_nonneg_right (d.cutLength_difference_le f g hfu hfs hgu hgs C) (abs_nonneg (ind C y))
  exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hi (d.cutLength_nonneg _ (fun B => abs_nonneg _) C))

lemma cost_cut_formula (f : Finset P → ℝ) (p a : P → ℝ) :
    cost d.allCuts (d.cutLength f) p a =
      ∑ C ∈ d.allCuts, d.cutLength (fun B => f B*|Cuts.mass p B-Cuts.mass a B|) C := by
  simp only [cost,d.cutLength_mul]

variable {Ω : Type u2} [MeasurableSpace Ω] (D : Ω → Depth P)
    (hD : ∀ x y, Measurable (fun ω => (D ω).value x y))
include hD
lemma measurable_cutLength_param (f : Finset P → ℝ) (C : Finset P) :
    Measurable (fun ω => (D ω).cutLength f C) := by
  have hm : Measurable (fun p : Ω×ℝ => (D p.1).cutAt f C p.2) :=
    (measurable_of_finite (fun s : Finset (Finset P) => if C ∈ s then f C else 0)).comp
    (measurable_cells_param (P:=P) (Ω:=Ω×ℝ) (fun p : Ω×ℝ => D p.1)
      (fun x y => (hD x y).comp measurable_fst) Prod.snd measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma integrable_cutLength_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (C : Finset P) :
    Integrable (fun ω => (D ω).cutLength f C) μ := by
  apply (((integrable_radius_param D hi).const_mul 2).mul_const |f C|).mono'
    (measurable_cutLength_param D hD f C).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => (D ω).cutLength_bound f hfu hfs C)

lemma integrable_cutSum_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f g : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) :
    Integrable (fun ω => ∑ C ∈ (D ω).allCuts, (D ω).cutLength f C*g C) μ := by
  simp only [sum_cutLength_univ]
  exact integrable_finsetSum _ (fun C _ => (integrable_cutLength_param D hD hi f hfu hfs C).mul_const (g C))

lemma integrable_cutDistance_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (x y : P) :
    Integrable (fun ω => distance (D ω).allCuts ((D ω).cutLength f) x y) μ :=
  integrable_cutSum_param D hD hi f (fun B => |ind B x-ind B y|) hfu hfs

lemma integrable_rootDistance_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (y : P) :
    Integrable (fun ω => rootDistance (D ω).allCuts ((D ω).cutLength f) y) μ :=
  integrable_cutSum_param D hD hi f (fun B => ind B y) hfu hfs
end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Cuts
lemma tent_lipschitzWith (δ : ℝ) : LipschitzWith 1 (tent δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using tent_lipschitz δ x y
end WeakPinned.Cuts

namespace WeakPinned.Global
open Hierarchy MeasureTheory Variance Cuts
open scoped BigOperators
variable {P : Type u3} [Fintype P] [DecidableEq P]
variable {K : Type u4} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
include h₁ h₂

lemma arch_cross_defect (v : NumberField.InfinitePlace K) (x y z : P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (t : K)
    (hy : (Z₁ x-Z₁ y)*(Z₂ x-Z₂ y)=t) (hz : (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t) :
    (fun ω => (arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-
      ((arch Z₂ v ω).value y z+(Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))))) =ᵐ[Grid.fullLaw]
    (fun ω => Grid.error ω (v.embedding (Z₁ y)) (v.embedding (Z₁ z))-
      Grid.error ω (v.embedding (Z₁ x)) (v.embedding (Z₁ z))-
      Grid.error ω (v.embedding (Z₂ y)) (v.embedding (Z₂ z))) := by
  have he := Arithmetic.raw_cross_fiber Z₁ Z₂ h₁ h₂ v.val x y z hxy hxz hyz t hy hz
  filter_upwards [arch_value_ae Z₁ h₁ v hyz,arch_value_ae Z₁ h₁ v hxz,arch_value_ae Z₂ h₂ v hyz] with ω ha hb hc
  rw [ha,hb,hc]
  simp only [Grid.error,← map_sub,NumberField.InfinitePlace.norm_embedding_eq]
  change -Real.log (v (Z₂ y-Z₂ z)) = -Real.log (v (Z₁ y-Z₁ z)) -
    -Real.log (v (Z₁ x-Z₁ z)) - Real.log (v t) - -Real.log (v (Z₁ x-Z₁ y)) at he
  linarith

lemma arch_cross_defect_mean (v : NumberField.InfinitePlace K) (x y z : P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (t : K)
    (hy : (Z₁ x-Z₁ y)*(Z₂ x-Z₂ y)=t) (hz : (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t) :
    (∫ ω, |(arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-
      ((arch Z₂ v ω).value y z+(Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))))| ∂Grid.fullLaw)≤12 := by
  have hEq := arch_cross_defect Z₁ Z₂ h₁ h₂ v x y z hxy hxz hyz t hy hz
  have heq := integral_congr_ae (hEq.fun_comp (abs : ℝ → ℝ))
  dsimp only [Function.comp_def] at heq
  rw [heq]
  have ha := Grid.error_integrable_full (embedding_ne Z₁ h₁ v hyz)
  have hb := Grid.error_integrable_full (embedding_ne Z₁ h₁ v hxz)
  have hc := Grid.error_integrable_full (embedding_ne Z₂ h₂ v hyz)
  have hh := integral_mono ((ha.sub hb).sub hc).abs ((ha.abs.add hb.abs).add hc.abs) (fun ω =>
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
  dsimp only [Pi.sub_apply,Pi.add_apply] at hh
  have hAdd := integral_add (ha.abs.add hb.abs) hc.abs
  have hAdd2 := integral_add ha.abs hb.abs
  dsimp only [Pi.add_apply] at hAdd hAdd2
  rw [hAdd,hAdd2] at hh
  have h1 := Grid.mean_abs_error_full (embedding_ne Z₁ h₁ v hyz)
  have h2 := Grid.mean_abs_error_full (embedding_ne Z₁ h₁ v hxz)
  have h3 := Grid.mean_abs_error_full (embedding_ne Z₂ h₂ v hyz)
  linarith

/-- Actual local cut projection under an arithmetic fiber probability. The
atom at y is retained and the source has zero mass. -/
lemma arch_fiber_cut (v : NumberField.InfinitePlace K) (p : P → ℝ)
    (hp0 : ∀ z, 0≤p z) (hp : ∑ z, p z=1) (x y : P) (hpx : p x=0) (hpy : p y≠0)
    (t : K) (ht : ∀ z, p z≠0 → (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t)
    (δ : ℝ) (hδ : 0≤δ) (hps : ∀ z, p z≤δ) :
    (∫ ω, |distance (arch Z₁ v ω).allCuts ((arch Z₁ v ω).cutLength (fun C => tent δ (mass p C))) x y-
      rootDistance (arch Z₂ v ω).allCuts ((arch Z₂ v ω).cutLength (fun C => tent δ (mass p C))) y| ∂Grid.fullLaw)≤12 := by
  have hxy : x≠y := fun hh => hpy (hh ▸ hpx)
  let f : Finset P → ℝ := fun C => tent δ (mass p C)
  have hfu : f Finset.univ=0 := by simp only [f,mass,hp]; exact tent_zero_right (by linarith)
  have hfs (z) : f {z}=0 := by simp only [f,mass,Finset.sum_singleton]; exact tent_zero_left (hps z)
  have hl := Depth.integrable_cutDistance_param (arch Z₁ v) (arch_measurable Z₁ h₁ v) (arch_integrable Z₁ h₁ v) f hfu hfs x y
  have hr := Depth.integrable_rootDistance_param (arch Z₂ v) (arch_measurable Z₂ h₂ v) (arch_integrable Z₂ h₂ v) f hfu hfs y
  let c := Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))
  let E : Grid.FullSample → ℝ := fun ω => ∑ z, Tail.offTwo p x y z*
    |(arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-((arch Z₂ v ω).value y z+c)|
  have hEi (z : P) : Integrable (fun ω => Tail.offTwo p x y z*
    |(arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-((arch Z₂ v ω).value y z+c)|) Grid.fullLaw :=
    ((((arch_integrable Z₁ h₁ v y z).sub (arch_integrable Z₁ h₁ v x z)).sub
      ((arch_integrable Z₂ h₂ v y z).add (integrable_const c))).abs.const_mul _)
  have hi : Integrable E Grid.fullLaw := integrable_finsetSum _ (fun z _ => hEi z)
  have hh := integral_mono (hl.sub hr).abs hi (fun ω => by
    simpa only [f,E,Pi.sub_apply,NNReal.coe_one,one_mul] using Tail.fiber_cut_error
      (arch Z₁ v ω) (arch Z₂ v ω) p hp0 hp (tent δ) 1 (tent_lipschitzWith δ)
      (tent_zero_right (by linarith)) (fun z => tent_zero_left (hps z)) (tent_symm δ) x y hpx hxy c)
  apply hh.trans
  unfold E
  rw [integral_finsetSum Finset.univ (fun z _ => hEi z)]
  simp only [integral_const_mul]
  apply le_trans (Finset.sum_le_sum (fun z _ => show Tail.offTwo p x y z* _≤12*p z from ?_))
    (by rw [← Finset.mul_sum,hp,mul_one])
  by_cases hzx : z=x
  · subst z; simp [Tail.offTwo,hpx]
  by_cases hzy : z=y
  · subst z; simp only [Tail.offTwo,or_true,reduceIte,zero_mul]; exact mul_nonneg (by norm_num) (hp0 y)
  by_cases hpz : p z=0
  · simp [Tail.offTwo,hzx,hzy,hpz]
  · simp only [Tail.offTwo,hzx,hzy,or_self,reduceIte]
    have he := arch_cross_defect_mean Z₁ Z₂ h₁ h₂ v x y z hxy (Ne.symm hzx) (Ne.symm hzy) t (ht y hpy) (ht z hpz)
    dsimp [c]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left he (hp0 z)

end WeakPinned.Global
noncomputable section

namespace WeakPinned.Global
open Hierarchy MeasureTheory Variance Cuts
open scoped BigOperators
variable {P : Type u5} [Fintype P] [DecidableEq P]
variable {K : Type u6} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
include h₁ h₂

lemma finite_fiber_cut (v : NumberField.FinitePlace K) (p : P → ℝ)
    (hp0 : ∀ z, 0≤p z) (hp : ∑ z, p z=1) (x y : P) (hpx : p x=0) (hpy : p y≠0)
    (t : K) (ht : ∀ z, p z≠0 → (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t)
    (δ : ℝ) (hδ : 0≤δ) (hps : ∀ z, p z≤δ) :
    |distance (finite Z₁ h₁ v).allCuts ((finite Z₁ h₁ v).cutLength (fun C => tent δ (mass p C))) x y-
      rootDistance (finite Z₂ h₂ v).allCuts ((finite Z₂ h₂ v).cutLength (fun C => tent δ (mass p C))) y|≤0 := by
  have hxy : x≠y := fun hh => hpy (hh ▸ hpx)
  let c := Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))
  have hh := Tail.fiber_cut_error (finite Z₁ h₁ v) (finite Z₂ h₂ v) p hp0 hp (tent δ) 1
    (tent_lipschitzWith δ) (tent_zero_right (by linarith)) (fun z => tent_zero_left (hps z))
    (tent_symm δ) x y hpx hxy c
  simp only [NNReal.coe_one,one_mul] at hh
  apply hh.trans
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro z _
  by_cases hxz : x=z
  · subst z; simp [Tail.offTwo]
  by_cases hyz : y=z
  · subst z; simp [Tail.offTwo]
  by_cases hpz : p z=0
  · simp [Tail.offTwo,hpz]
  · have he := Arithmetic.raw_cross_fiber Z₁ Z₂ h₁ h₂ v.val x y z hxy hxz hyz t (ht y hpy) (ht z hpz)
    change -Real.log (v (Z₂ y-Z₂ z)) = -Real.log (v (Z₁ y-Z₁ z)) -
      -Real.log (v (Z₁ x-Z₁ z)) - Real.log (v t) - -Real.log (v (Z₁ x-Z₁ y)) at he
    suffices (finite Z₁ h₁ v).value y z-(finite Z₁ h₁ v).value x z-
      ((finite Z₂ h₂ v).value y z+c)=0 by rw [this,abs_zero,mul_zero]
    simp only [finite,if_neg hyz,if_neg hxz,c]
    linarith

omit [NumberField K] in
lemma integrable_arch_cut_error (v : NumberField.InfinitePlace K) (p : P → ℝ)
    (δ : ℝ) (hpu : tent δ (mass p Finset.univ)=0) (hps : ∀ x, tent δ (mass p {x})=0)
    (x y : P) :
    Integrable (fun ω => |distance (arch Z₁ v ω).allCuts ((arch Z₁ v ω).cutLength (fun C => tent δ (mass p C))) x y-
      rootDistance (arch Z₂ v ω).allCuts ((arch Z₂ v ω).cutLength (fun C => tent δ (mass p C))) y|) Grid.fullLaw := by
  exact ((Depth.integrable_cutDistance_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) _ hpu hps x y).sub
    (Depth.integrable_rootDistance_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
      (arch_integrable Z₂ h₂ v) _ hpu hps y)).abs

variable {I : Type u7} [Fintype I]
omit Z₁ Z₂ h₁ h₂ in
def fiberCutDiscrepancy (w : I → ℝ) (p : I → P → ℝ) (src : I → P) (δ : ℝ) (d d' : Depth P) : ℝ :=
  ∑ i, w i*∑ y, p i y*|distance d.allCuts (d.cutLength (fun C => tent δ (mass (p i) C))) (src i) y-
    rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass (p i) C))) y|

omit [NumberField K] in
lemma fiber_cut_discrepancy_integrable (w : I → ℝ) (p : I → P → ℝ) (src : I → P)
    (hp : ∀ i, ∑ z, p i z=1) (δ : ℝ) (hδ : 0≤δ) (hps : ∀ i z, p i z≤δ) :
    AverageIntegrable Z₁ Z₂ (fiberCutDiscrepancy w p src δ) := by
  intro v
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro y _
  apply Integrable.const_mul
  exact integrable_arch_cut_error Z₁ Z₂ h₁ h₂ v (p i) δ
    (by simp only [mass,hp]; exact tent_zero_right (by linarith))
    (fun z => by simp only [mass,Finset.sum_singleton]; exact tent_zero_left (hps i z)) (src i) y

/-- A bounded projection estimate with exact fiber atoms and no restriction on
    degree, finite places or variation of number fields. -/
lemma arithmetic_fiber_cut (w : I → ℝ) (p : I → P → ℝ) (src : I → P) (t : I → K)
    (hw : ∀ i, 0≤w i) (hW : ∑ i, w i=1) (hp0 : ∀ i z, 0≤p i z)
    (hp : ∀ i, ∑ z, p i z=1) (hpx : ∀ i, p i (src i)=0)
    (ht : ∀ i z, p i z≠0 → (Z₁ (src i)-Z₁ z)*(Z₂ (src i)-Z₂ z)=t i)
    (δ : ℝ) (hδ : 0≤δ) (hps : ∀ i z, p i z≤δ) :
    average Z₁ Z₂ h₁ h₂ (fiberCutDiscrepancy w p src δ)≤12 := by
  classical
  have hi (v : NumberField.InfinitePlace K) (i : I) (y : P) :=
    integrable_arch_cut_error Z₁ Z₂ h₁ h₂ v (p i) δ
      (by simp only [mass,hp]; exact tent_zero_right (by linarith))
      (fun z => by simp only [mass,Finset.sum_singleton]; exact tent_zero_left (hps i z)) (src i) y
  have ha (v : NumberField.InfinitePlace K) :
      (∫ ω, fiberCutDiscrepancy w p src δ (arch Z₁ v ω) (arch Z₂ v ω) ∂Grid.fullLaw)≤12 := by
    unfold fiberCutDiscrepancy
    rw [integral_finsetSum _ (fun i _ => (integrable_finsetSum _ (fun y _ => (hi v i y).const_mul (p i y))).const_mul (w i))]
    simp only [integral_const_mul]
    have he (i : I) : (∫ ω, ∑ y, p i y*|distance (arch Z₁ v ω).allCuts
        ((arch Z₁ v ω).cutLength (fun C => tent δ (mass (p i) C))) (src i) y-
        rootDistance (arch Z₂ v ω).allCuts ((arch Z₂ v ω).cutLength (fun C => tent δ (mass (p i) C))) y| ∂Grid.fullLaw)≤12 := by
      rw [integral_finsetSum _ (fun y _ => (hi v i y).const_mul (p i y))]
      simp only [integral_const_mul]
      calc
        _ ≤ ∑ y, p i y*12 := Finset.sum_le_sum (fun y _ => by
          by_cases hy : p i y=0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (arch_fiber_cut Z₁ Z₂ h₁ h₂ v (p i) (hp0 i) (hp i)
              (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i)) (hp0 i y))
        _ = 12 := by rw [← Finset.sum_mul,hp,one_mul]
    exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (hw i))).trans_eq
      (by rw [← Finset.sum_mul,hW,one_mul])
  have hv (v : NumberField.FinitePlace K) :
      fiberCutDiscrepancy w p src δ (finite Z₁ h₁ v) (finite Z₂ h₂ v)≤0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hw i)
    apply Finset.sum_nonpos
    intro y _
    by_cases hy : p i y=0
    · simp [hy]
    · exact mul_nonpos_of_nonneg_of_nonpos (hp0 i y) (finite_fiber_cut Z₁ Z₂ h₁ h₂ v
        (p i) (hp0 i) (hp i) (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i))
  change placeAverage (placeUnion Z₁ Z₂ h₁ h₂) _ _≤12
  have hh := placeAverage_mono (placeUnion Z₁ Z₂ h₁ h₂) ha (fun v _ => hv v)
  rwa [placeAverage_arch_const] at hh
end WeakPinned.Global
noncomputable section
namespace WeakPinned.Cuts
open MeasureTheory Hierarchy Variance
open scoped BigOperators
variable {P : Type u8} [Fintype P] [DecidableEq P]

lemma mass_complement (p : P → ℝ) (hp : ∑ x, p x=1) (C : Finset P) : mass p Cᶜ=1-mass p C := by
  have hh := Finset.sum_compl_add_sum C p
  rw [hp] at hh
  exact eq_sub_of_add_eq hh

omit [Fintype P] [DecidableEq P] in
lemma mass_small (p : P → ℝ) (δ : ℝ) (hδ : 0≤δ) (hp : ∀ x, p x≤δ)
    (C : Finset P) (hC : C.card≤1) : mass p C≤δ := by
  have hh := Finset.sum_le_sum (s:=C) (fun x _ => hp x)
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  have hc : (C.card:ℝ)≤1 := by exact_mod_cast hC
  exact hh.trans (by nlinarith)

omit [Fintype P] [DecidableEq P] in
lemma cutError_small (p a : P → ℝ) (δ : ℝ) (hδ : 0≤δ)
    (hp : ∀ x, p x≤δ) (ha : ∀ x, a x≤δ) (C : Finset P) (hC : C.card≤1) :
    cutError δ (mass p C) (mass a C)=0 := by
  simp only [cutError,tent_zero_left (mass_small p δ hδ hp C hC),
    tent_zero_left (mass_small a δ hδ ha C hC),sub_self,abs_zero,zero_mul,add_zero]

lemma cutError_complement (p a : P → ℝ) (hp : ∑ x, p x=1) (ha : ∑ x, a x=1)
    (δ : ℝ) (C : Finset P) :
    cutError δ (mass p Cᶜ) (mass a Cᶜ)=cutError δ (mass p C) (mass a C) := by
  rw [mass_complement p hp,mass_complement a ha,cutError_symm]

def charge (d : Depth P) (δ : ℝ) (p a : P → ℝ) : ℝ :=
  ∑ C ∈ d.allCuts, d.cutLength (fun B => cutError δ (mass p B) (mass a B)) C

lemma charge_nonneg (d : Depth P) (δ : ℝ) (p a : P → ℝ) : 0≤charge d δ p a :=
  Finset.sum_nonneg (fun C _ => d.cutLength_nonneg _ (fun _ => cutError_nonneg _ _ _) C)

lemma charge_occurrence (d : Depth P) (hn : 2≤Fintype.card P) (δ : ℝ) (hδ : 0≤δ)
    (p a : P → ℝ) (hp : ∑ x, p x=1) (ha : ∑ x, a x=1)
    (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) :
    charge d δ p a=weightedIntegral d.mass (fun C => cutError δ (mass p C) (mass a C)) := by
  symm
  exact d.symmetric_integral_cut_sum hn _ (cutError_small p a δ hδ hps has)
    (cutError_complement p a hp ha δ)

omit [DecidableEq P] in
lemma tent_mass_univ (p : P → ℝ) (hp : ∑ x, p x=1) (δ : ℝ) (hδ : 0≤δ) :
    tent δ (mass p Finset.univ)=0 := by
  simp only [mass,hp]
  exact tent_zero_right (by linarith)
omit [Fintype P] [DecidableEq P] in
lemma tent_mass_singleton (p : P → ℝ) (δ : ℝ) (hp : ∀ x, p x≤δ) (x : P) :
    tent δ (mass p {x})=0 := by
  simp only [mass,Finset.sum_singleton]
  exact tent_zero_left (hp x)

end WeakPinned.Cuts
namespace WeakPinned.Hierarchy.Depth
open Cuts MeasureTheory
variable {P : Type u9} [Fintype P] [DecidableEq P]
lemma cutLength_mono (d : Depth P) (f g : Finset P → ℝ)
    (hf : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (hg : g Finset.univ=0) (hgs : ∀ x, g {x}=0)
    (hfg : ∀ C, f C≤g C) (C : Finset P) : d.cutLength f C≤d.cutLength g C := by
  apply integral_mono (d.integrable_cutAt f hf hfs C) (d.integrable_cutAt g hg hgs C)
  intro r
  simp only [cutAt]
  split_ifs
  · exact hfg C
  · rfl
end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Cuts
open MeasureTheory Hierarchy Variance
variable {P : Type u10} [Fintype P] [DecidableEq P]
lemma distance_change_charge (d : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) (x y : P) :
    |distance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) x y-
      distance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) x y|≤charge d δ p a := by
  apply (d.distance_cut_difference _ _ (tent_mass_univ p hp δ hδ) (tent_mass_singleton p δ hps)
    (tent_mass_univ a ha δ hδ) (tent_mass_singleton a δ has) x y).trans
  apply Finset.sum_le_sum
  intro C _
  apply d.cutLength_mono
  · simp only [tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero]
  · intro z; simp only [tent_mass_singleton p δ hps,tent_mass_singleton a δ has,sub_self,abs_zero]
  · simp only [cutError,tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
  · intro z; exact cutError_small p a δ hδ hps has _ (by simp)
  · intro C; exact le_add_of_nonneg_right (mul_nonneg (tent_nonneg _ _) (abs_nonneg _))

lemma root_change_charge (d : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) (y : P) :
    |rootDistance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) y-
      rootDistance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) y|≤charge d δ p a := by
  apply (d.root_cut_difference _ _ (tent_mass_univ p hp δ hδ) (tent_mass_singleton p δ hps)
    (tent_mass_univ a ha δ hδ) (tent_mass_singleton a δ has) y).trans
  apply Finset.sum_le_sum
  intro C _
  apply d.cutLength_mono
  · simp only [tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero]
  · intro z; simp only [tent_mass_singleton p δ hps,tent_mass_singleton a δ has,sub_self,abs_zero]
  · simp only [cutError,tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
  · intro z; exact cutError_small p a δ hδ hps has _ (by simp)
  · intro C; exact le_add_of_nonneg_right (mul_nonneg (tent_nonneg _ _) (abs_nonneg _))

lemma cost_le_charge (d : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) :
    cost d.allCuts (d.cutLength (fun C => tent δ (mass a C))) p a≤charge d δ p a := by
  rw [d.cost_cut_formula]
  apply Finset.sum_le_sum
  intro C _
  apply d.cutLength_mono
  · simp only [tent_mass_univ a ha δ hδ,zero_mul]
  · intro z; simp only [tent_mass_singleton a δ has,zero_mul]
  · simp only [cutError,tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
  · intro z; exact cutError_small p a δ hδ hps has _ (by simp)
  · intro C; exact le_add_of_nonneg_left (abs_nonneg _)
end WeakPinned.Cuts
noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end

-- Adapted from Erdos1087/TreeContradiction.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/TreeContradiction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: extract general results, excluding graph applications.
-/

namespace OAI

universe u1 u2 u3 u4

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
noncomputable section
noncomputable section

namespace WeakPinned.Cuts
open MeasureTheory Hierarchy Variance
open scoped BigOperators
variable {P : Type u1} {I : Type u2} [Fintype P] [DecidableEq P] [Fintype I]

omit [Fintype P] [DecidableEq P] in
lemma cost_mixture (s : Finset (Finset P)) (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0≤l C)
    (w : I → ℝ) (p : I → P → ℝ) (a : P → ℝ) (hw : ∀ i, 0≤w i) (hW : ∑ i, w i=1) :
    cost s l (fun y => ∑ i, w i*p i y) a≤∑ i, w i*cost s l (p i) a := by
  have hm (C : Finset P) : mass (fun y => ∑ i, w i*p i y) C-mass a C=
      ∑ i, w i*(mass (p i) C-mass a C) := by
    simp only [mass,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hW,one_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  unfold cost
  simp only [hm]
  calc
    _ ≤ ∑ C ∈ s, l C*∑ i, w i*|mass (p i) C-mass a C| := by
      apply Finset.sum_le_sum
      intro C hC
      apply mul_le_mul_of_nonneg_left _ (hl C hC)
      convert Finset.abs_sum_le_sum_abs (s:=Finset.univ) (fun i => w i*(mass (p i) C-mass a C)) using 1
      simp only [abs_mul,abs_of_nonneg (hw _)]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun C _ => by ring))

omit [DecidableEq P] in
lemma mass_upper (p : P → ℝ) (hp0 : ∀ x, 0≤p x) (hp : ∑ x, p x=1) (C : Finset P) : mass p C≤1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hp0 x)).trans_eq hp

omit [DecidableEq P] in
lemma cost_bound (s : Finset (Finset P)) (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0≤l C)
    (p a : P → ℝ) (hp0 : ∀ x, 0≤p x) (ha0 : ∀ x, 0≤a x)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) : cost s l p a≤∑ C ∈ s, l C := by
  apply Finset.sum_le_sum
  intro C hC
  have hh : |mass p C-mass a C|≤1 := abs_le.mpr ⟨by linarith [mass_nonneg p hp0 C,mass_upper a ha0 ha C],
    by linarith [mass_nonneg a ha0 C,mass_upper p hp0 hp C]⟩
  simpa using mul_le_mul_of_nonneg_left hh (hl C hC)

lemma projection_replacement (d d' : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) (x y : P) :
    |distance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) x y-
        rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass a C))) y|≤
      |distance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) x y-
        rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass p C))) y|+
      charge d δ p a+charge d' δ p a := by
  have h1 := distance_change_charge d δ hδ p a hp ha hps has x y
  have h2 := root_change_charge d' δ hδ p a hp ha hps has y
  let A := distance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) x y
  let B := rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass a C))) y
  let C := distance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) x y
  let D := rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass p C))) y
  change |C-A|≤charge d δ p a at h1
  change |D-B|≤charge d' δ p a at h2
  change |A-B|≤|C-D|+charge d δ p a+charge d' δ p a
  have hh1 : |A-B|≤|A-C|+|C-B| := abs_sub_le A C B
  have hh2 : |C-B|≤|C-D|+|D-B| := abs_sub_le C D B
  have hh3 : |A-C|=|C-A| := abs_sub_comm A C
  rw [hh3] at hh1
  linarith only [hh1,hh2,h1,h2]

lemma family_charge_occurrence (d : Depth P) (hn : 2≤Fintype.card P) (w : I → ℝ)
    (B : I → Finset P) (hB : ∀ i, (B i).Nonempty) (δ : ℝ) (hδ : 0≤δ)
    (hp : ∀ i x, prob (B i) x≤δ) (ha : ∀ x, prob (Finset.univ : Finset P) x≤δ) :
    (∑ i, w i*charge d δ (prob (B i)) (prob Finset.univ))=
      weightedIntegral d.mass (familyCutError w B δ) := by
  have ha1 : ∑ x, prob (Finset.univ : Finset P) x=1 := sum_prob _ (by
    apply Finset.univ_nonempty_iff.mpr
    exact Fintype.card_pos_iff.mp (by omega))
  simp only [charge_occurrence d hn δ hδ _ _ (sum_prob _ (hB _)) ha1 (hp _) ha]
  simp only [weightedIntegral,Finset.mul_sum,familyCutError]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro i _
  simp only [mass,sum_prob_cell]
  ring

/-- One coordinate of the finite tree contradiction, before arithmetic
averaging. The incoming laws are arbitrary probabilities representing the
actual conditional source law, not an independence hypothesis. -/
lemma length_upper (d d' : Depth P) (δ : ℝ) (hδ : 0≤δ)
    (a t : P → ℝ) (ρ : P → P → ℝ) (w : I → ℝ) (p : I → P → ℝ) (src : I → P)
    (ha0 : ∀ x, 0≤a x) (ht0 : ∀ y, 0≤t y) (hρ0 : ∀ y x, 0≤ρ y x) (hw : ∀ i, 0≤w i)
    (ha : ∑ x, a x=1) (ht : ∑ y, t y=1) (hρ : ∀ y, ∑ x, ρ y x=1) (hW : ∑ i, w i=1)
    (hp : ∀ i, ∑ y, p i y=1) (hp0 : ∀ i y, 0≤p i y)
    (has : ∀ x, a x≤δ) (hps : ∀ i x, p i x≤δ)
    (htm : t=fun y => ∑ i, w i*p i y)
    (hedge : ∀ F : P → P → ℝ, (∑ y, t y*∑ x, ρ y x*F x y)=∑ i, w i*∑ y, p i y*F (src i) y) :
    δ^3*(∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass a B)) C)≤
      2*Global.fiberCutDiscrepancy w p src δ d d'+
      4*(∑ i, w i*charge d δ (p i) a)+2*(∑ i, w i*charge d' δ (p i) a)+
      2*(∑ y, t y*cost d.allCuts (d.cutLength (fun B => tent δ (mass a B))) (ρ y) a) := by
  let l := d.cutLength (fun B => tent δ (mass a B))
  have hl (C) (_ : C∈d.allCuts) : 0≤l C := d.cutLength_nonneg _ (fun C => tent_nonneg _ _) C
  have hlow := d.actual_cut_fluctuation a ha0 ha (tent δ) (tent_nonneg δ) δ hδ (fun u hn => by
    apply le_antisymm _ (tent_nonneg δ u)
    by_contra hh
    have hu := tent_positive (lt_of_not_ge hh)
    exact hn ⟨hu.1.le,by linarith [hu.2]⟩)
  have hupper := iid_transfer d.allCuts d.allCuts_laminar l hl a t ρ ha0 ht0 hρ0 ha ht hρ
    (rootDistance d'.allCuts (d'.cutLength (fun B => tent δ (mass a B))))
  rw [hedge] at hupper
  have hproj : (∑ i, w i*∑ y, p i y*
      |distance d.allCuts l (src i) y-rootDistance d'.allCuts (d'.cutLength (fun B => tent δ (mass a B))) y|)≤
      Global.fiberCutDiscrepancy w p src δ d d'+∑ i, w i*charge d δ (p i) a+∑ i, w i*charge d' δ (p i) a := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left
        (projection_replacement d d' δ hδ (p i) a (hp i) ha (hps i) has (src i) y) (hp0 i y))) (hw i))
    simpa only [Global.fiberCutDiscrepancy,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul,l] using hh
  have hcost : cost d.allCuts l t a≤∑ i, w i*charge d δ (p i) a := by
    rw [htm]
    exact (cost_mixture d.allCuts l hl w p a hw hW).trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (cost_le_charge d δ hδ (p i) a (hp i) ha (hps i) has) (hw i)))
  dsimp only [l] at hupper hproj hcost
  linarith
end WeakPinned.Cuts
noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OAI

end

-- Adapted from Erdos1087/UnboundedContradiction.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/UnboundedContradiction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: extract general results, excluding graph applications.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23

section
namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable (d : Depth P)

lemma transformed_half (r : ℝ) (C : Finset P) (hC : C ∈ d.transformed r) :
    2*C.card≤Fintype.card P := by
  rw [transformed,Multiset.mem_add] at hC
  rcases hC with hC | hC
  · exact Nat.le_of_not_gt (Finset.mem_filter.mp hC).2
  · obtain ⟨B,hB,hBC⟩ := Multiset.mem_map.mp hC
    have hh := (d.mem_giants r B).mp hB
    subst C
    rw [Finset.card_compl]
    have := Finset.card_le_univ B
    omega

lemma mass_half (C : Finset P) (hC : Fintype.card P<2*C.card) : d.mass C=0 := by
  have hz (r : ℝ) : d.count r C=0 := by
    unfold count
    have hh : C ∉ d.transformed r := fun hc => hC.not_ge (d.transformed_half r C hc)
    simp [Multiset.count_eq_zero.mpr hh]
  simp [mass,hz]
end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Global
open Hierarchy
variable {P : Type u2} [Fintype P] [DecidableEq P]
variable {K : Type u3} [Field K] [NumberField K]
variable (Z : P → K) (hZ : Function.Injective Z)
lemma cellMass_half (C : Finset P) (hC : Fintype.card P<2*C.card) : cellMass Z hZ C=0 := by
  simp only [cellMass,Depth.mass_half _ C hC,MeasureTheory.integral_zero,mul_zero,Finset.sum_const_zero,add_zero]

lemma totalMass_half (Z₂ : P → K) (h₂ : Function.Injective Z₂)
    (C : Finset P) (hC : 1/2<Variance.cellProb Finset.univ C) :
    totalMass Z Z₂ hZ h₂ C=0 := by
  have hn0 : (0:ℝ)<Fintype.card P := by
    by_contra! hn
    have hz : Fintype.card P=0 := by exact_mod_cast (le_antisymm hn (Nat.cast_nonneg _))
    simp [Variance.cellProb,hz] at hC
    linarith
  have hh : Fintype.card P<2*C.card := by
    simp only [Variance.cellProb,Finset.univ_inter,Finset.card_univ] at hC
    have hl := (lt_div_iff₀ hn0).mp hC
    exact_mod_cast (show (Fintype.card P:ℝ)<2*C.card by linarith)
  simp only [totalMass,cellMass_half _ _ C hh,add_zero]
end WeakPinned.Global

noncomputable section
namespace WeakPinned.Cuts
open Hierarchy Variance
variable {P : Type u9} [Fintype P] [DecidableEq P]
lemma tent_length_occurrence (d : Depth P) (hn : 2≤Fintype.card P) (δ : ℝ) (hδ : 0≤δ)
    (has : ∀ x, prob (Finset.univ : Finset P) x≤δ) :
    (∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass (prob Finset.univ) B)) C)=
      weightedIntegral d.mass (fun C => tent δ (cellProb Finset.univ C)) := by
  have ha : ∑ x, prob (Finset.univ : Finset P) x=1 :=
    sum_prob _ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  symm
  simp only [← sum_prob_cell]
  change weightedIntegral d.mass (fun C => tent δ (mass (prob Finset.univ) C))=_
  exact d.symmetric_integral_cut_sum hn _ (fun C hC => tent_zero_left (mass_small _ δ hδ has C hC))
    (fun C => by rw [mass_complement _ ha,tent_symm])
end WeakPinned.Cuts

namespace WeakPinned.Global
open Hierarchy Variance Cuts MeasureTheory
open scoped BigOperators
variable {P : Type u10} [Fintype P] [DecidableEq P]
variable {K : Type u11} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

lemma average_swap (f : Depth P → Depth P → ℝ) :
    average Z₂ Z₁ h₂ h₁ f=average Z₁ Z₂ h₁ h₂ (fun d d' => f d' d) := by
  classical
  unfold average placeUnion
  rw [Finset.union_comm (badPlaces Z₂ h₂)]

omit [NumberField K] in
include h₁ in
lemma integrable_weighted_left (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    AverageIntegrable Z₁ Z₂ (fun d _ => weightedIntegral d.mass f) := by
  intro v
  apply integrable_finsetSum
  intro C _
  exact (integrable_mass_left Z₁ Z₂ h₁ hn C v).mul_const (f C)

omit [NumberField K] in
include h₂ in
lemma integrable_weighted_right (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    AverageIntegrable Z₁ Z₂ (fun _ d' => weightedIntegral d'.mass f) := by
  intro v
  apply integrable_finsetSum
  intro C _
  exact (integrable_mass_right Z₁ Z₂ h₂ hn C v).mul_const (f C)

lemma average_weighted_left (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (fun d _ => weightedIntegral d.mass f)=weightedIntegral (cellMass Z₁ h₁) f := by
  simp only [weightedIntegral,mul_comm _ (f _)]
  rw [average_sum Z₁ Z₂ h₁ h₂ _ (fun C v => (integrable_mass_left Z₁ Z₂ h₁ hn C v).const_mul (f C))]
  simp_rw [average_mul,average_mass_left Z₁ Z₂ h₁ h₂ hn]

lemma average_weighted_right (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (fun _ d' => weightedIntegral d'.mass f)=weightedIntegral (cellMass Z₂ h₂) f := by
  simp only [weightedIntegral,mul_comm _ (f _)]
  rw [average_sum Z₁ Z₂ h₁ h₂ _ (fun C v => (integrable_mass_right Z₁ Z₂ h₂ hn C v).const_mul (f C))]
  simp_rw [average_mul,average_mass_right Z₁ Z₂ h₁ h₂ hn]

def localTotalIntegral (f : Finset P → ℝ) (d d' : Depth P) : ℝ :=
  weightedIntegral d.mass f+weightedIntegral d'.mass f

omit [NumberField K] in
include h₁ h₂ in
lemma integrable_total_integral (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    AverageIntegrable Z₁ Z₂ (localTotalIntegral f) := fun v =>
  (integrable_weighted_left Z₁ Z₂ h₁ hn f v).add (integrable_weighted_right Z₁ Z₂ h₂ hn f v)

lemma average_total_integral (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (localTotalIntegral f)=weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) f := by
  change average Z₁ Z₂ h₁ h₂ (fun d d' => weightedIntegral d.mass f+weightedIntegral d'.mass f)=_
  rw [average_add Z₁ Z₂ h₁ h₂ (integrable_weighted_left Z₁ Z₂ h₁ hn f)
    (integrable_weighted_right Z₁ Z₂ h₂ hn f),average_weighted_left Z₁ Z₂ h₁ h₂ hn,
    average_weighted_right Z₁ Z₂ h₁ h₂ hn]
  simp only [weightedIntegral,totalMass,add_mul,Finset.sum_add_distrib]

end WeakPinned.Global

end
end
end OAI

end

-- Adapted from Erdos1087/Sampling.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
/-- Uniform targets in rich shells with their true shell weights. The incoming
mixture may be different. Its total variation error is measured explicitly. -/
structure Sampling (V J : Type*) [DecidableEq V] where
  source : J → V
  targets : J → Finset V
  fiberWeight : J → ℝ
  fiberWeight_nonneg : ∀ j, 0 ≤ fiberWeight j
  no_loop : ∀ j, source j ∉ targets j
  nonempty : ∀ j, (targets j).Nonempty
  Inc : Type
  fin : Fintype Inc
  axes : @AxisFamily V Inc fin _

instance {V J : Type*} [DecidableEq V] (G : Sampling V J) : Fintype G.Inc := G.fin

namespace Sampling
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (G : Sampling V J)

def Normalized : Prop := (∑ j, G.fiberWeight j) = 1

omit [Fintype V] in
lemma sum_fiberWeight (h : G.Normalized) : ∑ j, G.fiberWeight j = 1 := h

def law (h : G.Normalized) : ShellLaw V J where
  w := G.fiberWeight
  p j := prob (G.targets j)
  x := G.source
  nn := G.fiberWeight_nonneg
  total := h
  pos _ _ := prob_pos _ _
  unit j := sum_prob _ (G.nonempty j)
  off j := by simp [prob,G.no_loop]

abbrev edgeLaw := OAI.WeakPinned.SmallFiber.edgeLaw G.fiberWeight
  (fun j => prob (G.targets j)) G.source

def incomingWeight (y : V) : ℝ := ∑ j, G.fiberWeight j * prob (G.targets j) y

def conditionalSource (y x : V) : ℝ :=
  if G.incomingWeight y = 0 then prob univ x else G.edgeLaw x y / G.incomingWeight y

abbrev retainedSet := G.axes.L
abbrev retainedWeight := G.axes.w

def loss : ℝ := ∑ y, ∑ x, |G.edgeLaw x y - G.axes.joint x y|

lemma loss_nn : 0 ≤ G.loss := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype V] in
lemma edgeLaw_nonneg (x y : V) : 0 ≤ G.edgeLaw x y := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (G.fiberWeight_nonneg j) (prob_pos _ _)
  · exact le_rfl

lemma sum_edgeLaw (hG : G.Normalized) : ∑ x, ∑ y, G.edgeLaw x y = 1 :=
  (G.law hG).joint_total

omit [Fintype V] in
lemma edgeLaw_diag (x : V) : G.edgeLaw x x = 0 :=
  OAI.WeakPinned.SmallFiber.edgeLaw_diag _ _ _ (fun j => by simp [prob,G.no_loop]) x

omit [Fintype V] in
lemma incomingWeight_nonneg (y : V) : 0 ≤ G.incomingWeight y :=
  sum_nonneg fun j _ => mul_nonneg (G.fiberWeight_nonneg j) (prob_pos _ _)

omit [Fintype V] in
lemma incoming_repr : G.incomingWeight = fun y => ∑ j, G.fiberWeight j * prob (G.targets j) y := rfl

lemma col_sum (y : V) : ∑ x, G.edgeLaw x y = G.incomingWeight y := by
  unfold edgeLaw OAI.WeakPinned.SmallFiber.edgeLaw
  rw [sum_comm]
  simp [incomingWeight]

lemma sum_incomingWeight (hG : G.Normalized) : ∑ y, G.incomingWeight y = 1 := by
  simp_rw [← G.col_sum]
  rw [sum_comm,G.sum_edgeLaw hG]

lemma conditionalSource_nonneg (y x : V) : 0 ≤ G.conditionalSource y x := by
  rw [conditionalSource]
  split
  · exact prob_pos _ _
  · exact div_nonneg (G.edgeLaw_nonneg _ _) (G.incomingWeight_nonneg _)

lemma conditionalSource_sum (hn : 2 ≤ Fintype.card V) (y : V) :
    ∑ x, G.conditionalSource y x = 1 := by
  by_cases he : G.incomingWeight y = 0
  · simp only [conditionalSource,he,ite_true]
    exact sum_prob _ (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  · simp only [conditionalSource,he,ite_false,← sum_div,G.col_sum,div_self he]

lemma sampling_conditional (x y : V) :
    G.incomingWeight y * G.conditionalSource y x = G.edgeLaw x y := by
  rw [conditionalSource]
  split
  · rename_i h
    have hh := single_le_sum (f:=fun a => G.edgeLaw a y)
      (fun a _ => G.edgeLaw_nonneg a y) (mem_univ x)
    rw [G.col_sum,h] at hh
    rw [h,zero_mul]
    exact le_antisymm (G.edgeLaw_nonneg x y) hh
  · exact mul_div_cancel₀ _ ‹G.incomingWeight y ≠ 0›

lemma incoming_eval (F : V → V → ℝ) :
    (∑ y, G.incomingWeight y * ∑ x, G.conditionalSource y x * F x y) =
      ∑ j, G.fiberWeight j * ∑ y, prob (G.targets j) y * F (G.source j) y := by
  simp only [mul_sum,← mul_assoc,G.sampling_conditional]
  rw [sum_comm]
  simpa only [mul_sum,← mul_assoc] using
    ShellLaw.edge_expectation G.fiberWeight (fun j => prob (G.targets j)) G.source F

omit [Fintype J] in
lemma mark_eval (f : V → ℝ) (y : V) :
    ∑ x, G.axes.joint x y * f x =
      ∑ i, (G.axes.w i * prob (G.axes.R i) y) * ∑ x, prob (G.axes.L i) x * f x := by
  unfold AxisFamily.joint prodLaw
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

omit [Fintype J] in
lemma mark_bound (f : V → ℝ) :
    (∑ y, |∑ x, G.axes.joint x y * f x|) ≤
      ∑ i, G.retainedWeight i * |∑ x, prob (G.retainedSet i) x * f x| := by
  simp_rw [G.mark_eval]
  refine (sum_le_sum fun y _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [abs_mul,abs_of_nonneg (G.axes.nn _),abs_of_nonneg (prob_pos _ _),← sum_mul,
    ← mul_sum, G.axes.right_sum,mul_one]
  exact le_rfl

lemma variation (f : V → ℝ) {H : ℝ} (hf : ∀ x, |f x| ≤ H) :
    (∑ y, G.incomingWeight y * |∑ x, G.conditionalSource y x * f x|) ≤
      (∑ i, G.retainedWeight i * |∑ x, prob (G.retainedSet i) x * f x|) + H * G.loss := by
  refine le_trans ?_ (add_le_add (G.mark_bound f) le_rfl)
  rw [loss,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have habs (a : ℝ) : G.incomingWeight y * |a| = |G.incomingWeight y * a| := by
    rw [abs_mul,abs_of_nonneg (G.incomingWeight_nonneg y)]
  rw [habs,mul_sum,add_comm,← sub_le_iff_le_add]
  simp only [← mul_assoc,G.sampling_conditional]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm H]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

lemma centered (hn : 2 ≤ Fintype.card V) (f : V → ℝ) {a H : ℝ} (hf : ∀ x, |f x-a| ≤ H) :
    (∑ y, G.incomingWeight y * |(∑ x, G.conditionalSource y x * f x)-a|) ≤
      (∑ i, G.retainedWeight i * |(∑ x, prob (G.retainedSet i) x * f x)-a|) + H * G.loss := by
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,G.conditionalSource_sum hn,
    retainedSet,G.axes.left_sum,one_mul] using G.variation (fun x => f x-a) hf

omit [Fintype V] [Fintype J] in
lemma retainedWeight_nonneg (i : G.Inc) : 0 ≤ G.retainedWeight i := G.axes.nn i
omit [Fintype V] [Fintype J] in
lemma sum_retainedWeight : ∑ i, G.retainedWeight i = 1 := G.axes.total
omit [Fintype V] [Fintype J] in
lemma retainedNonempty (i : G.Inc) : (G.retainedSet i).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (G.axes.L2 i))

end Sampling
end
end Erdos1087

end

-- Adapted from Erdos1087/Transport.lean
section

/-
Adapted in part from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/TreeContradiction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use an incoming mixture with explicit total variation error.
-/
/-
Adapted in part from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/UnboundedContradiction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: apply the two-coordinate argument to weighted sampling.
-/

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
namespace Sampling
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (G : Sampling V J)
open OAI.WeakPinned OAI.WeakPinned.Hierarchy OAI.WeakPinned.Cuts OAI.WeakPinned.Global

lemma cost_approx (s : Finset (Finset V)) (l : Finset V → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C)
    (hn : 2 ≤ Fintype.card V) :
    (∑ y, G.incomingWeight y * cost s l (G.conditionalSource y) (prob univ)) ≤
      (∑ i, G.retainedWeight i * cost s l (prob (G.retainedSet i)) (prob univ)) +
      G.loss*(∑ C ∈ s, l C) := by
  have h (C : Finset V) :
      (∑ y, G.incomingWeight y *
        |mass (G.conditionalSource y) C - mass (prob univ) C|) ≤
        (∑ i, G.retainedWeight i * |mass (prob (G.retainedSet i)) C - mass (prob univ) C|) +
        G.loss := by
    have h0 : 0 ≤ mass (prob univ) C := sum_nonneg fun x _ => prob_pos _ _
    have h1 : mass (prob univ) C ≤ 1 := by
      rw [mass,sum_prob_cell]
      exact cellProb_le_one _ _
    have hu := G.centered hn (bit C) (a := mass (prob univ) C)
      (show ∀ x, |bit C x - mass (prob univ) C| ≤ 1 by
        intro x
        rw [abs_le]
        constructor <;> linarith [(bit_bounds C x).1,(bit_bounds C x).2])
    simpa only [sum_bit,one_mul,mass] using hu
  have hh := sum_le_sum (s:=s) fun C hc => mul_le_mul_of_nonneg_left (h C) (hl C hc)
  simp only [mul_add,sum_add_distrib,← sum_mul] at hh
  simp only [cost,mul_sum,mul_left_comm (G.incomingWeight _) (l _),
    mul_left_comm (G.retainedWeight _) (l _)]
  rw [sum_comm,sum_comm (s:=univ (α:=G.Inc)),← mul_sum,mul_comm G.loss]
  simpa only [mul_sum] using hh

lemma retained_cost (D : Depth V) (δ : ℝ) (hδ : 0 ≤ δ)
    (has : ∀ x, prob (univ : Finset V) x ≤ δ)
    (hrs : ∀ i x, prob (G.retainedSet i) x ≤ δ) (hrn : ∀ i, (G.retainedSet i).Nonempty)
    (hn : 2 ≤ Fintype.card V) :
    (∑ y, G.incomingWeight y *
      cost D.allCuts (D.cutLength (fun B => tent δ (mass (prob univ) B)))
        (G.conditionalSource y) (prob univ)) ≤
      (∑ i, G.retainedWeight i * charge D δ (prob (G.retainedSet i)) (prob univ)) +
      G.loss*(∑ C ∈ D.allCuts, D.cutLength (fun B => tent δ (mass (prob univ) B)) C) := by
  have ha : ∑ x, prob (univ : Finset V) x=1 :=
    sum_prob _ (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  refine (G.cost_approx D.allCuts _ (fun C _ =>
    D.cutLength_nonneg _ (fun _ => tent_nonneg _ _) C) hn).trans ?_
  refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (cost_le_charge D δ hδ _ _ (sum_prob _ (hrn i)) ha (hrs i) has)
    (G.retainedWeight_nonneg i)

lemma graph_length_upper (d d' : Depth V) (δ : ℝ) (hδ : 0≤δ)
    (hn : 2≤Fintype.card V) (hG : G.Normalized)
    (has : ∀ x, prob (Finset.univ : Finset V) x≤δ)
    (hps : ∀ e x, prob (G.targets e) x≤δ) (hpn : ∀ e, (G.targets e).Nonempty)
    (hrs : ∀ y x, prob (G.retainedSet y) x≤δ) (hrn : ∀ y, (G.retainedSet y).Nonempty) :
    δ^3*(∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass (prob Finset.univ) B)) C)≤
      2*Global.fiberCutDiscrepancy G.fiberWeight (fun e => prob (G.targets e)) G.source δ d d'+
      4*(∑ e, G.fiberWeight e*charge d δ (prob (G.targets e)) (prob Finset.univ))+
      2*(∑ e, G.fiberWeight e*charge d' δ (prob (G.targets e)) (prob Finset.univ))+
      2*(∑ y, G.retainedWeight y*charge d δ (prob (G.retainedSet y)) (prob Finset.univ))+
      2*G.loss*(∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass (prob Finset.univ) B)) C) := by
  have ha : ∑ x, prob (Finset.univ : Finset V) x=1 :=
    sum_prob _ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  have hh := length_upper d d' δ hδ (prob Finset.univ) G.incomingWeight G.conditionalSource G.fiberWeight
    (fun e => prob (G.targets e)) G.source (prob_pos _) G.incomingWeight_nonneg G.conditionalSource_nonneg
    G.fiberWeight_nonneg ha (G.sum_incomingWeight hG) (G.conditionalSource_sum hn) (G.sum_fiberWeight hG)
    (fun e => sum_prob _ (hpn e)) (fun e => prob_pos _) has hps G.incoming_repr G.incoming_eval
  have hc := G.retained_cost d δ hδ has hrs hrn hn
  linarith

lemma two_length_upper (d d' : Depth V) (δ : ℝ) (hδ : 0≤δ)
    (hn : 2≤Fintype.card V) (hG : G.Normalized)
    (has : ∀ x, prob (Finset.univ : Finset V) x≤δ)
    (hps : ∀ e x, prob (G.targets e) x≤δ) (hpn : ∀ e, (G.targets e).Nonempty)
    (hrs : ∀ y x, prob (G.retainedSet y) x≤δ) (hrn : ∀ y, (G.retainedSet y).Nonempty) :
    δ^3*localTotalIntegral (fun C => tent δ (cellProb Finset.univ C)) d d'≤
      2*(fiberCutDiscrepancy G.fiberWeight (fun e => prob (G.targets e)) G.source δ d d'+
        fiberCutDiscrepancy G.fiberWeight (fun e => prob (G.targets e)) G.source δ d' d)+
      6*localTotalIntegral (familyCutError G.fiberWeight G.targets δ) d d'+
      2*localTotalIntegral (familyCutError (G.retainedWeight) (G.retainedSet) δ) d d'+
      2*G.loss*localTotalIntegral (fun C => tent δ (cellProb Finset.univ C)) d d' := by
  have h1 := G.graph_length_upper d d' δ hδ hn hG has hps hpn hrs hrn
  have h2 := G.graph_length_upper d' d δ hδ hn hG has hps hpn hrs hrn
  simp only [tent_length_occurrence _ hn δ hδ has,
    family_charge_occurrence _ hn G.fiberWeight G.targets hpn δ hδ hps has,
    family_charge_occurrence _ hn (G.retainedWeight) (G.retainedSet) hrn δ hδ hrs has] at h1 h2
  dsimp only [localTotalIntegral]
  linarith

variable {K : Type*} [Field K] [NumberField K]
variable (Z₁ Z₂ : V → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

lemma arithmetic_length_upper (t : J → K) (ht : ∀ e y, y∈G.targets e →
      (Z₁ (G.source e)-Z₁ y)*(Z₂ (G.source e)-Z₂ y)=t e)
    (δ : ℝ) (hδ : 0≤δ) (hn : 2≤Fintype.card V) (hG : G.Normalized)
    (has : ∀ x, prob (Finset.univ : Finset V) x≤δ)
    (hps : ∀ e x, prob (G.targets e) x≤δ) (hpn : ∀ e, (G.targets e).Nonempty)
    (hrs : ∀ y x, prob (G.retainedSet y) x≤δ) (hrn : ∀ y, (G.retainedSet y).Nonempty) :
    δ^3*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (fun C => tent δ (cellProb Finset.univ C))≤
      48+6*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (familyCutError G.fiberWeight G.targets δ)+
      2*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (familyCutError (G.retainedWeight) (G.retainedSet) δ)+
      2*G.loss*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (fun C => tent δ (cellProb Finset.univ C)) := by
  have hL := integrable_total_integral Z₁ Z₂ h₁ h₂ hn (fun C => tent δ (cellProb Finset.univ C))
  have hF := integrable_total_integral Z₁ Z₂ h₁ h₂ hn (familyCutError G.fiberWeight G.targets δ)
  have hR := integrable_total_integral Z₁ Z₂ h₁ h₂ hn (familyCutError (G.retainedWeight) (G.retainedSet) δ)
  have hp := fun e => sum_prob (G.targets e) (hpn e)
  have hD := fiber_cut_discrepancy_integrable Z₁ Z₂ h₁ h₂ G.fiberWeight (fun e => prob (G.targets e)) G.source hp δ hδ hps
  have hD' := fiber_cut_discrepancy_integrable Z₂ Z₁ h₂ h₁ G.fiberWeight (fun e => prob (G.targets e)) G.source hp δ hδ hps
  have hh := average_mono Z₁ Z₂ h₁ h₂ (fun v => (hL v).const_mul (δ^3))
    (fun v => (((((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6)).add
      ((hR v).const_mul 2)).add ((hL v).const_mul (2*G.loss)))
    (fun d d' => G.two_length_upper d d' δ hδ hn hG has hps hpn hrs hrn)
  rw [average_add Z₁ Z₂ h₁ h₂
    (fun v => ((((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6)).add ((hR v).const_mul 2))
    (fun v => (hL v).const_mul (2*G.loss))] at hh
  rw [average_add Z₁ Z₂ h₁ h₂
    (fun v => (((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6))
    (fun v => (hR v).const_mul 2)] at hh
  rw [average_add Z₁ Z₂ h₁ h₂
    (fun v => ((hD v).add (hD' v)).const_mul 2) (fun v => (hF v).const_mul 6)] at hh
  simp only [average_mul] at hh
  have hpx (e) : prob (G.targets e) (G.source e)=0 := by simp [prob,G.no_loop e]
  have hte (e) (z) (hz : prob (G.targets e) z≠0) :
      (Z₁ (G.source e)-Z₁ z)*(Z₂ (G.source e)-Z₂ z)=t e := by
    apply ht
    by_contra h
    exact hz (by simp [prob,h])
  have hd := arithmetic_fiber_cut Z₁ Z₂ h₁ h₂ G.fiberWeight (fun e => prob (G.targets e)) G.source t
    G.fiberWeight_nonneg (G.sum_fiberWeight hG) (fun e => prob_pos (G.targets e)) hp hpx hte δ hδ hps
  have hd' := arithmetic_fiber_cut Z₂ Z₁ h₂ h₁ G.fiberWeight (fun e => prob (G.targets e)) G.source t
    G.fiberWeight_nonneg (G.sum_fiberWeight hG) (fun e => prob_pos (G.targets e)) hp hpx
    (fun e z hz => by rw [mul_comm]; exact hte e z hz) δ hδ hps
  rw [average_swap] at hd'
  rw [average_add Z₁ Z₂ h₁ h₂ hD (fun v => hD' v)] at hh
  simp only [average_total_integral Z₁ Z₂ h₁ h₂ hn] at hh
  linarith

end Sampling
end
end Erdos1087

end

-- Adapted from Erdos1087/Frame.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
open OAI.WeakPinned OAI.WeakPinned.Cuts

namespace Model
variable {δ b d M : ℝ} (m : Model δ b)

/-- The three laws are the marked axis law, the full shell law and the
rich-shell law. Marginal domination and total variation suffice. -/
structure Frame {J U : Type} [Fintype J] [Fintype U]
    (G : Sampling m.Q U) (S : ShellLaw m.Q J) (d M : ℝ) : Prop where
  full : m.Admissible G.axes S d M
  norm : G.Normalized
  size : ∀ i, 2 ≤ #(G.targets i)
  large : ∀ i, (Fintype.card m.Q:ℝ)^d ≤ #(G.targets i)
  marginal : ∀ x, (∑ y, G.edgeLaw x y) + (∑ y, G.edgeLaw y x) ≤ M * prob univ x
  loss : G.loss ≤ M * decay (Fintype.card m.Q) d
  radii : ∃ t : U → m.K, ∀ i y, y ∈ G.targets i →
    (m.Z₁ (G.source i)-m.Z₁ y)*(m.Z₂ (G.source i)-m.Z₂ y) = t i

lemma N2 : 2 ≤ Fintype.card m.Q := (by decide : 2 ≤ 256).trans m.population

lemma Npos : 0 < Fintype.card m.Q := (by decide : 0 < 2).trans_le m.N2

lemma W₂_le : m.W₂ ≤ m.scale := by unfold scale; linarith [m.mean_nonneg]

def length (r : ℝ) := weightedIntegral m.weight (fun C => tent r (cellProb univ C))

lemma length_nn (r : ℝ) : 0 ≤ m.length r :=
  sum_nonneg fun C _ => mul_nonneg (m.weight_nonneg C) (tent_nonneg _ _)

lemma half_weight (C : Finset m.Q) (h : 1/2 < cellProb univ C) : m.weight C = 0 := by
  let _ := m.field
  exact Global.totalMass_half m.Z₁ m.inj₁ m.Z₂ m.inj₂ C h

lemma balanced (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) :
    m.W₂ ≤ m.small (2*r*Fintype.card m.Q) + (1/r)*m.length r := by
  unfold W₂ small length weightedIntegral
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  rw [mul_left_comm (1/r),← mul_add]
  by_cases hh : 1/2 < cellProb univ C
  · rw [m.half_weight C hh,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (m.weight_nonneg C)
  dsimp only
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (tent_nonneg _ _))
  · rename_i hc
    rw [zero_add]
    have hN : 0 < (Fintype.card m.Q:ℝ) := by exact_mod_cast m.Npos
    have h1 : 2*r ≤ cellProb univ C := by
      rw [cellProb,univ_inter,card_univ,le_div_iff₀ hN]
      exact le_of_not_ge hc
    have h2 : 2 ≤ #C ∨ #C ≤ 1 := by omega
    have hl : pairCell univ C ≤ 1 := by
      rcases h2 with h2|h2
      · exact (uniform_pair_comparison _ h2).2.trans
          (pow_le_one₀ (cellProb_nonneg _ _) (cellProb_le_one _ _))
      · rw [singleton_pairCell _ _ h2]
        norm_num
    refine hl.trans ?_
    rw [one_div,inv_mul_eq_div,one_le_div hr]
    exact tent_lower h1 (by linarith)

end Model

namespace Model.Frame

variable {δ b d M : ℝ} {m : Model δ b} {J U : Type}
    [Fintype J] [Fintype U] {G : Sampling m.Q U} {S : ShellLaw m.Q J}
    (p : m.Frame G S d M)
include p

lemma out : Family G.fiberWeight G.targets d M := by
  refine ⟨G.fiberWeight_nonneg,p.norm,p.size,p.large,?_⟩
  intro x
  change G.incomingWeight x ≤ _
  rw [← G.col_sum]
  exact (le_add_of_nonneg_left (sum_nonneg fun y _ => G.edgeLaw_nonneg x y)).trans (p.marginal x)

lemma inc : Family G.retainedWeight G.retainedSet d M := by
  refine ⟨G.retainedWeight_nonneg,G.sum_retainedWeight,G.axes.L2,p.full.reg.left,?_⟩
  intro x
  have he := p.full.reg.marg x
  rw [G.axes.marginals] at he
  refine le_trans (sum_le_sum fun i _ => ?_) he
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (prob_pos _ _)) (G.axes.nn i)

lemma balance (T : ℝ) (hT : 1 ≤ T) :
    m.scale ≤ 17 + (12+2*M)*m.W₂ +
      4*weightedIntegral m.weight (varianceCell G.fiberWeight G.targets T) +
      4*decay (Fintype.card m.Q) d*M*m.meanPotential := by
  let _ := m.field
  obtain ⟨t,ht⟩ := p.radii
  have hp := decay_pos m.Npos d
  have hu := Global.arithmetic_potential_fiber_bound m.Z₁ m.Z₂ m.inj₁ m.inj₂ m.N2
    G.fiberWeight G.targets G.source t T M (2*decay (Fintype.card m.Q) d) G.fiberWeight_nonneg
    p.norm hT (by positivity) p.size p.out.atoms G.no_loop p.out.dom ht
  change (∑ y, G.incomingWeight y * m.potential y) ≤
    4*weightedIntegral m.weight (varianceCell G.fiberWeight G.targets T) +
    8*m.W₂ + 2*(2*decay (Fintype.card m.Q) d)*M*m.meanPotential +
    weightedIntegral m.weight (squares G.edgeLaw) + 16 at hu
  have hl := sum_le_sum (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_left (m.point_lower y) (G.incomingWeight_nonneg y)
  rw [← sum_mul,G.sum_incomingWeight p.norm,one_mul] at hl
  have he := m.uniform_control G.edgeLaw M G.edgeLaw_diag (G.sum_edgeLaw p.norm) p.marginal
  unfold scale
  linarith

lemma length_bound {r : ℝ} (hr : 0 < r) (hk : decay (Fintype.card m.Q) d ≤ r) :
    r^3*m.length r ≤ 48 +
      6*weightedIntegral m.weight (familyCutError G.fiberWeight G.targets r) +
      2*weightedIntegral m.weight (familyCutError G.retainedWeight G.retainedSet r) +
      2*G.loss*m.length r := by
  let _ := m.field
  obtain ⟨t,ht⟩ := p.radii
  have has (x : m.Q) : prob univ x ≤ r := by
    have hn : 1 ≤ (Fintype.card m.Q:ℝ) := by exact_mod_cast m.Npos
    have hx : (Fintype.card m.Q:ℝ)^d ≤ (Fintype.card m.Q:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn p.full.reg.small).trans_eq (Real.rpow_one _)
    simp only [prob,mem_univ,ite_true,card_univ]
    exact (reciprocal_card m.Npos hx).trans hk
  exact G.arithmetic_length_upper m.Z₁ m.Z₂ m.inj₁ m.inj₂ t ht r hr.le m.N2 p.norm
    has (fun i x => (p.out.atom_prob i x).trans hk) G.nonempty
    (fun i x => (p.inc.atom_prob i x).trans hk) G.retainedNonempty

end Model.Frame
end
end Erdos1087

end

-- Adapted from Erdos1087/TentRates.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
open OAI.WeakPinned.Cuts

theorem eventual_small_fixed {d M ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/4 ∧ ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      m.small (2*r*n) / m.scale < ε := by
  have hM : 0 < M := by linarith
  let z := ε / (32*M^2)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨η,hη,hq⟩ := eventual_small_axis δ b hd hd' hm hz
  let r := min (η/4) (1/4)
  have hr : 2*r < η := by have ha : r ≤ η/4 := min_le_left _ _; linarith
  refine ⟨r,by unfold r; positivity,min_le_right _ _,?_⟩
  have hh := (atom_lim M).const_mul (8*M+4*M/η)
  rw [mul_zero] at hh
  filter_upwards [hq,eventual_large_test δ b hd hd' hm hη hz,
    hh.eventually (gt_mem_nhds hz),
    (atom_lim M).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n h1 h2 h3 h5
  intro m I J iI iJ A S h hcard
  subst n
  have hn : 0 < (Fintype.card m.Q:ℝ) := by
    exact_mod_cast (by have := m.population; omega : 0 < Fintype.card m.Q)
  refine (m.split_small A h.reg h5.le hη
    (show 2*r*Fintype.card m.Q < η * Fintype.card m.Q by
      exact mul_lt_mul_of_pos_right hr hn)).trans_lt ?_
  have hb : 8*M^2*(z+z+z) < ε := by
    have heq : z*(32*M^2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  exact lt_trans (mul_lt_mul_of_pos_left (add_lt_add
    (add_lt_add (h1 m I J A S h rfl) (h2 m I J A S h rfl)) h3) (by positivity)) hb

lemma eventual_cut_error {d M r ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      ∀ (I : Type) [Fintype I] (w : I → ℝ) (B : I → Finset m.Q), Family w B d M →
        weightedIntegral m.weight (familyCutError w B r) ≤ ε * m.scale := by
  let z := ε*r^2/16
  let K := 1/z+4/r^2
  have hz : 0 < z := by unfold z; positivity
  have hK : 0 < K := by unfold K; positivity
  have hM : 0 < M := by linarith
  have hu := eventual_family δ b hd hd' hm hM (show 0 < ε/(2*K) by positivity)
  filter_upwards [hu,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/r)),
    (decay_lim hd).eventually (gt_mem_nhds (half_pos hr)),
    (decay_lim (half_pos hd)).eventually (gt_mem_nhds (half_pos hr))]
    with n hn hg hk ht
  intro m U J iU iJ G S p hcard I iI w B f
  subst n
  have hN : 0 < (Fintype.card m.Q:ℝ) := by exact_mod_cast m.Npos
  have h1 := hn m G.Inc J G.axes S p.full rfl I w B f
  have h2 : K * weightedIntegral m.weight (varianceCell w B (cutoff (Fintype.card m.Q) (d/2))) ≤
      ε/2 * m.scale := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp h1
    rw [Model.avg,div_mul_eq_mul_div,div_lt_iff₀ m.scale_pos] at hh
    linarith
  have ht' : cutoff (Fintype.card m.Q) (d/2) < r*Fintype.card m.Q/2 := by
    rw [cutoff,show r * (Fintype.card m.Q:ℝ) / 2 = r/2*Fintype.card m.Q by ring]
    exact mul_lt_mul_of_pos_right ht hN
  have hg' : 4 ≤ r * (Fintype.card m.Q:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp hg
  have hk' : 2*decay (Fintype.card m.Q) d ≤ r := by linarith
  have hb := weighted_cut_approximation m.weight m.weight_nonneg w B _ r z f.nn f.total.le
    hr hz hg' ht' (fun i => (f.atoms i).trans hk')
  have hmul : 8*z/r^2 = ε/2 := by unfold z; field_simp; ring
  rw [hmul] at hb
  change _ ≤ ε/2*m.W₂ + K*_ at hb
  linarith [mul_le_mul_of_nonneg_left m.W₂_le he.le]

lemma eventual_length {d M r ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      r^3 * m.length r ≤ 96 + 16*ε*m.scale := by
  have hl := (decay_lim hd).const_mul M
  rw [mul_zero] at hl
  filter_upwards [eventual_cut_error δ b hd hd' hm hr he,
    (decay_lim hd).eventually (gt_mem_nhds hr),
    hl.eventually (gt_mem_nhds (show 0 < r^3/4 by positivity))] with n hc hk hs
  intro m U J iU iJ G S p hcard
  subst n
  have h1 := hc m U J G S p rfl U _ _ p.out
  have h2 := hc m U J G S p rfl G.Inc _ _ p.inc
  have h3 := p.loss.trans hs.le
  have hb := p.length_bound hr hk.le
  linarith [mul_le_mul_of_nonneg_right h3 (m.length_nn r)]

theorem eventual_overlap {d M ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      m.W₂ ≤ B + ε*m.scale := by
  obtain ⟨r,hr,hr',hs⟩ := eventual_small_fixed δ b hd hd' hm (half_pos he)
  refine ⟨96/r^4,by positivity,?_⟩
  filter_upwards [hs,eventual_length δ b hd hd' hm hr
    (show 0 < ε*r^4/32 by positivity)] with n h1 h2
  intro m U J iU iJ G S p hcard
  subst n
  have hsmall := (div_lt_iff₀ m.scale_pos).mp (h1 m G.Inc J G.axes S p.full rfl)
  have hl := h2 m U J G S p rfl
  have hpart : (1/r)*m.length r ≤ 96/r^4 + ε/2*m.scale := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr]
    have h4 : 96/r^4 * r * r^3 = 96 := by field_simp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < r^3)
    linarith
  linarith [m.balanced r hr hr']

/-- The unbounded scale alternative is excluded uniformly. -/
theorem eventual_bounded {d M : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      m.scale ≤ C := by
  let K := 12+2*M
  have hK : 0 < K := by unfold K; linarith
  have hM : 0 < M := by linarith
  obtain ⟨B,hB,ho⟩ := eventual_overlap δ b hd hd' hm (show 0 < 1/(4*K) by positivity)
  refine ⟨34+2*K*B,by positivity,?_⟩
  filter_upwards [ho,eventual_family δ b hd hd' hm hM
    (show (0:ℝ) < 1/32 by norm_num),
    (decay_lim hd).eventually (gt_mem_nhds (show 0 < 1/(32*M) by positivity)),
    (cutoff_lim (by linarith : d/2 < 1)).eventually (eventually_ge_atTop 1)] with n h1 h2 h3 h4
  intro m U J iU iJ G S p hcard
  subst n
  have hl := h1 m U J G S p rfl
  have hq := mul_le_mul_of_nonneg_left hl hK.le
  rw [mul_add,← mul_assoc K (1/(4*K)),show K*(1/(4*K)) = 1/4 by field_simp] at hq
  have hv := (div_lt_iff₀ m.scale_pos).mp (h2 m G.Inc J G.axes S p.full rfl U _ _ p.out)
  have hh := (lt_div_iff₀ (by positivity : 0 < 32*M)).mp h3
  have hu := mul_le_mul_of_nonneg_right hh.le m.mean_nonneg
  have hb := p.balance _ h4
  unfold K at hq ⊢
  linarith [m.mean_le_scale]

end
end Erdos1087

end

-- Adapted from Erdos1087/FiniteLaw.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/FiniteLaw.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open scoped BigOperators Topology ENNReal
open Filter MeasureTheory
namespace WeakPinned.Bounded

variable {I : Type u1} {X : Type u2} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X]

def finiteLaw (w : I → ℝ) (U : I → X) : Measure X :=
  ∑ i,ENNReal.ofReal (w i) • Measure.dirac (U i)

omit [MeasurableSingletonClass X] in
lemma finiteLaw_univ (w : I → ℝ) (U : I → X) (hw : ∀ i,0≤ w i) :
    finiteLaw w U Set.univ=ENNReal.ofReal (∑ i,w i) := by
  simp [finiteLaw,Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]

omit [MeasurableSingletonClass X] in
lemma finiteLaw_probability (w : I → ℝ) (U : I → X)
    (hw : ∀ i,0≤ w i) (hW : ∑ i,w i=1) : IsProbabilityMeasure (finiteLaw w U) := by
  constructor
  rw [finiteLaw_univ w U hw,hW,ENNReal.ofReal_one]

lemma integral_finiteLaw (w : I → ℝ) (U : I → X) (hw : ∀ i,0≤ w i) (f : X → ℝ) :
    ∫ x,f x ∂ finiteLaw w U=∑ i,w i*f (U i) := by
  rw [finiteLaw,integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw _),smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma finiteLaw_ae (w : I → ℝ) (U : I → X) {p : X → Prop}
    (hp : ∀ i,w i≠0 → p (U i)) : ∀ᵐ x ∂ finiteLaw w U,p x := by
  rw [finiteLaw,ae_finsetSum_measure_iff]
  intro i _
  by_cases h : w i=0
  · simp [h]
  · exact Measure.ae_smul_measure (by simpa only [ae_dirac_eq,Filter.eventually_pure] using hp i h) _

omit [MeasurableSingletonClass X] in
lemma finiteLaw_map {Y : Type u3} [MeasurableSpace Y] (w : I → ℝ) (U : I → X)
    (f : X → Y) (hf : Measurable f) : (finiteLaw w U).map f=finiteLaw w (f ∘ U) := by
  simp only [finiteLaw, Measure.map_finset_sum' hf.aemeasurable,
    Measure.map_smul, Measure.map_dirac' hf, Function.comp_def]

def finiteProbability (w : I → ℝ) (U : I → X) (hw : ∀ i,0≤ w i) (hW : ∑ i,w i=1) :
    ProbabilityMeasure X := ⟨finiteLaw w U,finiteLaw_probability w U hw hW⟩

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/ConditionalIntegral.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ConditionalIntegral.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5

section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakPinned.Bounded

lemma integrable_one_bound {X : Type u1} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hbound : ∀ x,‖f x‖≤1) : Integrable f μ := by
  exact (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall hbound)

variable {Ω : Type u2} {E : Type u3} {X : Type u4} {Y : Type u5} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSpace X] [MeasurableSpace Y]

lemma integral_fiber_indicator (Q : Measure E) (μ : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
    (f : E × X → ℝ) (hf : Measurable f) (hbound : ∀ p,‖f p‖≤1)
    (s : Set E) (hs : MeasurableSet s) :
    (∫ e in s, ∫ x,f (e,x) ∂ μ ∂ Q)=
      ∫ p,(s ×ˢ Set.univ).indicator f p ∂ Q.prod μ := by
  have hi := integrable_one_bound (Q.prod μ) f hf hbound
  rw [integral_prod _ (hi.indicator (hs.prod MeasurableSet.univ))]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with e
  by_cases he : e∈s
  · simp [Set.indicator_of_mem,he]
  · simp [Set.indicator_of_notMem,he]

lemma conditional_integral_eq
    (R : Measure Ω) (Q : Measure E) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : Ω → E) (z : Ω → X) (w : Ω → Y)
    (he : Measurable e) (hz : Measurable z) (hw : Measurable w)
    (hmz : R.map (fun r => (e r,z r))=Q.prod μ)
    (hmw : R.map (fun r => (e r,w r))=Q.prod ν)
    (f : E × X → ℝ) (g : E × Y → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ p,‖f p‖≤1) (hgb : ∀ p,‖g p‖≤1)
    (heq : ∀ᵐ r ∂ R,f (e r,z r)=g (e r,w r)) :
    ∀ᵐ a ∂ Q,(∫ x,f (a,x) ∂ μ)=(∫ y,g (a,y) ∂ ν) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · exact (integrable_one_bound (Q.prod μ) f hf hfb).integral_prod_left
  · exact (integrable_one_bound (Q.prod ν) g hg hgb).integral_prod_left
  · intro s hs _
    rw [integral_fiber_indicator Q μ f hf hfb s hs,
      integral_fiber_indicator Q ν g hg hgb s hs,← hmz,← hmw]
    rw [integral_map_of_stronglyMeasurable (he.prodMk hz)
      (hf.indicator (hs.prod MeasurableSet.univ)).stronglyMeasurable,
      integral_map_of_stronglyMeasurable (he.prodMk hw)
      (hg.indicator (hs.prod MeasurableSet.univ)).stronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [heq] with r hr
    by_cases h : e r∈s <;> simp [h,hr]

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/MobiusObstruction.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/MobiusObstruction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

section
/- A non-atomic obstruction for bounded cross-ratio energy. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace WeakPinned.Bounded

def crossKernel (a c : ℂ) (zw : ℂ × ℂ) : ℝ :=
  min 1 ‖(c - a) * (zw.2 - zw.1) / ((zw.1 - a) * (c - zw.2))‖

def targetKernel (d : ℂ) (zw : ℂ × ℂ) : ℝ :=
  min 1 ‖(zw.1 - zw.2) / (zw.2 - d)‖

def crossEnergy (μ : Measure ℂ) (a c : ℂ) : ℝ :=
  ∫ zw, crossKernel a c zw ∂ μ.prod μ

def targetEnergy (ν : Measure ℂ) (d : ℂ) : ℝ :=
  ∫ zw, targetKernel d zw ∂ ν.prod ν

lemma measurable_crossKernel (a c : ℂ) : Measurable (crossKernel a c) := by
  unfold crossKernel
  fun_prop

lemma measurable_targetKernel (d : ℂ) : Measurable (targetKernel d) := by
  unfold targetKernel
  fun_prop

lemma crossKernel_nonneg (a c : ℂ) (zw : ℂ × ℂ) : 0 ≤ crossKernel a c zw := by
  exact le_min zero_le_one (norm_nonneg _)

lemma crossKernel_le_one (a c : ℂ) (zw : ℂ × ℂ) : crossKernel a c zw ≤ 1 :=
  min_le_left _ _

lemma targetKernel_nonneg (d : ℂ) (zw : ℂ × ℂ) : 0 ≤ targetKernel d zw := by
  exact le_min zero_le_one (norm_nonneg _)

lemma targetKernel_le_one (d : ℂ) (zw : ℂ × ℂ) : targetKernel d zw ≤ 1 :=
  min_le_left _ _

lemma integrable_crossKernel (μ : Measure ℂ) [IsFiniteMeasure μ] (a c : ℂ) :
    Integrable (crossKernel a c) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_crossKernel a c).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun zw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (crossKernel_nonneg a c zw)]
    exact crossKernel_le_one a c zw

lemma integrable_targetKernel (ν : Measure ℂ) [IsFiniteMeasure ν] (d : ℂ) :
    Integrable (targetKernel d) (ν.prod ν) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_targetKernel d).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun zw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (targetKernel_nonneg d zw)]
    exact targetKernel_le_one d zw

lemma crossKernel_tendsto (c : ℂ) (zw : ℂ × ℂ)
    (hz : zw.1 ≠ c) (hw : zw.2 ≠ c) :
    Tendsto (fun a => crossKernel a c zw) (nhds c) (nhds 0) := by
  have hd : (zw.1 - c) * (c - zw.2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw.symm)
  have hc : ContinuousAt (fun a : ℂ => crossKernel a c zw) c := by
    unfold crossKernel
    fun_prop
  simpa [crossKernel] using hc.tendsto

lemma ae_pair_ne (μ : Measure ℂ) [NullSingletonClass μ] [SFinite μ] (c : ℂ) :
    ∀ᵐ zw ∂ μ.prod μ, zw.1 ≠ c ∧ zw.2 ≠ c := by
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards [μ.ae_ne c] with z hz
    filter_upwards [μ.ae_ne c] with w hw
    exact ⟨hz, hw⟩
  · exact ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl)

lemma crossEnergy_tendsto (μ : Measure ℂ) [IsFiniteMeasure μ] [NullSingletonClass μ] (c : ℂ) :
    Tendsto (fun a => crossEnergy μ a c) (nhds c) (nhds 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ.prod μ) (l := nhds c) (F := fun a zw => crossKernel a c zw)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun a => (measurable_crossKernel a c).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall fun zw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (crossKernel_nonneg a c zw)]
      exact crossKernel_le_one a c zw)
    (integrable_const (1 : ℝ))
    ((ae_pair_ne μ c).mono fun zw hzw => crossKernel_tendsto c zw hzw.1 hzw.2)
  simpa [crossEnergy] using h

lemma ae_distinct_pair (μ : Measure ℂ) [NullSingletonClass μ] [SFinite μ] :
    ∀ᵐ zw ∂ μ.prod μ, zw.1 ≠ zw.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun zw : ℂ × ℂ => zw.1 ≠ zw.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Filter.Eventually.of_forall fun z =>
    (μ.ae_ne z).mono fun w hw => hw.symm

lemma targetEnergy_pos (ν : Measure ℂ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (d : ℂ) : 0 < targetEnergy ν d := by
  have hp : ∀ᵐ zw ∂ ν.prod ν, 0 < targetKernel d zw := by
    filter_upwards [ae_distinct_pair ν, ae_pair_ne ν d] with zw hzw hd
    exact lt_min zero_lt_one (norm_pos_iff.mpr
      (div_ne_zero (sub_ne_zero.mpr hzw) (sub_ne_zero.mpr hd.2)))
  have hn : 0 ≤ targetEnergy ν d := integral_nonneg (targetKernel_nonneg d)
  apply lt_of_le_of_ne hn
  intro he
  have hz : targetKernel d =ᵐ[ν.prod ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (targetKernel_nonneg d)
      (integrable_targetKernel ν d)).mp he.symm
  have hf : ∀ᵐ zw ∂ ν.prod ν, False := hp.and hz |>.mono fun zw h => by
    simpa [h.2] using h.1
  simpa using (ae_iff.mp hf)

lemma not_ae_energy_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (c d : ℂ) (hc : c ∈ μ.support) :
    ¬ (∀ᵐ a ∂ μ, crossEnergy μ a c = targetEnergy ν d) := by
  intro he
  have ht := targetEnergy_pos ν d
  have hn : {a | crossEnergy μ a c < targetEnergy ν d} ∈ nhds c :=
    (crossEnergy_tendsto μ c).eventually (eventually_lt_nhds ht)
  have hpos := (Measure.mem_support_iff_forall c).mp hc _ hn
  have hzero : μ {a | crossEnergy μ a c < targetEnergy ν d} = 0 := by
    have hnot : ∀ᵐ a ∂ μ, ¬ crossEnergy μ a c < targetEnergy ν d :=
      he.mono fun a ha => by simp [ha]
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnot
  exact (ne_of_gt hpos) hzero

lemma measurable_crossEnergy (μ : Measure ℂ) [SFinite μ] :
    Measurable (fun ac : ℂ × ℂ => crossEnergy μ ac.1 ac.2) := by
  have hm : Measurable (fun v : (ℂ × ℂ) × (ℂ × ℂ) =>
      crossKernel v.1.1 v.1.2 v.2) := by
    unfold crossKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_targetEnergy (ν : Measure ℂ) [SFinite ν] :
    Measurable (targetEnergy ν) := by
  have hm : Measurable (fun v : ℂ × (ℂ × ℂ) => targetKernel v.1 v.2) := by
    unfold targetKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

def mobius (a b c d z : ℂ) : ℂ := b + (c - a) * (d - b) / (z - a)

lemma measurable_mobius (a b c d : ℂ) : Measurable (mobius a b c d) := by
  unfold mobius
  fun_prop

lemma mobius_sub_target (a b c d z : ℂ) (hz : z ≠ a) :
    mobius a b c d z - d = (d - b) * (c - z) / (z - a) := by
  unfold mobius
  field_simp
  ring

lemma mobius_ne_target (a b c d w : ℂ) (hbd : b ≠ d)
    (hwa : w ≠ a) (hwc : w ≠ c) : mobius a b c d w ≠ d := by
  apply sub_ne_zero.mp
  rw [mobius_sub_target a b c d w hwa]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hbd.symm)
    (sub_ne_zero.mpr hwc.symm)) (sub_ne_zero.mpr hwa)

lemma kernel_mobius (a b c d : ℂ) (zw : ℂ × ℂ) (hbd : b ≠ d)
    (hz : zw.1 ≠ a) (hw : zw.2 ≠ a) (hwc : zw.2 ≠ c) :
    targetKernel d (mobius a b c d zw.1, mobius a b c d zw.2) =
      crossKernel a c zw := by
  unfold targetKernel crossKernel
  congr 2
  have hma := sub_ne_zero.mpr hz
  have hwa := sub_ne_zero.mpr hw
  have hc := sub_ne_zero.mpr hwc.symm
  have hdb := sub_ne_zero.mpr hbd.symm
  rw [mobius_sub_target a b c d zw.2 hw]
  unfold mobius
  field_simp
  ring

lemma energy_of_mobius_map (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (a b c d : ℂ) (hbd : b ≠ d)
    (hmap : Measure.map (mobius a b c d) μ = ν) :
    crossEnergy μ a c = targetEnergy ν d := by
  unfold targetEnergy
  rw [← hmap, Measure.map_prod_map μ μ (measurable_mobius a b c d)
    (measurable_mobius a b c d)]
  rw [integral_map_of_stronglyMeasurable
    ((measurable_mobius a b c d).prodMap (measurable_mobius a b c d))
    (measurable_targetKernel d).stronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_pair_ne μ a, ae_pair_ne μ c] with zw ha hc
  exact (kernel_mobius a b c d zw hbd ha.1 ha.2 hc.2).symm

-- Abstract away the two integrals when proving measurability of this coincidence set.
private lemma measurableCoincidence (f : ℂ → ℂ → ℝ) (g : ℂ → ℝ)
    (hf : Measurable fun ac : ℂ × ℂ => f ac.1 ac.2) (hg : Measurable g) :
    MeasurableSet {v : ℂ × (ℂ × ℂ) | f v.1 v.2.1 = g v.2.2} := by
  have h₁ : Measurable (fun v : ℂ × (ℂ × ℂ) => f v.1 v.2.1) :=
    hf.comp (show Measurable (fun v : ℂ × (ℂ × ℂ) => (v.1, v.2.1)) from by fun_prop)
  have h₂ : Measurable (fun v : ℂ × (ℂ × ℂ) => g v.2.2) :=
    hg.comp (show Measurable (fun v : ℂ × (ℂ × ℂ) => v.2.2) from by fun_prop)
  exact measurableSet_eq_fun h₁ h₂

lemma measurableSet_energy_eq (μ ν : Measure ℂ) [SFinite μ] [SFinite ν] :
    MeasurableSet {v : ℂ × (ℂ × ℂ) |
      crossEnergy μ v.1 v.2.1 = targetEnergy ν v.2.2} :=
  measurableCoincidence (crossEnergy μ) (targetEnergy ν)
    (measurable_crossEnergy μ) (measurable_targetEnergy ν)

/-- The finite-plane non-atomic obstruction. -/

theorem no_finite_law (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (ℂ × ℂ × ℂ × ℂ)) [IsProbabilityMeasure Q]
    (hlaw : Q.map (fun q => q.1) = μ)
    (hind : ProbabilityTheory.IndepFun (fun q => q.1) (fun q => q.2.2) Q)
    (hsupp : ∀ᵐ q ∂ Q, q.2.2.1 ∈ μ.support)
    (hbd : ∀ᵐ q ∂ Q, q.2.1 ≠ q.2.2.2)
    (hmap : ∀ᵐ q ∂ Q, μ.map (mobius q.1 q.2.1 q.2.2.1 q.2.2.2) = ν) : False := by
  let τ : Measure (ℂ × ℂ) := Q.map (fun q => q.2.2)
  have : IsProbabilityMeasure τ := Measure.isProbabilityMeasure_map (measurable_snd.comp measurable_snd).aemeasurable
  have hp : MeasurableSet {v : ℂ × (ℂ × ℂ) |
      crossEnergy μ v.1 v.2.1 = targetEnergy ν v.2.2} :=
    measurableSet_energy_eq μ ν
  have he : ∀ᵐ q ∂ Q,
      crossEnergy μ q.1 q.2.2.1 = targetEnergy ν q.2.2.2 := by
    filter_upwards [hbd, hmap] with q hd hm
    exact energy_of_mobius_map μ ν q.1 q.2.1 q.2.2.1 q.2.2.2 hd hm
  have hj : Q.map (fun q => (q.1, q.2.2)) = μ.prod τ := by
    rw [hind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hlaw]
  have he' : ∀ᵐ v ∂ μ.prod τ, crossEnergy μ v.1 v.2.1 = targetEnergy ν v.2.2 := by
    rw [← hj]
    exact (ae_map_iff (by fun_prop) hp).mpr he
  have hf : ∀ᵐ cd ∂ τ, ∀ᵐ a ∂ μ, crossEnergy μ a cd.1 = targetEnergy ν cd.2 :=
    (Measure.ae_ae_comm hp).mp ((Measure.ae_prod_iff_ae_ae hp).mp he')
  have hs : ∀ᵐ cd ∂ τ, cd.1 ∈ μ.support := by
    exact (ae_map_iff (by fun_prop)
      (μ.isClosed_support.measurableSet.preimage measurable_fst)).mpr hsupp
  obtain ⟨cd, hc, hcd⟩ := (hs.and hf).exists
  exact not_ae_energy_eq μ ν cd.1 cd.2 hc hcd

/-- The Riemann sphere as the one-point compactification of the complex plane. -/
abbrev Sphere := OnePoint ℂ
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

lemma measurableEmbedding_sphere_coe : MeasurableEmbedding ((↑) : ℂ → Sphere) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

/-- The sphere Möbius map has its pole at infinity and its value at infinity is b;
    no finite-valued division convention is used there. -/
def sphereMobius (a b c d : ℂ) : Sphere → Sphere :=
  OnePoint.rec (b : Sphere) (fun z => if z = a then OnePoint.infty
    else (mobius a b c d z : Sphere))

@[simp] lemma sphereMobius_coe (a b c d z : ℂ) (hz : z ≠ a) :
    sphereMobius a b c d (z : Sphere) = (mobius a b c d z : Sphere) := by
  simp [sphereMobius, OnePoint.rec, hz]

@[simp] lemma sphereMobius_pole (a b c d : ℂ) :
    sphereMobius a b c d (a : Sphere) = OnePoint.infty := by
  simp [sphereMobius, OnePoint.rec]

@[simp] lemma sphereMobius_infty (a b c d : ℂ) :
    sphereMobius a b c d OnePoint.infty = (b : Sphere) := rfl

lemma map_sphereMobius (μ : Measure ℂ) [NullSingletonClass μ] (a b c d : ℂ) :
    (μ.map ((↑) : ℂ → Sphere)).map (sphereMobius a b c d) =
      (μ.map (mobius a b c d)).map ((↑) : ℂ → Sphere) := by
  have he : ((fun z : ℂ => (mobius a b c d z : Sphere))) =ᵐ[μ]
      (sphereMobius a b c d ∘ ((↑) : ℂ → Sphere)) := by
    filter_upwards [μ.ae_ne a] with z hz
    exact (sphereMobius_coe a b c d z hz).symm
  have hm0 : Measurable (fun z : ℂ => (mobius a b c d z : Sphere)) :=
    measurableEmbedding_sphere_coe.measurable.comp (measurable_mobius a b c d)
  have hm : AEMeasurable (sphereMobius a b c d ∘ ((↑) : ℂ → Sphere)) μ :=
    hm0.aemeasurable.congr he
  rw [AEMeasurable.map_map_of_aemeasurable (measurableEmbedding_sphere_coe.aemeasurable_map_iff.mpr hm)
    measurableEmbedding_sphere_coe.measurable.aemeasurable]
  rw [Measure.map_map measurableEmbedding_sphere_coe.measurable (measurable_mobius a b c d)]
  exact Measure.map_congr he.symm

lemma finite_map_of_sphere_map (μ ν : Measure ℂ) [NullSingletonClass μ] (a b c d : ℂ)
    (hmap : (μ.map ((↑) : ℂ → Sphere)).map (sphereMobius a b c d) =
      ν.map ((↑) : ℂ → Sphere)) : μ.map (mobius a b c d) = ν := by
  apply measurableEmbedding_sphere_coe.map_injective
  rw [← map_sphereMobius μ a b c d]
  exact hmap

/-- The non-atomic Möbius obstruction with its pushforward identity on the Riemann sphere. -/

theorem bounded_mobius (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (ℂ × ℂ × ℂ × ℂ)) [IsProbabilityMeasure Q]
    (hsep : ∀ᵐ q ∂ Q, q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2)
    (hsupp : ∀ᵐ q ∂ Q, q.2.2.1 ∈ μ.support ∧ q.2.2.2 ∈ ν.support)
    (hlaw : Q.map (fun q => q.1) = μ)
    (hind : ProbabilityTheory.IndepFun (fun q => q.1) (fun q => q.2.2) Q)
    (hmap : ∀ᵐ q ∂ Q, (μ.map ((↑) : ℂ → Sphere)).map
      (sphereMobius q.1 q.2.1 q.2.2.1 q.2.2.2) = ν.map ((↑) : ℂ → Sphere)) : False := by
  apply no_finite_law μ ν Q hlaw hind (hsupp.mono fun _ h => h.1)
    (hsep.mono fun _ h => h.2)
  exact hmap.mono fun q h => finite_map_of_sphere_map μ ν q.1 q.2.1 q.2.2.1 q.2.2.2 h

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open TopologicalSpace
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

/-- The one-point compactification of the complex plane has a countable basis. -/
instance sphereSecondCountable : SecondCountableTopology Sphere := by
  let B : Set (Set Sphere) :=
    (fun U : Set ℂ => OnePoint.some '' U) '' countableBasis ℂ ∪
      Set.range (fun n : ℕ => (OnePoint.some '' Metric.closedBall (0:ℂ) (n:ℝ))ᶜ)
  have hcount : B.Countable := (countable_countableBasis ℂ).image _ |>.union (Set.countable_range _)
  have hbase : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro U hU
      rcases hU with ⟨V,hV,rfl⟩ | ⟨n,rfl⟩
      · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis ℂ).isOpen hV)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩
    · intro a U ha hU
      induction a using OnePoint.rec with
      | coe a =>
        have hp : IsOpen (OnePoint.some ⁻¹' U : Set ℂ) := hU.preimage OnePoint.continuous_coe
        obtain ⟨V,hV,haV,hVU⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp (hp.mem_nhds ha)
        refine ⟨OnePoint.some '' V,Or.inl ⟨V,hV,rfl⟩,⟨a,haV,rfl⟩,?_⟩
        rintro z ⟨w,hw,rfl⟩
        exact hVU hw
      | infty =>
        have hc := ((OnePoint.isOpen_iff_of_mem ha).mp hU).2
        obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:ℂ)
        obtain ⟨n,hn⟩ := exists_nat_gt R
        refine ⟨(OnePoint.some '' Metric.closedBall (0:ℂ) (n:ℝ))ᶜ,Or.inr ⟨n,rfl⟩,?_,?_⟩
        · exact OnePoint.infty_notMem_image_coe
        · intro z hz
          induction z using OnePoint.rec with
          | infty => exact ha
          | coe z =>
            by_contra hnot
            have hzR := hR hnot
            have hzn := Metric.closedBall_subset_closedBall hn.le hzR
            exact hz ⟨z,hzn,rfl⟩
  exact hbase.secondCountableTopology hcount

lemma sphere_pair_subsequence (α : ℕ → ProbabilityMeasure Sphere × ProbabilityMeasure Sphere) :
    ∃ β : ProbabilityMeasure Sphere × ProbabilityMeasure Sphere,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (α ∘ φ) atTop (𝓝 β) := by
  obtain ⟨β,_,φ,hφ,hT⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (α n))
  exact ⟨β,φ,hφ,hT⟩

/-- A useful Portmanteau consequence with an eventual bound; measures, not
    arbitrary test function samples, are passed to the limit. -/
lemma weak_open_bound {α : ℕ → ProbabilityMeasure Sphere} {β : ProbabilityMeasure Sphere}
    (hT : Tendsto α atTop (𝓝 β)) {U : Set Sphere} (hU : IsOpen U) (b : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, (α n : Measure Sphere) U ≤ b) :
    (β : Measure Sphere) U ≤ b := by
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT hU
  exact hp.trans (liminf_le_of_frequently_le hbound.frequently)

/-- Neighborhood control is enough to remove a possible atom in a weak limit. -/
lemma weak_singleton_zero {α : ℕ → ProbabilityMeasure Sphere} {β : ProbabilityMeasure Sphere}
    (hT : Tendsto α atTop (𝓝 β)) (z : Sphere)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ U : Set Sphere, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ n in atTop, (α n : Measure Sphere) U ≤ ENNReal.ofReal ε) :
    (β : Measure Sphere) {z}=0 := by
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hεtop
  have hεR : (0:ℝ) < ε := by exact_mod_cast hε
  obtain ⟨U,hU,hz,hB⟩ := hsmall (ε:ℝ) hεR
  have hb := weak_open_bound hT hU (ENNReal.ofReal (ε:ℝ)) hB
  rw [ENNReal.ofReal_coe_nnreal] at hb
  simpa only [zero_add] using (measure_mono (Set.singleton_subset_iff.mpr hz)).trans hb

/-- Finiteness and nonatomicity on the sphere follow from open-tail and disk
    bounds through the Portmanteau inequality. -/
theorem weak_limit_nonatomic {α : ℕ → ProbabilityMeasure Sphere} {β : ProbabilityMeasure Sphere}
    (hT : Tendsto α atTop (𝓝 β))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      (α n : Measure Sphere) (OnePoint.some '' Metric.closedBall (0:ℂ) R)ᶜ ≤ ENNReal.ofReal ε)
    (hball : ∀ z : ℂ, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      (α n : Measure Sphere) (OnePoint.some '' Metric.ball z r) ≤ ENNReal.ofReal ε) :
    NullSingletonClass (β : Measure Sphere) := by
  constructor
  intro z
  apply weak_singleton_zero hT z
  intro ε hε
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨R,hR⟩ := htail ε hε
    exact ⟨_,OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩,
      OnePoint.infty_notMem_image_coe,hR⟩
  | coe z =>
    obtain ⟨r,hr,hR⟩ := hball z ε hε
    exact ⟨_,OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball,⟨z,Metric.mem_ball_self hr,rfl⟩,hR⟩

/-- Restriction of a sphere probability measure to the complex plane.
    This is a probability measure when there is no mass at infinity. -/
def finitePart (β : ProbabilityMeasure Sphere) : Measure ℂ :=
  Measure.comap ((↑) : ℂ → Sphere) (β : Measure Sphere)

lemma finitePart_probability (β : ProbabilityMeasure Sphere)
    (hinfty : (β : Measure Sphere) {OnePoint.infty}=0) : IsProbabilityMeasure (finitePart β) := by
  constructor
  rw [finitePart,measurableEmbedding_sphere_coe.comap_apply,Set.image_univ]
  have hh : (β : Measure Sphere) (Set.range ((↑) : ℂ → Sphere))ᶜ=0 := by
    simpa only [OnePoint.compl_range_coe] using hinfty
  exact measure_eq_measure_of_null_sdiff (Set.subset_univ _) (by simpa only [← Set.compl_eq_univ_sdiff] using hh) |>.trans (measure_univ)

lemma finitePart_nonatomic (β : ProbabilityMeasure Sphere) [NullSingletonClass (β : Measure Sphere)] :
    NullSingletonClass (finitePart β) := by
  constructor
  intro z
  rw [finitePart,measurableEmbedding_sphere_coe.comap_apply,Set.image_singleton,measure_singleton]

lemma finitePart_map (β : ProbabilityMeasure Sphere)
    (hinfty : (β : Measure Sphere) {OnePoint.infty}=0) :
    (finitePart β).map ((↑) : ℂ → Sphere)=(β : Measure Sphere) := by
  rw [finitePart,measurableEmbedding_sphere_coe.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change (β : Measure Sphere) (Set.range ((↑) : ℂ → Sphere))ᶜ=0
  simpa only [OnePoint.compl_range_coe] using hinfty

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/EnergyLaw.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/EnergyLaw.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2

section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakPinned.Bounded

abbrev Quad (X : Type u1) := X × X × X × X
abbrev Expanded (X : Type u2) := Quad X × ((X × X) × (X × X))

lemma no_energy_law (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (Quad ℂ)) [IsProbabilityMeasure Q]
    (hind : Q.map (fun q => (q.1,q.2.2))=μ.prod (Q.map (fun q => q.2.2)))
    (hsupp : ∀ᵐ q ∂ Q,q.2.2.1∈μ.support)
    (he : ∀ᵐ q ∂ Q,crossEnergy μ q.1 q.2.2.1=targetEnergy ν q.2.2.2) : False := by
  let τ : Measure (ℂ × ℂ) := Q.map (fun q => q.2.2)
  have : IsProbabilityMeasure τ := Measure.isProbabilityMeasure_map (measurable_snd.comp measurable_snd).aemeasurable
  have hp := measurableSet_energy_eq μ ν
  have he' : ∀ᵐ v ∂ μ.prod τ,crossEnergy μ v.1 v.2.1=targetEnergy ν v.2.2 := by
    rw [← hind]
    exact (ae_map_iff (by fun_prop) hp).mpr he
  have hf : ∀ᵐ cd ∂ τ,∀ᵐ a ∂ μ,crossEnergy μ a cd.1=targetEnergy ν cd.2 :=
    (Measure.ae_ae_comm hp).mp ((Measure.ae_prod_iff_ae_ae hp).mp he')
  have hs : ∀ᵐ cd ∂ τ,cd.1∈μ.support :=
    (ae_map_iff (by fun_prop) (μ.isClosed_support.measurableSet.preimage measurable_fst)).mpr hsupp
  obtain ⟨cd,hc,hcd⟩ := (hs.and hf).exists
  exact not_ae_energy_eq μ ν cd.1 cd.2 hc hcd

lemma mobius_of_product (a b c d z v : ℂ) (hz : z≠a)
    (hp : (z-a)*(v-b)=(c-a)*(d-b)) : v=mobius a b c d z := by
  unfold mobius
  have hh : v-b=(c-a)*(d-b)/(z-a) := (eq_div_iff (sub_ne_zero.mpr hz)).mpr (by simpa [mul_comm] using hp)
  linear_combination hh

lemma expanded_kernel_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ]
    (Q : Measure (Quad ℂ)) (R : Measure (Expanded ℂ))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (he : R.map Prod.fst=Q)
    (hm : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hbd : ∀ᵐ q ∂ Q,q.2.1≠q.2.2.2)
    (hz : ∀ᵐ r ∂ R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw : ∀ᵐ r ∂ R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) :
    ∀ᵐ r ∂ R,crossKernel r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
      targetKernel r.1.2.2.2 (r.2.1.2,r.2.2.2) := by
  have hpred : MeasurableSet {p : Quad ℂ × (ℂ × ℂ) |
      p.2.1≠p.1.1 ∧ p.2.2≠p.1.1 ∧ p.2.2≠p.1.2.2.1} := by
    measurability
  have hpair : ∀ᵐ p ∂ Q.prod (μ.prod μ),
      p.2.1≠p.1.1 ∧ p.2.2≠p.1.1 ∧ p.2.2≠p.1.2.2.1 := by
    rw [Measure.ae_prod_iff_ae_ae hpred]
    exact Eventually.of_forall fun e => by
      filter_upwards [ae_pair_ne μ e.1,ae_pair_ne μ e.2.2.1] with zw ha hc
      exact ⟨ha.1,ha.2,hc.2⟩
  rw [← hm] at hpair
  have hp := (ae_map_iff (by fun_prop) hpred).mp hpair
  have hd : ∀ᵐ r ∂ R,r.1.2.1≠r.1.2.2.2 := by
    rw [← he] at hbd
    exact (ae_map_iff measurable_fst.aemeasurable (by measurability)).mp hbd
  filter_upwards [hp,hd,hz,hw] with r hp hd hz hw
  have hz' := mobius_of_product r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.1 hz
  have hw' := mobius_of_product r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.2.1 hw
  have hh := (kernel_mobius r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2
    (r.2.1.1,r.2.2.1) hd hp.1 hp.2.1 hp.2.2).symm
  simpa only [← hz',← hw'] using hh

lemma expanded_energy_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (Q : Measure (Quad ℂ)) (R : Measure (Expanded ℂ))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hm₁ : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hm₂ : R.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
    (hk : ∀ᵐ r ∂ R,crossKernel r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
      targetKernel r.1.2.2.2 (r.2.1.2,r.2.2.2)) :
    ∀ᵐ q ∂ Q,crossEnergy μ q.1 q.2.2.1=targetEnergy ν q.2.2.2 := by
  apply conditional_integral_eq R Q (μ.prod μ) (ν.prod ν) Prod.fst
    (fun r => (r.2.1.1,r.2.2.1)) (fun r => (r.2.1.2,r.2.2.2))
    (by fun_prop) (by fun_prop) (by fun_prop) hm₁ hm₂
    (fun p => crossKernel p.1.1 p.1.2.2.1 p.2)
    (fun p => targetKernel p.1.2.2.2 p.2) ?_ ?_ ?_ ?_ hk
  · unfold crossKernel; fun_prop
  · unfold targetKernel; fun_prop
  · intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (crossKernel_nonneg _ _ _)]
    exact crossKernel_le_one _ _ _
  · intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (targetKernel_nonneg _ _)]
    exact targetKernel_le_one _ _

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/MixtureLaw.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/MixtureLaw.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace WeakPinned.Bounded

variable {I : Type u1} {V : Type u2} {X : Type u3} [Fintype I] [Fintype V]

def edgeWeight (w : I → ℝ) (p : I → V → ℝ) (r : I × V) : ℝ := w r.1*p r.1 r.2

def tripleWeight (w : I → ℝ) (p : I → V → ℝ) (r : I × V × V × V) : ℝ :=
  w r.1*p r.1 r.2.1*p r.1 r.2.2.1*p r.1 r.2.2.2

lemma sum_edgeWeight (w : I → ℝ) (p : I → V → ℝ)
    (hw : ∑ i,w i=1) (hp : ∀ i,∑ x,p i x=1) : ∑ r,edgeWeight w p r=1 := by
  simp only [edgeWeight,Fintype.sum_prod_type,← Finset.mul_sum,hp,mul_one,hw]

lemma sum_tripleWeight (w : I → ℝ) (p : I → V → ℝ)
    (hw : ∑ i,w i=1) (hp : ∀ i,∑ x,p i x=1) : ∑ r,tripleWeight w p r=1 := by
  simp only [tripleWeight,Fintype.sum_prod_type,← Finset.mul_sum,hp,mul_one,hw]

def edgeValue (s : I → V) (U₁ U₂ : V → X) (r : I × V) : Quad X :=
  (U₁ (s r.1),U₂ (s r.1),U₁ r.2,U₂ r.2)

def tripleValue (s : I → V) (U₁ U₂ : V → X) (r : I × V × V × V) : Expanded X :=
  (edgeValue s U₁ U₂ (r.1,r.2.1),((U₁ r.2.2.1,U₂ r.2.2.1),(U₁ r.2.2.2,U₂ r.2.2.2)))

lemma triple_integral (w : I → ℝ) (p : I → V → ℝ) (F : I → V → ℝ) (g h : V → ℝ) :
    (∑ r,tripleWeight w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))=
      ∑ i,w i*(∑ y,p i y*F i y)*(∑ z,p i z*g z)*(∑ z,p i z*h z) := by
  simp only [tripleWeight,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ y,∑ z,∑ t,(w i*p i y*F i y)*(p i z*g z)*(p i t*h t) := by
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro z _
      apply Finset.sum_congr rfl; intro t _
      ring
    _ = (∑ y,w i*(p i y*F i y))*(∑ z,p i z*g z)*(∑ t,p i t*h t) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      ring
    _ = _ := by rw [← Finset.mul_sum]

lemma avg_abs_bound (p : V → ℝ) (f : V → ℝ) (H : ℝ)
    (hp : ∀ x,0≤p x) (hpsum : ∑ x,p x=1) (hf : ∀ x,|f x|≤H) :
    |∑ x,p x*f x|≤H := by
  calc
    _ ≤ ∑ x,|p x*f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x,p x*|f x| := by simp only [abs_mul,abs_of_nonneg (hp _)]
    _ ≤ ∑ x,p x*H := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (hp x))
    _ = H := by rw [← Finset.sum_mul,hpsum,one_mul]

lemma pair_test_error (m₁ m₂ A₁ A₂ H₁ H₂ : ℝ) (hm₂ : |m₂|≤H₂) (hA₁ : |A₁|≤H₁) :
    |m₁*m₂-A₁*A₂|≤H₂*|m₁-A₁|+H₁*|m₂-A₂| := by
  calc
    _ = |(m₁-A₁)*m₂+A₁*(m₂-A₂)| := by congr 1; ring
    _ ≤ |(m₁-A₁)*m₂|+|A₁*(m₂-A₂)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul,abs_mul]; nlinarith [abs_nonneg (m₁-A₁),abs_nonneg (m₂-A₂)]

lemma mixture_pair_test_bound (w : I → ℝ) (p : I → V → ℝ) (F : I → V → ℝ)
    (g h : V → ℝ) (A₁ A₂ C H₁ H₂ : ℝ)
    (hw : ∀ i,0≤w i) (hp : ∀ i x,0≤p i x) (hpsum : ∀ i,∑ x,p i x=1)
    (hC : 0≤C) (hF : ∀ i x,|F i x|≤C) (hh : ∀ x,|h x|≤H₂)
    (hA₁ : |A₁|≤H₁) :
    |(∑ r,tripleWeight w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))-
      (∑ r,edgeWeight w p r*F r.1 r.2)*A₁*A₂|≤
      C*(H₂*(∑ i,w i*|(∑ z,p i z*g z)-A₁|)+H₁*(∑ i,w i*|(∑ z,p i z*h z)-A₂|)) := by
  let M := fun i => ∑ y,p i y*F i y
  let G := fun i => ∑ z,p i z*g z
  let H := fun i => ∑ z,p i z*h z
  have hMC (i) : |M i|≤C := avg_abs_bound _ _ _ (hp i) (hpsum i) (hF i)
  rw [triple_integral]
  have he : (∑ r,edgeWeight w p r*F r.1 r.2)=∑ i,w i*M i := by
    simp only [edgeWeight,Fintype.sum_prod_type,M,Finset.mul_sum,mul_assoc]
  rw [he]
  change |(∑ i,w i*M i*G i*H i)-(∑ i,w i*M i)*A₁*A₂|≤_
  simp only [Finset.sum_mul,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i,|w i*M i*G i*H i-w i*M i*A₁*A₂| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i,w i*|M i| *|G i*H i-A₁*A₂| := by
      apply Finset.sum_congr rfl; intro i _
      rw [show w i*M i*G i*H i-w i*M i*A₁*A₂ = w i*M i*(G i*H i-A₁*A₂) by ring]
      rw [abs_mul,abs_mul,abs_of_nonneg (hw i)]
    _ ≤ ∑ i,w i*C*(H₂*|G i-A₁|+H₁*|H i-A₂|) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hMC i) (hw i)
      · exact pair_test_error _ _ _ _ _ _ (avg_abs_bound _ _ _ (hp i) (hpsum i) hh) hA₁
      · exact abs_nonneg _
      · exact mul_nonneg (hw i) hC
    _ = _ := by simp only [Finset.mul_sum,← Finset.sum_add_distrib,G,H]; apply Finset.sum_congr rfl; intros; ring

end WeakPinned.Bounded

end
end
section
end

end OAI

end

-- Adapted from Erdos1087/WeightedSelection.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/WeightedSelection.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded

/-- Simultaneous selection from a normalized weighted family. In particular,
there is no required lower bound on a nonzero archimedean-place weight. -/
lemma weighted_select {J : Type u1} [Fintype J] (w T V : J → ℝ) (C ε : ℝ)
    (hw : ∀ j, 0 < w j) (hW : ∑ j, w j = 1)
    (hT : ∀ j, 0 ≤ T j) (hV : ∀ j, 0 ≤ V j)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hTC : ∑ j, w j * T j ≤ C) (hVE : ∑ j, w j * V j ≤ ε) :
    ∃ j, T j ≤ 2*C+1 ∧ V j ≤ 2*ε := by
  have hne : (Finset.univ : Finset J).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hW
    norm_num at hW
  have hs : ∑ j, w j*(T j+(C+1)/ε*V j) ≤ ∑ j, w j*(2*C+1) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hW, one_mul]
    have hv := mul_le_mul_of_nonneg_left hVE (show 0≤(C+1)/ε by positivity)
    have he : (∑ j, w j*((C+1)/ε*V j)) = (C+1)/ε*(∑ j,w j*V j) := by
      simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [he]
    have he' : (C+1)/ε*ε=C+1 := by field_simp
    rw [he'] at hv
    linarith
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne hs
  have hj' : T j+(C+1)/ε*V j ≤ 2*C+1 := (mul_le_mul_iff_right₀ (hw j)).mp hj
  refine ⟨j, (le_add_of_nonneg_right (mul_nonneg (by positivity) (hV j))).trans hj', ?_⟩
  have hv' : (C+1)/ε*V j ≤ 2*C+1 := by linarith [hT j]
  have he : (C+1)/ε*(2*ε) = 2*(C+1) := by field_simp
  by_contra h
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show 0 < (C+1)/ε by positivity)
  rw [he] at hh
  linarith

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Hierarchy Variance Global NumberField
variable {P : Type u2} [Fintype P] [DecidableEq P]
variable {K : Type u3} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

omit Z₁ Z₂ h₁ h₂ in
lemma massEval_nonneg (q : Finset P → ℝ) (hq : ∀ C, 0≤q C) (d d' : Depth P) :
    0 ≤ massEval q d d' := by
  exact add_nonneg (Finset.sum_nonneg (fun C _ => mul_nonneg (d.mass_nonneg C) (hq C)))
    (Finset.sum_nonneg (fun C _ => mul_nonneg (d'.mass_nonneg C) (hq C)))

omit Z₁ Z₂ h₁ h₂ in
def scaleEval (d d' : Depth P) : ℝ :=
  massEval (pairCell Finset.univ) d d' + potentialEval (prob Finset.univ) d d'

omit Z₁ Z₂ h₁ h₂ in
lemma scaleEval_nonneg (d d' : Depth P) : 0 ≤ scaleEval d d' := by
  apply add_nonneg (massEval_nonneg _ (fun C => pairCell_nonneg _ _) _ _)
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (add_nonneg (d.potential_nonneg x) (d'.potential_nonneg x))
  simp only [prob,Finset.mem_univ,ite_true]; positivity

omit [NumberField K] in
include h₁ h₂ in
lemma integrable_scaleEval (hn : 2≤Fintype.card P) :
    AverageIntegrable Z₁ Z₂ (scaleEval (P:=P)) := by
  intro v
  exact (integrable_massEval Z₁ Z₂ h₁ h₂ hn _ v).add
    (integrable_potentialEval Z₁ Z₂ h₁ h₂ hn _ v)

lemma average_scaleEval (hn : 2≤Fintype.card P) :
    average Z₁ Z₂ h₁ h₂ scaleEval = overlapScale Z₁ Z₂ h₁ h₂ + potentialScale Z₁ Z₂ h₁ h₂ := by
  unfold scaleEval
  rw [average_add Z₁ Z₂ h₁ h₂
    (integrable_massEval Z₁ Z₂ h₁ h₂ hn _) (integrable_potentialEval Z₁ Z₂ h₁ h₂ hn _),
    average_massEval Z₁ Z₂ h₁ h₂ hn,average_potentialEval Z₁ Z₂ h₁ h₂ hn]
  rfl

def archMean (f : Depth P → Depth P → ℝ) (v : InfinitePlace K) : ℝ :=
  ∫ ω, f (arch Z₁ v ω) (arch Z₂ v ω) ∂ Grid.fullLaw

omit [Fintype P] [NumberField K] in
lemma archMean_nonneg (f : Depth P → Depth P → ℝ) (hf : ∀ d d', 0≤f d d')
    (v : InfinitePlace K) : 0≤archMean Z₁ Z₂ f v := integral_nonneg (fun _ => hf _ _)

lemma archMean_le_average (f : Depth P → Depth P → ℝ) (hf : ∀ d d', 0≤f d d') :
    (∑ v, Arithmetic.archWeight v * archMean Z₁ Z₂ f v) ≤ average Z₁ Z₂ h₁ h₂ f := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun v _ => hf _ _))

omit Z₁ Z₂ h₁ h₂ in
lemma archWeight_pos (v : InfinitePlace K) : 0<Arithmetic.archWeight v := by
  unfold Arithmetic.archWeight
  apply div_pos
  · exact_mod_cast (InfinitePlace.mult_pos (w := v))
  · exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)

/-- Both the local scale and any nonnegative sum of variance cells are
controlled at one genuine complex embedding. -/
lemma select_arch (hn : 2≤Fintype.card P) (q : Finset P → ℝ) (hq : ∀ C, 0≤q C)
    (C ε : ℝ) (hC : 0≤C) (hε : 0<ε)
    (hscale : overlapScale Z₁ Z₂ h₁ h₂ + potentialScale Z₁ Z₂ h₁ h₂ ≤ C)
    (hvar : weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) q ≤ ε) :
    ∃ v : InfinitePlace K,
      archMean Z₁ Z₂ scaleEval v ≤ 2*C+1 ∧ archMean Z₁ Z₂ (massEval q) v ≤ 2*ε := by
  apply weighted_select Arithmetic.archWeight _ _ C ε archWeight_pos Arithmetic.sum_archWeight
    (archMean_nonneg Z₁ Z₂ _ scaleEval_nonneg)
    (archMean_nonneg Z₁ Z₂ _ (massEval_nonneg q hq)) hC hε
  · exact (archMean_le_average Z₁ Z₂ h₁ h₂ _ scaleEval_nonneg).trans
      (by rw [average_scaleEval Z₁ Z₂ h₁ h₂ hn]; exact hscale)
  · exact (archMean_le_average Z₁ Z₂ h₁ h₂ _ (massEval_nonneg q hq)).trans
      (by rw [average_massEval Z₁ Z₂ h₁ h₂ hn]; exact hvar)

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/LogBounds.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/LogBounds.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6

section
/- Finite log-distance normalization. The diagonal is excluded in the energy
   and counted explicitly, with mass 1/n, in the ball estimate. -/

noncomputable section
open scoped BigOperators
namespace WeakPinned.Bounded
variable {P : Type u1} [Fintype P] [DecidableEq P]

def logCost (u : P → ℂ) (x y : P) : ℝ :=
  if x=y then 0 else |Real.log ‖u x-u y‖|

def logAverage (u : P → ℂ) : ℝ :=
  (∑ x, ∑ y, logCost u x y)/((Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1))

omit [Fintype P] in
lemma logCost_nonneg (u : P → ℂ) (x y : P) : 0 ≤ logCost u x y := by
  unfold logCost; split_ifs <;> positivity

lemma logAverage_sum_bound (u : P → ℂ) (C : ℝ) (hn : 2 ≤ Fintype.card P)
    (hC : logAverage u ≤ C) :
    (∑ x, ∑ y, logCost u x y) ≤ C*(Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1) := by
  have hnR : (2:ℝ) ≤ Fintype.card P := by exact_mod_cast hn
  have hp : 0 < (Fintype.card P : ℝ)*((Fintype.card P : ℝ)-1) := mul_pos (by linarith) (by linarith)
  simpa only [mul_assoc] using (div_le_iff₀ hp).mp hC

lemma logAverage_nonneg (u : P → ℂ) (hn : 2 ≤ Fintype.card P) : 0 ≤ logAverage u := by
  have hnR : (2:ℝ) ≤ Fintype.card P := by exact_mod_cast hn
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => logCost_nonneg _ _ _))) (mul_nonneg (by linarith) (by linarith))

/-- One actual vertex serves as a tightness center: a row of the nonnegative
    distance-log matrix has at most the average row energy. -/
lemma log_center (u : P → ℂ) (C : ℝ) (hn : 2 ≤ Fintype.card P) (hC : logAverage u ≤ C) :
    ∃ x : P, (∑ y, logCost u x y) ≤ C*(Fintype.card P : ℝ) := by
  have hnR : (2:ℝ) ≤ Fintype.card P := by exact_mod_cast hn
  have hC0 : 0 ≤ C := (logAverage_nonneg u hn).trans hC
  have hsum := logAverage_sum_bound u C hn hC
  by_contra hnot
  push Not at hnot
  have hpos : Finset.univ.Nonempty (α:=P) := Finset.card_pos.mp (by simpa using (show 0<Fintype.card P by omega))
  have hs := Finset.sum_lt_sum_of_nonempty hpos (fun x _ => hnot x)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  nlinarith

omit [Fintype P] in
lemma log_cost_large (u : P → ℂ) (R : ℝ) (hR : 1 < R) (x y : P) (hxy : R < ‖u x-u y‖) :
    Real.log R ≤ logCost u x y := by
  have hne : x ≠ y := by intro he; subst y; simp at hxy; linarith
  rw [logCost,if_neg hne]
  have hl := Real.log_le_log (by linarith : 0<R) hxy.le
  exact hl.trans (le_abs_self _)

/-- A normalized empirical tail bound from the average logarithmic cost. -/
lemma normalized_tail_card (u : P → ℂ) (C : ℝ) (x : P)
    (hx : (∑ y, logCost u x y) ≤ C*(Fintype.card P : ℝ))
    (hn : 2 ≤ Fintype.card P) (R : ℝ) (hR : 1 < R) :
    ((Finset.univ.filter (fun y => R < ‖u y-u x‖)).card : ℝ)/(Fintype.card P : ℝ) ≤ C/Real.log R := by
  let A := Finset.univ.filter (fun y => R < ‖u y-u x‖)
  have hlog := Real.log_pos hR
  have hn0 : (0:ℝ)<Fintype.card P := by exact_mod_cast (show 0<Fintype.card P by omega)
  have hs : (A.card : ℝ)*Real.log R ≤ ∑ y, logCost u x y := by
    calc
      (A.card : ℝ)*Real.log R = ∑ y ∈ A, Real.log R := by simp
      _ ≤ ∑ y ∈ A, logCost u x y := by
        apply Finset.sum_le_sum
        intro y hy
        apply log_cost_large u R hR x y
        simpa only [norm_sub_rev] using (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y, logCost u x y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun y _ _ => logCost_nonneg u x y)
  apply (div_le_div_iff₀ hn0 hlog).mpr
  nlinarith

omit [Fintype P] in
lemma log_cost_close (u : P → ℂ) (hu : Function.Injective u) (z : ℂ) (r : ℝ)
    (_hr : 0<r) (_hr2 : r<1/2) (x y : P) (hx : ‖u x-z‖<r) (hy : ‖u y-z‖<r) (hxy : x≠y) :
    -Real.log (2*r) ≤ logCost u x y := by
  have hne : u x-u y ≠ 0 := sub_ne_zero.mpr (fun h => hxy (hu h))
  have hp := norm_pos_iff.mpr hne
  have hd : ‖u x-u y‖<2*r := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (u x) z (u y)
    rw [norm_sub_rev z] at hh
    linarith
  have hh := Real.log_le_log hp hd.le
  rw [logCost,if_neg hxy]
  have habs := neg_le_abs (Real.log ‖u x-u y‖)
  linarith

/-- The true n^-1 diagonal term in the concentration estimate. The points may
    be arbitrarily close; injectivity is the only geometric condition. -/
lemma small_ball_card (u : P → ℂ) (hu : Function.Injective u) (C : ℝ)
    (hn : 2 ≤ Fintype.card P) (hC : logAverage u ≤ C) (z : ℂ) (r : ℝ)
    (hr : 0<r) (hr2 : r<1/2) :
    (((Finset.univ.filter (fun x => ‖u x-z‖<r)).card : ℝ)/(Fintype.card P : ℝ))^2 ≤
      1/(Fintype.card P : ℝ)+C/(-Real.log (2*r)) := by
  let A := Finset.univ.filter (fun x => ‖u x-z‖<r)
  let T := -Real.log (2*r)
  have hT : 0<T := by dsimp [T]; exact neg_pos.mpr (Real.log_neg (by positivity) (by linarith))
  have hnR : (2:ℝ) ≤ Fintype.card P := by exact_mod_cast hn
  have hn0 : (0:ℝ)<Fintype.card P := by linarith
  have hC0 : 0 ≤ C := (logAverage_nonneg u hn).trans hC
  have ha : (A.card : ℝ) ≤ Fintype.card P := by exact_mod_cast Finset.card_le_univ A
  have ha0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have hsum := logAverage_sum_bound u C hn hC
  have hpoint : ∀ x y : P, (if x∈A ∧ y∈A ∧ x≠y then T else 0) ≤ logCost u x y := by
    intro x y
    split_ifs with h
    · exact log_cost_close u hu z r hr hr2 x y (Finset.mem_filter.mp h.1).2
        (Finset.mem_filter.mp h.2.1).2 h.2.2
    · exact logCost_nonneg _ _ _
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hpoint x y))
  have heq : (∑ x : P, ∑ y : P, if x∈A ∧ y∈A ∧ x≠y then T else 0) =
      (A.card : ℝ)*((A.card : ℝ)-1)*T := by
    have hrw (x : P) : (∑ y : P, if x∈A ∧ y∈A ∧ x≠y then T else 0) =
        if x∈A then ((A.card : ℝ)-1)*T else 0 := by
      by_cases hx : x∈A
      · simp only [hx,true_and,if_pos]
        have hf : Finset.univ.filter (fun y => y∈A ∧ x≠y)=A.erase x := by
          ext y; simp [ne_comm, and_comm]
        rw [← Finset.sum_filter,hf,Finset.sum_const,Finset.card_erase_of_mem hx,nsmul_eq_mul]
        rw [Nat.cast_sub (Finset.one_le_card.mpr ⟨x,hx⟩),Nat.cast_one]
      · simp [hx]
    simp_rw [hrw]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [heq] at hs
  have hcub : (A.card : ℝ)^2*T ≤ (Fintype.card P : ℝ)*T+C*(Fintype.card P : ℝ)^2 := by
    have hCT := mul_nonneg hC0 hn0.le
    have hAT := mul_le_mul_of_nonneg_right ha hT.le
    nlinarith
  change ((A.card : ℝ)/(Fintype.card P : ℝ))^2 ≤ 1/(Fintype.card P : ℝ)+C/T
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hn0)).mpr
  apply (mul_le_mul_iff_left₀ hT).mp
  have he : (1/(Fintype.card P : ℝ)+C/T)*(Fintype.card P : ℝ)^2*T =
      (Fintype.card P : ℝ)*T+C*(Fintype.card P : ℝ)^2 := by field_simp [ne_of_gt hn0, ne_of_gt hT]
  rw [he]
  exact hcub

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Hierarchy Variance Global NumberField MeasureTheory
open scoped BigOperators

lemma weighted_deviation {J : Type u2} [Fintype J] (p f : J → ℝ) (a : ℝ)
    (hp : ∀ j, 0≤ p j) (hs : ∑ j, p j=1) :
    (∑ j, p j*|f j-∑ k, p k*f k|) ≤ 2*∑ j, p j*|f j-a| := by
  have hm : |a-∑ j, p j*f j| ≤ ∑ j, p j*|f j-a| := by
    have he : a-(∑ j,p j*f j) = ∑ j,p j*(a-f j) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (hp j),abs_sub_comm]
  calc
    _ ≤ ∑ j, p j*(|f j-a|+|a-∑ k,p k*f k|) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (abs_sub_le (f j) a _) (hp j)
    _ = (∑ j,p j*|f j-a|)+|a-∑ k,p k*f k| := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := by linarith

variable {P : Type u3} [Fintype P] [DecidableEq P]

def pairMean (f : P → P → ℝ) : ℝ := ∑ x, ∑ y, pairProb Finset.univ x y * f x y

lemma pairWeight_nonneg (hn : 2≤ Fintype.card P) (x y : P) : 0 ≤ pairProb Finset.univ x y := by
  have hn' : (2:ℝ)≤ Fintype.card P := by exact_mod_cast hn
  simp only [pairProb,Finset.mem_univ,true_and,Finset.card_univ]
  split_ifs
  · exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
  · exact le_rfl

lemma pairMean_one (hn : 2≤ Fintype.card P) : pairMean (fun _ _ : P => 1)=1 := by
  simp only [pairMean,mul_one,sum_pairProb Finset.univ (by simpa using hn)]
  apply sum_prob
  exact Finset.card_pos.mp (by simpa using (show 0<Fintype.card P by omega))

lemma pairMean_mono (hn : 2≤ Fintype.card P) {f g : P → P → ℝ}
    (h : ∀ x y, x≠y → f x y≤ g x y) : pairMean f≤ pairMean g := by
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  by_cases hxy : x=y
  · subst y; simp [pairProb]
  · exact mul_le_mul_of_nonneg_left (h x y hxy) (pairWeight_nonneg hn x y)

lemma pairMean_add (f g : P → P → ℝ) : pairMean (fun x y => f x y+g x y)=pairMean f+pairMean g := by
  simp only [pairMean,mul_add,Finset.sum_add_distrib]

lemma pairMean_mul (c : ℝ) (f : P → P → ℝ) : pairMean (fun x y => c*f x y)=c*pairMean f := by
  simp only [pairMean,Finset.mul_sum]; congr 1; funext x
  apply Finset.sum_congr rfl; intro y _; ring

lemma pairMean_left (hn : 2≤ Fintype.card P) (f : P → ℝ) :
    pairMean (fun x _ => f x)=∑ x, prob Finset.univ x*f x := by
  simp only [pairMean,← Finset.sum_mul,sum_pairProb Finset.univ (by simpa using hn)]

lemma pairMean_right (hn : 2≤ Fintype.card P) (f : P → ℝ) :
    pairMean (fun _ y => f y)=∑ y, prob Finset.univ y*f y := by
  rw [pairMean,Finset.sum_comm]
  simp_rw [pairProb_symm Finset.univ _ _,← Finset.sum_mul,sum_pairProb Finset.univ (by simpa using hn)]

lemma pairMean_deviation (hn : 2≤ Fintype.card P) (f : P → P → ℝ) (a : ℝ) :
    pairMean (fun x y => |f x y-pairMean f|)≤2*pairMean (fun x y => |f x y-a|) := by
  have h := weighted_deviation (fun z : P×P => pairProb Finset.univ z.1 z.2)
    (fun z => f z.1 z.2) a (fun z => pairWeight_nonneg hn z.1 z.2)
    (by simpa only [Fintype.sum_prod_type,pairMean,mul_one] using pairMean_one (P:=P) hn)
  simpa only [Fintype.sum_prod_type,pairMean] using h

lemma pairMean_overlap (d : Depth P) (_hn : 2≤ Fintype.card P) :
    pairMean (weightedOverlap d.mass)=weightedIntegral d.mass (pairCell Finset.univ) := by
  exact (weighted_pair d.mass (pairProb Finset.univ)).symm

lemma depth_center_bound (d : Depth P) (hn : 2≤ Fintype.card P) :
    pairMean (fun x y => |d.value x y-d.M|) ≤ weightedIntegral d.mass (pairCell Finset.univ)+
      2*(∑ x, prob Finset.univ x*d.potential x) := by
  calc
    _ ≤ pairMean (fun x y => weightedOverlap d.mass x y+d.potential x+d.potential y) := by
      apply pairMean_mono hn
      intro x y hxy
      rw [show weightedOverlap d.mass x y=d.overlapLength x y hxy from d.mass_overlap hn x y hxy,
        d.depth_identity hn x y hxy]
      have hL := d.overlapLength_nonneg x y hxy
      have hx := d.potential_nonneg x
      have hy := d.potential_nonneg y
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by rw [pairMean_add,pairMean_add,pairMean_overlap d hn,pairMean_left hn,pairMean_right hn]; ring

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Hierarchy Variance Global NumberField MeasureTheory
open scoped BigOperators
variable {P : Type u4} [Fintype P] [DecidableEq P]

def singleScale (d : Depth P) : ℝ :=
  weightedIntegral d.mass (pairCell Finset.univ)+∑ x, prob Finset.univ x*d.potential x

lemma singleScale_nonneg (d : Depth P) : 0 ≤ singleScale d := by
  refine add_nonneg (Finset.sum_nonneg (fun C _ => mul_nonneg (d.mass_nonneg C) (pairCell_nonneg _ _))) ?_
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (d.potential_nonneg x)
  simp only [prob,Finset.mem_univ,ite_true]; positivity

lemma scaleEval_eq (d d' : Depth P) : scaleEval d d'=singleScale d+singleScale d' := by
  simp only [scaleEval,singleScale,massEval,potentialEval,mul_add,Finset.sum_add_distrib]; ring

lemma singleScale_le_left (d d' : Depth P) : singleScale d≤ scaleEval d d' := by
  rw [scaleEval_eq]; exact le_add_of_nonneg_right (singleScale_nonneg d')

lemma singleScale_le_right (d d' : Depth P) : singleScale d'≤ scaleEval d d' := by
  rw [scaleEval_eq]; exact le_add_of_nonneg_left (singleScale_nonneg d)

def rawDepth (u : P → ℂ) (x y : P) : ℝ := -Real.log ‖u x-u y‖
def pairGridError (u : P → ℂ) (ω : Grid.FullSample) (x y : P) : ℝ :=
  if x=y then 0 else |Grid.error ω (u x) (u y)|

lemma raw_center_grid_bound (u : P → ℂ) (d : Depth P) (ω : Grid.FullSample)
    (hn : 2≤ Fintype.card P) (hd : ∀ x y, x≠y → d.value x y=Grid.depth ω (u x) (u y)) :
    pairMean (fun x y => |rawDepth u x y-pairMean (rawDepth u)|) ≤
      4*singleScale d+2*pairMean (pairGridError u ω) := by
  have h1 := pairMean_deviation hn (rawDepth u) d.M
  have h2 : pairMean (fun x y => |rawDepth u x y-d.M|) ≤
      pairMean (fun x y => |d.value x y-d.M|)+pairMean (pairGridError u ω) := by
    rw [← pairMean_add]
    apply pairMean_mono hn
    intro x y hxy
    simp only [pairGridError,if_neg hxy]
    have he : rawDepth u x y-d.M=(d.value x y-d.M)-Grid.error ω (u x) (u y) := by
      rw [hd x y hxy]; simp only [rawDepth,Grid.error]; ring
    rw [he]
    exact abs_sub _ _
  have h3 := depth_center_bound d hn
  have hL : 0≤ weightedIntegral d.mass (pairCell Finset.univ) :=
    Finset.sum_nonneg (fun C _ => mul_nonneg (d.mass_nonneg C) (pairCell_nonneg _ _))
  unfold singleScale
  linarith

lemma pairGridError_integrable (u : P → ℂ) (hu : Function.Injective u) :
    Integrable (fun ω => pairMean (pairGridError u ω)) Grid.fullLaw := by
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro y _
  by_cases hxy : x=y
  · simp only [pairGridError,hxy,ite_true,mul_zero]; exact integrable_zero _ _ _
  · simpa only [pairGridError,if_neg hxy] using
      ((Grid.error_integrable_full (hu.ne hxy)).abs.const_mul (pairProb Finset.univ x y))

lemma mean_pairGridError (u : P → ℂ) (hu : Function.Injective u) (hn : 2≤ Fintype.card P) :
    (∫ ω, pairMean (pairGridError u ω) ∂ Grid.fullLaw)≤4 := by
  have hi (x y : P) : Integrable (fun ω => pairProb Finset.univ x y*pairGridError u ω x y) Grid.fullLaw := by
    by_cases hxy : x=y
    · simp only [pairGridError,hxy,ite_true,mul_zero]; exact integrable_zero _ _ _
    · simpa only [pairGridError,if_neg hxy] using
        ((Grid.error_integrable_full (hu.ne hxy)).abs.const_mul (pairProb Finset.univ x y))
  simp only [pairMean]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),integral_const_mul]
  calc
    _ ≤ ∑ x,∑ y,pairProb Finset.univ x y*4 := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro y _
      apply mul_le_mul_of_nonneg_left _ (pairWeight_nonneg hn x y)
      by_cases hxy : x=y
      · simp only [pairGridError,hxy,ite_true,integral_zero]; norm_num
      · simpa only [pairGridError,if_neg hxy] using Grid.mean_abs_error_full (hu.ne hxy)
    _ = 4 := by
      have h := pairMean_one (P:=P) hn
      simp only [pairMean,mul_one] at h
      simp only [← Finset.sum_mul,h,one_mul]

variable {K : Type u5} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)

omit [NumberField K] in
include h₁ h₂ in
lemma arch_log_center_bound (hn : 2≤ Fintype.card P) (v : InfinitePlace K) :
    pairMean (fun x y => |rawDepth (fun x => v.embedding (Z₁ x)) x y-
      pairMean (rawDepth (fun x => v.embedding (Z₁ x)))|) ≤ 4*archMean Z₁ Z₂ scaleEval v+8 := by
  let u : P → ℂ := fun x => v.embedding (Z₁ x)
  let L := pairMean (fun x y => |rawDepth u x y-pairMean (rawDepth u)|)
  have hu : Function.Injective u := v.embedding.injective.comp h₁
  have he := mean_pairGridError u hu hn
  have hbound : ∀ᵐ ω ∂ Grid.fullLaw, L≤4*scaleEval (arch Z₁ v ω) (arch Z₂ v ω)+2*pairMean (pairGridError u ω) := by
    filter_upwards [good_ae Z₁ h₁ v] with ω hgood
    have h := raw_center_grid_bound u (arch Z₁ v ω) ω hn (fun x y hxy => by simp [arch,hgood,hxy,u])
    have hs := singleScale_le_left (arch Z₁ v ω) (arch Z₂ v ω)
    dsimp only [L]
    linarith
  have hh := integral_mono_ae (integrable_const L)
    (((integrable_scaleEval Z₁ Z₂ h₁ h₂ hn v).const_mul 4).add ((pairGridError_integrable u hu).const_mul 2)) hbound
  simp only [Pi.add_apply] at hh
  rw [integral_add ((integrable_scaleEval Z₁ Z₂ h₁ h₂ hn v).const_mul 4)
    ((pairGridError_integrable u hu).const_mul 2),integral_const_mul,integral_const_mul] at hh
  simp only [integral_const,MeasureTheory.probReal_univ,one_smul] at hh
  change L≤4*archMean Z₁ Z₂ scaleEval v+8
  change L≤4*archMean Z₁ Z₂ scaleEval v+2*(∫ ω,pairMean (pairGridError u ω) ∂ Grid.fullLaw) at hh
  linarith

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Variance
variable {P : Type u6} [Fintype P] [DecidableEq P]

def logNormalize (u : P → ℂ) (x : P) : ℂ := (Real.exp (pairMean (rawDepth u)) : ℂ)*u x

lemma logNormalize_injective (u : P → ℂ) (hu : Function.Injective u) :
    Function.Injective (logNormalize u) := by
  intro x y h
  apply hu
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_ne_zero (pairMean (rawDepth u)))) h

lemma logAverage_pairMean (u : P → ℂ) :
    logAverage u=pairMean (fun x y => |Real.log ‖u x-u y‖|) := by
  unfold logAverage pairMean
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  by_cases hxy : x=y
  · simp [pairProb,logCost,hxy]
  · simp [pairProb,logCost,hxy,div_eq_mul_inv,mul_comm]

lemma logNormalize_log (u : P → ℂ) (hu : Function.Injective u) (x y : P) (hxy : x≠y) :
    Real.log ‖logNormalize u x-logNormalize u y‖=pairMean (rawDepth u)+Real.log ‖u x-u y‖ := by
  have hz : ‖u x-u y‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hu.ne hxy))
  simp only [logNormalize,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [Real.log_mul (Real.exp_ne_zero _) hz,Real.log_exp]

lemma logNormalize_bound (u : P → ℂ) (hu : Function.Injective u) (hn : 2≤Fintype.card P) :
    logAverage (logNormalize u)=pairMean (fun x y => |rawDepth u x y-pairMean (rawDepth u)|) := by
  rw [logAverage_pairMean]
  apply le_antisymm
  all_goals
    apply pairMean_mono hn
    intro x y hxy
    rw [logNormalize_log u hu x y hxy]
    have he : |pairMean (rawDepth u)+Real.log ‖u x-u y‖|=|rawDepth u x y-pairMean (rawDepth u)| := by
      rw [← abs_neg]; congr 1; unfold rawDepth; ring
    rw [he]

lemma logAverage_translate (u : P → ℂ) (b : ℂ) : logAverage (fun x => u x+b)=logAverage u := by
  simp only [logAverage,logCost,add_sub_add_right_eq_sub]

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/EmpiricalCompactness.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/EmpiricalCompactness.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace WeakPinned.Bounded
open scoped Classical
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

variable {V : Type u1} {X : Type u2} [Fintype V] [MeasurableSpace X] [MeasurableSingletonClass X]

def uniformLaw (U : V → X) : Measure X := finiteLaw (fun _ => (Fintype.card V:ℝ)⁻¹) U

omit [MeasurableSingletonClass X] in
lemma uniformLaw_probability (U : V → X) (hn : 0<Fintype.card V) : IsProbabilityMeasure (uniformLaw U) := by
  apply finiteLaw_probability
  · intro; positivity
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')

def uniformProbability (U : V → X) (hn : 0<Fintype.card V) : ProbabilityMeasure X :=
  ⟨uniformLaw U,uniformLaw_probability U hn⟩

lemma uniformLaw_apply (U : V → X) (s : Set X) [DecidablePred (fun x => U x∈s)] :
    uniformLaw U s=ENNReal.ofReal (((Finset.univ.filter (fun x => U x∈s)).card:ℝ)/(Fintype.card V:ℝ)) := by
  simp only [uniformLaw,finiteLaw,Measure.finsetSum_apply,Measure.smul_apply,
    smul_eq_mul,Measure.dirac_apply,Set.indicator_apply,Pi.one_apply,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

omit [MeasurableSingletonClass X] in
lemma uniformLaw_map {Y : Type u3} [MeasurableSpace Y] (U : V → X) (f : X → Y) (hf : Measurable f) :
    (uniformLaw U).map f=uniformLaw (f ∘ U) := finiteLaw_map _ _ _ hf

variable {P : ℕ → Type u4} [∀ n,Fintype (P n)] [∀ n,DecidableEq (P n)]

lemma normalized_empirical_nonatomic (u : ∀ n,P n → ℂ) (x : ∀ n,P n)
    (hu : ∀ n,Function.Injective (u n)) (hn : ∀ n,2≤Fintype.card (P n))
    (hcard : Tendsto (fun n => (Fintype.card (P n):ℝ)) atTop atTop)
    (C : ℝ) (hC : 0≤C) (hlog : ∀ n,logAverage (u n)≤C)
    (hx : ∀ n,(∑ y,logCost (u n) (x n) y)≤C*(Fintype.card (P n):ℝ))
    (β : ProbabilityMeasure Sphere)
    (ht : Tendsto (fun n => uniformProbability (fun y => ((u n y-u n (x n)):Sphere))
      (by have := hn n; omega)) atTop (𝓝 β)) :
    NullSingletonClass (β:Measure Sphere) := by
  apply weak_limit_nonatomic ht
  · intro ε hε
    let R := Real.exp (C/ε+1)
    have hR : 1<R := by dsimp [R]; rw [Real.one_lt_exp_iff]; positivity
    refine ⟨R,Eventually.of_forall (fun n => ?_)⟩
    change uniformLaw (fun y => ((u n y-u n (x n)):Sphere)) _≤_
    rw [uniformLaw_apply]
    apply ENNReal.ofReal_le_ofReal
    have hh := normalized_tail_card (u n) C (x n) (hx n) (hn n) R hR
    have hs : (Finset.univ.filter (fun y => (((u n y-u n (x n)):Sphere))∈
        (OnePoint.some '' Metric.closedBall (0:ℂ) R)ᶜ))=
        Finset.univ.filter (fun y => R<‖u n y-u n (x n)‖) := by
      ext y
      simp [Metric.mem_closedBall,dist_eq_norm]
    change (((Finset.univ.filter (fun y => (((u n y-u n (x n)):Sphere))∈
      (OnePoint.some '' Metric.closedBall (0:ℂ) R)ᶜ)).card:ℝ)/(Fintype.card (P n):ℝ))≤ε
    rw [hs]
    apply hh.trans
    rw [show Real.log R=C/ε+1 by simp [R]]
    apply (div_le_iff₀ (by positivity : 0<C/ε+1)).mpr
    have he : ε*(C/ε+1)=C+ε := by field_simp
    rw [he]
    linarith
  · intro z ε hε
    let T := 2*C/ε^2+1
    let r := Real.exp (-T)/2
    have hT : 0<T := by dsimp [T]; positivity
    have hr : 0<r := by dsimp [r]; positivity
    have hr2 : r<1/2 := by dsimp [r]; have hh := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT); linarith
    have hsmall : Tendsto (fun n => 1/(Fintype.card (P n):ℝ)) atTop (𝓝 0) := by simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp hcard)
    have hsmall' : ∀ᶠ n in atTop,1/(Fintype.card (P n):ℝ)≤ε^2/2 :=
      hsmall.eventually_le_const (by positivity)
    refine ⟨r,hr,hsmall'.mono (fun n hn' => ?_)⟩
    change uniformLaw (fun y => ((u n y-u n (x n)):Sphere)) _≤_
    rw [uniformLaw_apply]
    apply ENNReal.ofReal_le_ofReal
    have hs : (Finset.univ.filter (fun y => (((u n y-u n (x n)):Sphere))∈
        OnePoint.some '' Metric.ball z r))=
        Finset.univ.filter (fun y => ‖u n y-(z+u n (x n))‖<r) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_image,OnePoint.coe_eq_coe,exists_eq_right,
        Metric.mem_ball,dist_eq_norm]
      ring_nf
    rw [hs]
    have hh := small_ball_card (u n) (hu n) C (hn n) (hlog n) (z+u n (x n)) r hr hr2
    have hl : -Real.log (2*r)=T := by
      rw [show 2*r=Real.exp (-T) by dsimp [r]; ring,Real.log_exp,neg_neg]
    rw [hl] at hh
    have hCT : C/T≤ε^2/2 := by
      apply (div_le_iff₀ hT).mpr
      have he : ε^2/2*T=C+ε^2/2 := by dsimp [T]; field_simp
      rw [he]
      linarith [sq_nonneg ε]
    nlinarith

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/FiniteMixtures.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/FiniteMixtures.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: omit graph-specific results.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7

section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace WeakPinned.Bounded

variable {I : Type u1} {V : Type u2} {X : Type u3} {Y : Type u4} [Fintype I] [Fintype V]
  [MeasurableSpace X] [MeasurableSpace Y]

lemma finiteLaw_fst (w : I → ℝ) (p : I → V → ℝ) (U : I → X)
    (hw : ∀ i,0≤w i) (hp : ∀ i x,0≤p i x) (hpsum : ∀ i,∑ x,p i x=1) :
    finiteLaw (edgeWeight w p) (fun r => U r.1)=finiteLaw w U := by
  unfold finiteLaw edgeWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← Finset.sum_smul,← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hw i) (hp i x)),
    ← Finset.mul_sum,hpsum,mul_one]

lemma tripleLaw_edge (w : I → ℝ) (p : I → V → ℝ) (U : I × V → X)
    (hw : ∀ i,0≤w i) (hp : ∀ i x,0≤p i x) (hpsum : ∀ i,∑ x,p i x=1) :
    finiteLaw (tripleWeight w p) (fun r => U (r.1,r.2.1))=finiteLaw (edgeWeight w p) U := by
  unfold finiteLaw tripleWeight edgeWeight
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  rw [show (∑ z,∑ t, ENNReal.ofReal (w i*p i x*p i z*p i t) • Measure.dirac (U (i,x))) =
    ∑ z,ENNReal.ofReal (w i*p i x*p i z) • Measure.dirac (U (i,x)) by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_smul,← ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hp i x)) (hp i z)) (hp i t)),
        ← Finset.mul_sum,hpsum,mul_one]]
  rw [← Finset.sum_smul,← ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (mul_nonneg (hw i) (hp i x)) (hp i z)),
    ← Finset.mul_sum,hpsum,mul_one]

end WeakPinned.Bounded
end
end
end OAI

end

-- Adapted from Erdos1087/ChartLimits.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ChartLimits.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: weighted sampling, no edge domination claim.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded

variable {X : Type u1} {Y : Type u2} [MeasurableSpace X] [MeasurableSpace Y]

lemma chart_probability (j : X → Y) (hj : MeasurableEmbedding j)
    (μ : Measure Y) [IsProbabilityMeasure μ] (hfin : ∀ᵐ y ∂  μ,y∈range j) :
    IsProbabilityMeasure (μ.comap j) := by
  constructor
  rw [hj.comap_apply,image_univ]
  exact measure_eq_measure_of_null_sdiff (subset_univ _) (by
    convert ae_iff.mp hfin using 2
    ext y
    simp) |>.trans measure_univ

lemma chart_map_comap (j : X → Y) (hj : MeasurableEmbedding j)
    (μ : Measure Y) (hfin : ∀ᵐ y ∂  μ,y∈range j) : (μ.comap j).map j=μ := by
  rw [hj.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem hfin

lemma chart_ae_iff (j : X → Y) (hj : MeasurableEmbedding j) (μ : Measure Y)
    {s : Set X} : (∀ᵐ x ∂  μ.comap j,x∈s) ↔ μ (j '' sᶜ)=0 := by
  rw [ae_iff,hj.comap_apply]
  rfl

variable [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]

lemma weak_chart_closed (j : X → Y) (hj : Topology.IsOpenEmbedding j)
    [HasOuterApproxClosed Y] (α : ℕ → ProbabilityMeasure Y) (β : ProbabilityMeasure Y)
    (ht : Tendsto α atTop (𝓝 β)) (s : Set X) (hs : IsClosed s)
    (hα : ∀ n,(α n : Measure Y) (j '' sᶜ)=0) :
    ∀ᵐ x ∂  (β : Measure Y).comap j,x∈s := by
  rw [chart_ae_iff j hj.measurableEmbedding]
  apply le_antisymm _ zero_le
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
    (hj.isOpenMap _ hs.isOpen_compl)).trans
  apply liminf_le_of_frequently_le'
  exact (Eventually.of_forall (fun n => le_of_eq (hα n))).frequently

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded

lemma map_transport {A : Type u3} {B : Type u4} {X : Type u5} {Y : Type u6} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y] (j : A → X) (k : B → Y)
    (hj : Measurable j) (hk : MeasurableEmbedding k)
    (f : A → B) (g : X → Y) (hf : Measurable f) (hg : Measurable g)
    (μ : Measure A) (ν : Measure B) (hcomm : k ∘ f=g ∘ j)
    (hm : (μ.map j).map g=ν.map k) : μ.map f=ν := by
  apply hk.map_injective
  rw [Measure.map_map hk.measurable hf,hcomm,← Measure.map_map hg hj]
  exact hm

lemma map_pull_ac {A : Type u7} {B : Type u8} [MeasurableSpace A] [MeasurableSpace B]
    (j : A → B) (hj : MeasurableEmbedding j) (μ ν : Measure A)
    (h : μ.map j ≪ ν.map j) : μ≪ν := by
  intro s hs
  have hν : ν.map j (j '' s)=0 := by
    rw [hj.map_apply,hj.injective.preimage_image]
    exact hs
  have hμ := h hν
  rwa [hj.map_apply,hj.injective.preimage_image] at hμ

lemma map_full_range {A : Type u9} {B : Type u10} [MeasurableSpace A] [MeasurableSpace B]
    (j : A → B) (hj : MeasurableEmbedding j) (μ : Measure A) :
    ∀ᵐ x ∂ μ.map j,x∈range j := by
  apply (ae_map_iff hj.measurable.aemeasurable hj.measurableSet_range).mpr
  exact Eventually.of_forall (fun _ => mem_range_self _)

abbrev pairCoe : ℂ × ℂ → Sphere × Sphere := Prod.map OnePoint.some OnePoint.some
abbrev quadCoe : Quad ℂ → Quad Sphere := Prod.map OnePoint.some
  (Prod.map OnePoint.some pairCoe)
abbrev expandedCoe : Expanded ℂ → Expanded Sphere := Prod.map quadCoe (Prod.map pairCoe pairCoe)

lemma pairCoe_open : Topology.IsOpenEmbedding pairCoe :=
  OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe

lemma quadCoe_open : Topology.IsOpenEmbedding quadCoe :=
  OnePoint.isOpenEmbedding_coe.prodMap (OnePoint.isOpenEmbedding_coe.prodMap pairCoe_open)

lemma expandedCoe_open : Topology.IsOpenEmbedding expandedCoe :=
  quadCoe_open.prodMap (pairCoe_open.prodMap pairCoe_open)

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace WeakPinned.Bounded
open Variance
variable {V : Type u11} {I : Type u12} [Fintype V] [DecidableEq V] [Fintype I]
variable (G : Erdos1087.Sampling V I)
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

omit [Fintype V] [Fintype I] in
lemma graph_edgeWeight_nonneg (r : I × V) :
    0≤edgeWeight G.fiberWeight (fun e => prob (G.targets e)) r :=
  mul_nonneg (G.fiberWeight_nonneg _) (Erdos1087.prob_pos _ _)

omit [Fintype V] [Fintype I] in
lemma graph_tripleWeight_nonneg (r : I × V × V × V) :
    0≤tripleWeight G.fiberWeight (fun e => prob (G.targets e)) r :=
  mul_nonneg (mul_nonneg (mul_nonneg (G.fiberWeight_nonneg _) (Erdos1087.prob_pos _ _))
    (Erdos1087.prob_pos _ _)) (Erdos1087.prob_pos _ _)

def edgeProbability (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) : ProbabilityMeasure (Quad Sphere) :=
  finiteProbability (edgeWeight G.fiberWeight (fun e => prob (G.targets e)))
    (edgeValue G.source U₁ U₂) (graph_edgeWeight_nonneg G)
      (sum_edgeWeight _ _ (G.sum_fiberWeight hG) (fun e => sum_prob _ (hB e)))

def expandedProbability (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) : ProbabilityMeasure (Expanded Sphere) :=
  finiteProbability (tripleWeight G.fiberWeight (fun e => prob (G.targets e)))
    (tripleValue G.source U₁ U₂) (graph_tripleWeight_nonneg G)
      (sum_tripleWeight _ _ (G.sum_fiberWeight hG) (fun e => sum_prob _ (hB e)))

lemma expandedProbability_edge (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) :
    (expandedProbability G U₁ U₂ hG hB:Measure (Expanded Sphere)).map Prod.fst=
      (edgeProbability G U₁ U₂ hG hB:Measure (Quad Sphere)) := by
  change (finiteLaw _ _).map _=finiteLaw _ _
  rw [finiteLaw_map _ _ _ measurable_fst]
  exact tripleLaw_edge G.fiberWeight (fun e => prob (G.targets e)) (edgeValue G.source U₁ U₂) G.fiberWeight_nonneg (fun e => Erdos1087.prob_pos _) (fun e => sum_prob _ (hB e))

end WeakPinned.Bounded
end
end
end OAI

end

-- Adapted from Erdos1087/GridBounds.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/GridBounds.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Grid

def level (ω : FullSample) (r : ℝ) : ℤ := ⌊(-r-ω.1.1)/Real.log 2⌋

def label (ω : FullSample) (r : ℝ) (z : ℂ) : ℤ × ℤ :=
  (bin ((2:ℝ)^level ω r) (shiftZ (level ω r) ω.2.1) (rotatePair ω.1.1 ω.1.2 z).1,
   bin ((2:ℝ)^level ω r) (shiftZ (level ω r) ω.2.2) (rotatePair ω.1.1 ω.1.2 z).2)

lemma regular_pair_ae (z w : ℂ) :
    ∀ᵐ ω ∂ fullLaw,
      (∃ m, shareAt m ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w)) ∧
      (∀ m, shareAt m ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w) →
        shareAt (m+1) ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w)) := by
  have hm (m : ℤ) : MeasurableSet {ω : FullSample | shareAt m ω.2
      (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w)} :=
    measurableSet_shareAt_param measurable_snd
      ((measurable_rotatePair z).comp measurable_fst) ((measurable_rotatePair w).comp measurable_fst) m
  have hs : MeasurableSet {ω : FullSample |
      (∃ m, shareAt m ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w)) ∧
      (∀ m, shareAt m ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w) →
        shareAt (m+1) ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w))} := by
    simp only [Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall]
    refine (MeasurableSet.iUnion hm).inter (MeasurableSet.iInter (fun m => ?_))
    convert (hm m).compl.union (hm (m+1)) using 1
    ext ω
    exact imp_iff_not_or
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  filter_upwards with p
  have hn : ∀ᵐ ω ∂ squareLaw, ∀ m, shareAt m ω (rotatePair p.1 p.2 z) (rotatePair p.1 p.2 w) →
      shareAt (m+1) ω (rotatePair p.1 p.2 z) (rotatePair p.1 p.2 w) := by
    exact eventually_countable_forall.mpr (fun m => shareAt_nested_ae m _ _)
  filter_upwards [share_eventually_exists (rotatePair p.1 p.2 z) (rotatePair p.1 p.2 w),hn] with ω he hn
  obtain ⟨n,he⟩ := he
  exact ⟨⟨(n:ℤ),he⟩,hn⟩

lemma label_eq_iff {ω : FullSample} {z w : ℂ} (hzw : z≠w)
    (he : ∃ m, shareAt m ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w))
    (hn : ∀ m, shareAt m ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w) →
      shareAt (m+1) ω.2 (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w)) (r : ℝ) :
    label ω r z=label ω r w ↔ r≤depth ω z w := by
  rw [show label ω r z=label ω r w ↔ shareAt (level ω r) ω.2
    (rotatePair ω.1.1 ω.1.2 z) (rotatePair ω.1.1 ω.1.2 w) by simp only [label,Prod.mk.injEq,shareAt]]
  rw [shareAt_iff_minScale_le (rotatePair_ne _ _ hzw) he hn]
  unfold level depth gridDepth
  rw [Int.le_floor,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  constructor <;> intro h <;> linarith

/-- Side length in the original (unrotated) plane, after scaling by exp m. -/
def side (ω : FullSample) (r m : ℝ) : ℝ := Real.exp (m+ω.1.1)*(2:ℝ)^level ω r

lemma side_pos (ω : FullSample) (r m : ℝ) : 0<side ω r m := by unfold side; positivity

lemma log_side (ω : FullSample) (r m : ℝ) :
    Real.log (side ω r m)=m+ω.1.1+(level ω r:ℝ)*Real.log 2 := by
  unfold side
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_exp,Real.log_zpow]

lemma side_bounds (ω : FullSample) (r m : ℝ) :
    Real.exp (m-r)/2 < side ω r m ∧ side ω r m ≤ Real.exp (m-r) := by
  have hl := Int.floor_le ((-r-ω.1.1)/Real.log 2)
  have hu := Int.lt_floor_add_one ((-r-ω.1.1)/Real.log 2)
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl' := (le_div_iff₀ hp).mp hl
  have hu' := (div_lt_iff₀ hp).mp hu
  change (level ω r:ℝ)*Real.log 2≤ -r-ω.1.1 at hl'
  change -r-ω.1.1<((level ω r:ℝ)+1)*Real.log 2 at hu'
  constructor
  · rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_sub]
    rw [← Real.exp_log (side_pos ω r m),Real.exp_lt_exp,log_side]
    nlinarith
  · rw [← Real.exp_log (side_pos ω r m),Real.exp_le_exp,log_side]
    linarith

lemma label_diameter {ω : FullSample} {r m : ℝ} {z w : ℂ}
    (h : label ω r z=label ω r w) :
    ‖(Real.exp m:ℂ)*z-(Real.exp m:ℂ)*w‖ < 2*side ω r m := by
  have h₁ := shares_gap (by positivity : 0<(2:ℝ)^level ω r) (congrArg Prod.fst h)
  have h₂ := shares_gap (by positivity : 0<(2:ℝ)^level ω r) (congrArg Prod.snd h)
  have hh := (rotatePair_gaps ω.1.1 ω.1.2 z w).1
  have hm := mul_lt_mul_of_pos_left (show Real.exp (-ω.1.1)*‖z-w‖ < 2*(2:ℝ)^level ω r by linarith)
    (Real.exp_pos (m+ω.1.1))
  have he : Real.exp (m+ω.1.1)*Real.exp (-ω.1.1)=Real.exp m := by rw [← Real.exp_add]; congr 1; ring
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  unfold side
  rw [← mul_assoc,he] at hm
  nlinarith

end WeakPinned.Grid

namespace WeakPinned.Global
open NumberField Hierarchy
variable {P : Type u1} {K : Type u2} [Fintype P] [DecidableEq P] [Field K] [NumberField K]
variable (Z : P → K) (hZ : Function.Injective Z) (v : InfinitePlace K)

omit [NumberField K] in
include hZ in
lemma arch_label_ae : ∀ᵐ ω ∂ Grid.fullLaw, ∀ r x y,
    (arch Z v ω).share r x y ↔ Grid.label ω r (v.embedding (Z x))=Grid.label ω r (v.embedding (Z y)) := by
  have hr : ∀ᵐ ω ∂ Grid.fullLaw, ∀ x y,
      (∃ m, Grid.shareAt m ω.2 (Grid.rotatePair ω.1.1 ω.1.2 (v.embedding (Z x))) (Grid.rotatePair ω.1.1 ω.1.2 (v.embedding (Z y)))) ∧
      (∀ m, Grid.shareAt m ω.2 (Grid.rotatePair ω.1.1 ω.1.2 (v.embedding (Z x))) (Grid.rotatePair ω.1.1 ω.1.2 (v.embedding (Z y))) →
        Grid.shareAt (m+1) ω.2 (Grid.rotatePair ω.1.1 ω.1.2 (v.embedding (Z x))) (Grid.rotatePair ω.1.1 ω.1.2 (v.embedding (Z y)))) := by
    simp only [Filter.eventually_all]
    exact fun x y => Grid.regular_pair_ae _ _
  filter_upwards [good_ae Z hZ v,hr] with ω hg hr
  intro r x y
  by_cases hxy : x=y
  · subst y; simp [Depth.share]
  · rw [Depth.share,or_iff_right hxy]
    change (r ≤ if good Z v ω ∧ x≠y then Grid.depth ω (v.embedding (Z x)) (v.embedding (Z y)) else 0) ↔ _
    rw [if_pos ⟨hg,hxy⟩]
    exact (Grid.label_eq_iff (embedding_ne Z hZ v hxy) (hr x y).1 (hr x y).2 r).symm

end WeakPinned.Global

end
end
section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Grid

lemma bin_gap {l : ℝ} (hl : 0<l) (s x y : ℝ) :
    |(bin l s x : ℝ)-(bin l s y : ℝ)| < |x-y|/l+1 := by
  have hx := Int.floor_le ((x-s)/l)
  have hy := Int.lt_floor_add_one ((y-s)/l)
  have hx' := Int.lt_floor_add_one ((x-s)/l)
  have hy' := Int.floor_le ((y-s)/l)
  have hh : (x-s)/l-(y-s)/l=(x-y)/l := by ring
  have hle := div_le_div_of_nonneg_right (le_abs_self (x-y)) hl.le
  have hge := div_le_div_of_nonneg_right (neg_abs_le (x-y)) hl.le
  rw [neg_div] at hge
  unfold bin
  apply abs_lt.mpr
  constructor <;> linarith

lemma scaled_ratio (ω : FullSample) (r m : ℝ) (z w : ℂ) :
    Real.exp (-ω.1.1)*‖z-w‖/(2:ℝ)^level ω r =
      ‖(Real.exp m:ℂ)*z-(Real.exp m:ℂ)*w‖/side ω r m := by
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  unfold side
  have he : Real.exp (-ω.1.1)*Real.exp (m+ω.1.1)=Real.exp m := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp
  nlinarith [congrArg (fun t : ℝ => ‖z-w‖*t) he]

lemma label_gap (ω : FullSample) (r m : ℝ) (z w : ℂ) :
    |((label ω r z).1:ℝ)-((label ω r w).1:ℝ)| <
      ‖(Real.exp m:ℂ)*z-(Real.exp m:ℂ)*w‖/side ω r m+1 ∧
    |((label ω r z).2:ℝ)-((label ω r w).2:ℝ)| <
      ‖(Real.exp m:ℂ)*z-(Real.exp m:ℂ)*w‖/side ω r m+1 := by
  have h₁ : |(rotatePair ω.1.1 ω.1.2 z).1-(rotatePair ω.1.1 ω.1.2 w).1|≤
      Real.exp (-ω.1.1)*‖z-w‖ := by
    simpa only [← norm_rotateC ω.1.1 ω.1.2 (z-w),rotateC_sub,rotatePair,Complex.sub_re] using
      Complex.abs_re_le_norm (rotateC ω.1.1 ω.1.2 z-rotateC ω.1.1 ω.1.2 w)
  have h₂ : |(rotatePair ω.1.1 ω.1.2 z).2-(rotatePair ω.1.1 ω.1.2 w).2|≤
      Real.exp (-ω.1.1)*‖z-w‖ := by
    simpa only [← norm_rotateC ω.1.1 ω.1.2 (z-w),rotateC_sub,rotatePair,Complex.sub_im] using
      Complex.abs_im_le_norm (rotateC ω.1.1 ω.1.2 z-rotateC ω.1.1 ω.1.2 w)
  have hp : 0<(2:ℝ)^level ω r := by positivity
  constructor
  · exact (bin_gap hp _ _ _).trans_le (add_le_add
      ((div_le_div_of_nonneg_right h₁ hp.le).trans_eq (scaled_ratio ω r m z w)) le_rfl)
  · exact (bin_gap hp _ _ _).trans_le (add_le_add
      ((div_le_div_of_nonneg_right h₂ hp.le).trans_eq (scaled_ratio ω r m z w)) le_rfl)

/-- A uniform bound on the number of occupied squares meeting the disk.
Only the lower bound on the actual side is needed. -/
lemma card_labels_bound {P : Type u3} [DecidableEq P] (A : Finset P) (u : P → ℂ)
    (ω : FullSample) (r m : ℝ) (b : ℂ) (R L : ℝ) (M : ℕ)
    (hR : 0≤R) (hL : 0<L) (hside : L ≤ side ω r m)
    (hM : 2*R/L+1≤M)
    (hA : ∀ x∈A, ‖(Real.exp m:ℂ)*u x+b‖≤R) :
    (A.image (fun x => label ω r (u x))).card ≤ (2*M+1)^2 := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨x₀,hx₀⟩
  · simp [h]
  let l₀ := label ω r (u x₀)
  have hd (x : P) (hx : x∈A) :
      ‖(Real.exp m:ℂ)*u x-(Real.exp m:ℂ)*u x₀‖≤2*R := by
    rw [show (Real.exp m:ℂ)*u x-(Real.exp m:ℂ)*u x₀=
      ((Real.exp m:ℂ)*u x+b)-((Real.exp m:ℂ)*u x₀+b) by ring]
    exact (norm_sub_le _ _).trans (by linarith [hA x hx,hA x₀ hx₀])
  have hg (x : P) (hx : x∈A) :
      |((label ω r (u x)).1:ℝ)-(l₀.1:ℝ)|≤M ∧
      |((label ω r (u x)).2:ℝ)-(l₀.2:ℝ)|≤M := by
    have hb : ‖(Real.exp m:ℂ)*u x-(Real.exp m:ℂ)*u x₀‖/side ω r m+1≤M := by
      apply le_trans _ hM
      apply add_le_add _ le_rfl
      exact div_le_div₀ (by positivity) (hd x hx) hL hside
    exact ⟨(label_gap ω r m _ _).1.le.trans hb,(label_gap ω r m _ _).2.le.trans hb⟩
  have hs : A.image (fun x => label ω r (u x)) ⊆
      (Finset.Icc (l₀.1-(M:ℤ)) (l₀.1+(M:ℤ))) ×ˢ
      (Finset.Icc (l₀.2-(M:ℤ)) (l₀.2+(M:ℤ))) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have hh := hg x hx
    rcases abs_le.mp hh.1 with ⟨ha,hb⟩
    rcases abs_le.mp hh.2 with ⟨hc,hd⟩
    simp only [Finset.mem_product,Finset.mem_Icc]
    constructor
    · constructor
      · exact_mod_cast (show (l₀.1:ℝ)-(M:ℝ)≤((label ω r (u x)).1:ℝ) by linarith)
      · exact_mod_cast (show ((label ω r (u x)).1:ℝ)≤(l₀.1:ℝ)+(M:ℝ) by linarith)
    · constructor
      · exact_mod_cast (show (l₀.2:ℝ)-(M:ℝ)≤((label ω r (u x)).2:ℝ) by linarith)
      · exact_mod_cast (show ((label ω r (u x)).2:ℝ)≤(l₀.2:ℝ)+(M:ℝ) by linarith)
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ = (2*M+1)^2 := by
      rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
      have he (z : ℤ) : (z+(M:ℤ)+1-(z-(M:ℤ))).toNat=2*M+1 := by omega
      rw [he,he,pow_two]

end WeakPinned.Grid

end
end

end OAI

end

-- Adapted from Erdos1087/PartitionIntegrals.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/PartitionIntegrals.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Hierarchy.Depth
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable (d : Depth P)

lemma sum_by_cells (r : ℝ) (f : P → ℝ) :
    (∑ C ∈ d.cells r, ∑ x∈C, f x)=∑ x,f x := by
  have hh (x : P) : (∑ C ∈ d.cells r, if x∈C then f x else 0)=f x := by
    rw [Finset.sum_eq_single (d.cell r x)]
    · simp [d.share_refl]
    · intro C hC hne
      rw [if_neg]
      exact fun hx => hne (d.cell_of_mem hC hx)
    · simp
  calc
    _ = ∑ C ∈ d.cells r, ∑ x, if x∈C then f x else 0 := by simp
    _ = ∑ x, ∑ C ∈ d.cells r, if x∈C then f x else 0 := Finset.sum_comm
    _ = _ := by simp_rw [hh]

lemma sum_cell_value (r : ℝ) (p : P → ℝ) (v : Finset P → ℝ) :
    (∑ x,p x*v (d.cell r x))=∑ C∈d.cells r, v C*(∑ x∈C,p x) := by
  rw [← d.sum_by_cells r (fun x => p x*v (d.cell r x))]
  apply Finset.sum_congr rfl
  intro C hC
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← d.cell_of_mem hC hx]
  ring

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Bounded
open Hierarchy Variance
variable {P : Type u2} [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
lemma weighted_test_bound (p f g : P → ℝ) (hp : ∀ x,0 ≤ p x) (h1 : ∑ x,p x=1)
    (η : ℝ) (hfg : ∀ x,|f x-g x| ≤ η) :
    |(∑ x,p x*f x)-(∑ x,p x*g x)| ≤ η := by
  rw [← Finset.sum_sub_distrib]
  calc
    _  ≤  ∑ x, |p x*f x-p x*g x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x,p x*|f x-g x| := by simp_rw [← mul_sub,abs_mul,abs_of_nonneg (hp _)]
    _  ≤  ∑ x,p x*η := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hp x))
    _ = η := by rw [← Finset.sum_mul,h1,one_mul]

lemma partition_test_bound (d : Depth P) (r : ℝ) (p a f : P → ℝ)
    (hp : ∀ x,0 ≤ p x) (ha : ∀ x,0 ≤ a x) (hp1 : ∑ x,p x=1) (ha1 : ∑ x,a x=1)
    (A : Finset (Finset P)) (hA : A⊆d.cells r) (v : Finset P → ℝ) (η H : ℝ)
    (hf : ∀ x,|f x-v (d.cell r x)| ≤ η)
    (hv : ∀ C∈d.cells r, |v C| ≤ if C∈A then H else 0) :
    |(∑ x,p x*f x)-(∑ x,a x*f x)|  ≤
      2*η+H*(∑ C∈A, |(∑ x∈C,p x)-(∑ x∈C,a x)|) := by
  have hpa : |(∑ x,p x*v (d.cell r x))-(∑ x,a x*v (d.cell r x))| ≤
      H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|) := by
    rw [d.sum_cell_value,d.sum_cell_value,← Finset.sum_sub_distrib]
    calc
      _  ≤  ∑ C∈d.cells r, |v C*(∑ x∈C,p x)-v C*(∑ x∈C,a x)| := Finset.abs_sum_le_sum_abs _ _
      _  ≤  ∑ C∈d.cells r, if C∈A then H*|(∑ x∈C,p x)-(∑ x∈C,a x)| else 0 := by
        apply Finset.sum_le_sum
        intro C hC
        rw [← mul_sub,abs_mul]
        simpa only [ite_mul,zero_mul] using mul_le_mul_of_nonneg_right (hv C hC) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hA,Finset.mul_sum]
  have h₁ := weighted_test_bound p f (fun x => v (d.cell r x)) hp hp1 η hf
  have h₂ := weighted_test_bound a f (fun x => v (d.cell r x)) ha ha1 η hf
  have hh := abs_add_three ((∑ x,p x*f x)-(∑ x,p x*v (d.cell r x)))
    ((∑ x,p x*v (d.cell r x))-(∑ x,a x*v (d.cell r x)))
    ((∑ x,a x*v (d.cell r x))-(∑ x,a x*f x))
  rw [abs_sub_comm (∑ x,a x*v (d.cell r x))] at hh
  convert le_trans hh (by linarith : _ ≤ 2*η+H*(∑ C∈A, |(∑ x∈C,p x)-(∑ x∈C,a x)|)) using 1
  congr 1
  ring

lemma cellProb_compl (B C : Finset P) (hB : B.Nonempty) :
    cellProb B Cᶜ=1-cellProb B C := by
  rw [← sum_prob_cell,← sum_prob_cell,← sum_prob B hB]
  have hh := Finset.sum_compl_add_sum C (prob B)
  linarith

variable {I : Type u3} [Fintype I]

def meanCellDiscrep (w : I → ℝ) (B : I → Finset P) (C : Finset P) : ℝ :=
  ∑ i,w i*|cellProb (B i) C-cellProb Finset.univ C|

lemma meanCellDiscrep_nonneg (w : I → ℝ) (B : I → Finset P) (hw : ∀ i,0 ≤ w i) (C : Finset P) :
    0 ≤ meanCellDiscrep w B C := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (abs_nonneg _))

lemma meanCellDiscrep_compl (w : I → ℝ) (B : I → Finset P) (hB : ∀ i,(B i).Nonempty)
    (hn : 0<Fintype.card P) (C : Finset P) :
    meanCellDiscrep w B Cᶜ=meanCellDiscrep w B C := by
  unfold meanCellDiscrep
  apply Finset.sum_congr rfl
  intro i _
  rw [cellProb_compl _ _ (hB i),cellProb_compl _ _ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)),
    sub_sub_sub_cancel_left,abs_sub_comm]

lemma meanCellDiscrep_small (w : I → ℝ) (B : I → Finset P) (M : ℝ)
    (hw : ∀ i,0 ≤ w i) (hW : ∑ i,w i ≤ 1)
    (hdom : ∀ x,(∑ i,w i*prob (B i) x) ≤ M*prob Finset.univ x) (C : Finset P) :
    meanCellDiscrep w B C ≤ (M+1)*cellProb Finset.univ C := by
  have hmean := mean_cell_bound w B C M hdom
  calc
    _  ≤  ∑ i,w i*(cellProb (B i) C+cellProb Finset.univ C) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [cellProb_nonneg (Finset.univ : Finset P) C],by linarith [cellProb_nonneg (B i) C]⟩) (hw i)
    _ = (∑ i,w i*cellProb (B i) C)+(∑ i,w i)*cellProb Finset.univ C := by simp [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    _  ≤  (M+1)*cellProb Finset.univ C := by nlinarith [mul_le_mul_of_nonneg_right hW (cellProb_nonneg (Finset.univ : Finset P) C)]

lemma meanCellDiscrep_young (w : I → ℝ) (B : I → Finset P) (M T δ : ℝ)
    (hw : ∀ i,0 ≤ w i) (hW : ∑ i,w i ≤ 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hδ : 0<δ)
    (hdom : ∀ x,(∑ i,w i*prob (B i) x) ≤ M*prob Finset.univ x)
    (C : Finset P) :
    meanCellDiscrep w B C  ≤  varianceCell w B T C/δ+δ+(M+1)*T/Fintype.card P := by
  by_cases hC : T<(C.card:ℝ)
  · have hy (t : ℝ) : |t| ≤ t^2/δ+δ := by
      have hh : |t| *δ ≤ t^2+δ*δ := by nlinarith [sq_nonneg (|t| -δ),sq_abs t]
      calc
        |t| = (|t| *δ)/δ := by field_simp
        _ ≤ (t^2+δ*δ)/δ := div_le_div_of_nonneg_right hh hδ.le
        _ = _ := by field_simp
    have hh : meanCellDiscrep w B C ≤ varianceCell w B T C/δ+δ := by
      rw [varianceCell,if_pos hC]
      calc
        _  ≤  ∑ i,w i*((cellProb (B i) C-cellProb Finset.univ C)^2/δ+δ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hy _) (hw i))
        _ = (∑ i,w i*(cellProb (B i) C-cellProb Finset.univ C)^2)/δ+(∑ i,w i)*δ := by
          simp only [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul]
        _  ≤  _ := by nlinarith [mul_le_mul_of_nonneg_right hW hδ.le]
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hh := meanCellDiscrep_small w B M hw hW hdom C
    have hc : cellProb (Finset.univ : Finset P) C ≤ T/Fintype.card P := by
      simp only [cellProb,Finset.univ_inter,Finset.card_univ]
      exact div_le_div_of_nonneg_right (le_of_not_gt hC) (by positivity)
    have hv := varianceCell_nonneg w B T hw C
    have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ M+1 by linarith)
    rw [← mul_div_assoc] at hm
    linarith [div_nonneg hv hδ.le]

end WeakPinned.Bounded

end
end
section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Hierarchy.Depth
variable {P : Type u4} [Fintype P] [DecidableEq P]
variable (d : Depth P)

def transformCell (C : Finset P) : Finset P := if Fintype.card P<2*C.card then Cᶜ else C

lemma sum_transformCell (r : ℝ) (f : Finset P → ℝ) :
    (∑ C∈d.cells r,f (transformCell C))=d.sumCells f r := by
  classical
  simp only [sumCells,transformed,Multiset.map_add,Multiset.sum_add,Multiset.map_map,
    Function.comp_def,transformCell]
  simp_rw [apply_ite f]
  rw [Finset.sum_ite]
  change (∑ C∈(d.cells r).filter (fun C => Fintype.card P<2*C.card),f Cᶜ)+
    (∑ C∈(d.cells r).filter (fun C => ¬Fintype.card P<2*C.card),f C) =
    (∑ C∈(d.cells r).filter (fun C => ¬Fintype.card P<2*C.card),f C)+
    (∑ C∈(d.cells r).filter (fun C => Fintype.card P<2*C.card),f Cᶜ)
  ring

end WeakPinned.Hierarchy.Depth

namespace WeakPinned.Bounded
open Hierarchy Variance
variable {P : Type u5} {I : Type u6} [Fintype P] [DecidableEq P] [Fintype I]

lemma meanCellDiscrep_transform (w : I → ℝ) (B : I → Finset P) (hB : ∀ i,(B i).Nonempty)
    (hn : 0<Fintype.card P) (C : Finset P) :
    meanCellDiscrep w B (Depth.transformCell C)=meanCellDiscrep w B C := by
  unfold Depth.transformCell
  split_ifs
  · exact meanCellDiscrep_compl w B hB hn C
  · rfl

lemma active_meanDiscrep_bound (d : Depth P) (r : ℝ) (A : Finset (Finset P))
    (N M T δ : ℝ) (w : I → ℝ) (B : I → Finset P)
    (hn : 0<Fintype.card P) (hA : A⊆d.cells r) (hN : (A.card:ℝ) ≤ N)
    (hw : ∀ i,0 ≤ w i) (hW : ∑ i,w i ≤ 1) (hB : ∀ i,(B i).Nonempty)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hδ : 0<δ)
    (hdom : ∀ x,(∑ i,w i*prob (B i) x) ≤ M*prob Finset.univ x) :
    (∑ C∈A,meanCellDiscrep w B C) ≤
      d.sumCells (varianceCell w B T) r/δ+N*(δ+(M+1)*T/Fintype.card P) := by
  have hv (C) : 0 ≤ varianceCell w B T C := varianceCell_nonneg w B T hw C
  calc
    _ = ∑ C∈A,meanCellDiscrep w B (Depth.transformCell C) := by
      simp_rw [meanCellDiscrep_transform w B hB hn]
    _ ≤ ∑ C∈A,(varianceCell w B T (Depth.transformCell C)/δ+(δ+(M+1)*T/Fintype.card P)) := by
      apply Finset.sum_le_sum
      intro C _
      simpa only [add_assoc] using meanCellDiscrep_young w B M T δ hw hW hM hT hδ hdom (Depth.transformCell C)
    _ = (∑ C∈A,varianceCell w B T (Depth.transformCell C))/δ+
        (A.card:ℝ)*(δ+(M+1)*T/Fintype.card P) := by
      simp [Finset.sum_add_distrib,Finset.sum_div]
      ring
    _ ≤ (∑ C∈d.cells r,varianceCell w B T (Depth.transformCell C))/δ+
        N*(δ+(M+1)*T/Fintype.card P) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hA (fun C _ _ => hv _)) hδ.le
      · apply mul_le_mul_of_nonneg_right hN
        positivity
    _ = _ := by rw [d.sum_transformCell]

def testDiscrep (w : I → ℝ) (B : I → Finset P) (f : P → ℝ) : ℝ :=
  ∑ i,w i*|(∑ x,prob (B i) x*f x)-(∑ x,prob Finset.univ x*f x)|

lemma testDiscrep_nonneg (w : I → ℝ) (B : I → Finset P) (f : P → ℝ) (hw : ∀ i,0 ≤ w i) :
    0 ≤ testDiscrep w B f := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (abs_nonneg _))

lemma family_partition_test_bound (d : Depth P) (r : ℝ) (A : Finset (Finset P))
    (N M T δ η H : ℝ) (w : I → ℝ) (B : I → Finset P)
    (hn : 0<Fintype.card P) (hA : A⊆d.cells r) (hN : (A.card:ℝ) ≤ N)
    (hw : ∀ i,0 ≤ w i) (hW : ∑ i,w i ≤ 1) (hB : ∀ i,(B i).Nonempty)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hδ : 0<δ) (hη : 0 ≤ η) (hH : 0 ≤ H)
    (hdom : ∀ x,(∑ i,w i*prob (B i) x) ≤ M*prob Finset.univ x)
    (f : P → ℝ) (v : Finset P → ℝ)
    (hf : ∀ x,|f x-v (d.cell r x)| ≤ η)
    (hv : ∀ C∈d.cells r,|v C| ≤ if C∈A then H else 0) :
    testDiscrep w B f ≤ 2*η+H*(d.sumCells (varianceCell w B T) r/δ+
      N*(δ+(M+1)*T/Fintype.card P)) := by
  have hp (S : Finset P) (x : P) : 0 ≤ prob S x := by unfold prob; split_ifs <;> positivity
  have hh (i : I) := partition_test_bound d r (prob (B i)) (prob Finset.univ) f
    (hp _) (hp _) (sum_prob _ (hB i))
    (sum_prob _ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn))) A hA v η H hf hv
  simp only [sum_prob_cell] at hh
  have hmean := active_meanDiscrep_bound d r A N M T δ w B hn hA hN hw hW hB hM hT hδ hdom
  calc
    _ ≤ ∑ i,w i*(2*η+H*(∑ C∈A,|cellProb (B i) C-cellProb Finset.univ C|)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hh i) (hw i))
    _ = (∑ i,w i)*(2*η)+H*(∑ C∈A,meanCellDiscrep w B C) := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
      congr 1
      simp only [meanCellDiscrep,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (show 0≤2*η by positivity))
      (mul_le_mul_of_nonneg_left hmean hH)

end WeakPinned.Bounded

end
end
section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded
open Hierarchy
variable {P : Type u7} [Fintype P] [DecidableEq P]

lemma grid_test_data (d : Depth P) (u : P → ℂ) (ω : Grid.FullSample) (r m : ℝ) (b : ℂ)
    (hn : 0<Fintype.card P)
    (hshare : ∀ x y,d.share r x y ↔ Grid.label ω r (u x)=Grid.label ω r (u y))
    (R L η H ε : ℝ) (M : ℕ) (hR : 0≤R) (hL : 0<L)
    (hside : L ≤ Grid.side ω r m) (hupper : Grid.side ω r m ≤ ε)
    (hM : 2*R/L+1≤M)
    (f : ℂ → ℝ) (hbound : ∀ z,|f z|≤H)
    (hcont : ∀ z w,‖z-w‖<2*ε → |f z-f w|≤η)
    (hout : ∀ z,R<‖z‖ → |f z|≤η) :
    ∃ A : Finset (Finset P), ∃ v : Finset P → ℝ,
      A⊆d.cells r ∧ A.card≤(2*M+1)^2 ∧
      (∀ x,|f ((Real.exp m:ℂ)*u x+b)-v (d.cell r x)|≤η) ∧
      (∀ C∈d.cells r,|v C|≤ if C∈A then H else 0) := by
  classical
  let : Nonempty P := Fintype.card_pos_iff.mp hn
  let D : Finset P := Finset.univ.filter (fun x => ‖(Real.exp m:ℂ)*u x+b‖≤R)
  let A := D.image (d.cell r)
  let rep (C : Finset P) : P := if h : C∈A then (Finset.mem_image.mp h).choose else Classical.arbitrary P
  have hr (C : Finset P) (hC : C∈A) : rep C∈D ∧ d.cell r (rep C)=C := by
    simpa only [rep,dif_pos hC] using (Finset.mem_image.mp hC).choose_spec
  have hAc : A⊆d.cells r := Finset.image_subset_image (Finset.filter_subset _ _)
  have hcount : A.card≤(2*M+1)^2 := by
    apply le_trans (Finset.card_le_card_of_injOn (fun C => Grid.label ω r (u (rep C)))
      (t:=D.image (fun x => Grid.label ω r (u x))) ?_ ?_)
    · apply Grid.card_labels_bound D u ω r m b R L M hR hL hside hM
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro C hC
      exact Finset.mem_image.mpr ⟨rep C,(hr C hC).1,rfl⟩
    · intro C hC E hE he
      rw [← (hr C hC).2,← (hr E hE).2]
      exact d.cell_eq_of_share ((hshare _ _).mpr he)
  let v (C : Finset P) := if C∈A then f ((Real.exp m:ℂ)*u (rep C)+b) else 0
  refine ⟨A,v,hAc,hcount,?_,?_⟩
  · intro x
    by_cases hx : d.cell r x∈A
    · simp only [v,if_pos hx]
      apply hcont
      have he : d.share r x (rep (d.cell r x)) := by
        rw [← d.mem_cell]
        have hmem := d.self_mem_cell r (rep (d.cell r x))
        rwa [(hr _ hx).2] at hmem
      have hd := Grid.label_diameter (m:=m) ((hshare _ _).mp he)
      have heq : ((Real.exp m:ℂ)*u x+b)-((Real.exp m:ℂ)*u (rep (d.cell r x))+b)=
          (Real.exp m:ℂ)*u x-(Real.exp m:ℂ)*u (rep (d.cell r x)) := by ring
      rw [heq]
      exact hd.trans_le (by linarith)
    · simp only [v,if_neg hx,sub_zero]
      apply hout
      by_contra hh
      have hxD : x∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ x,le_of_not_gt hh⟩
      exact hx (Finset.mem_image.mpr ⟨x,hxD,rfl⟩)
  · intro C _
    by_cases hC : C∈A
    · simpa only [v,if_pos hC] using hbound ((Real.exp m:ℂ)*u (rep C)+b)
    · simp only [v,if_neg hC,abs_zero,le_refl]

end WeakPinned.Bounded

end
end
section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded

lemma le_unit_integral (g : ℝ → ℝ) (hg : Integrable g) (hg0 : ∀ r,0≤g r)
    (t D a b : ℝ) (hb : 0≤b) (h : ∀ r∈Set.Icc t (t+1), D≤a+b*g r) :
    D≤a+b*(∫ r,g r) := by
  have hi (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Set.Icc t (t+1)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hv : (volume (Set.Icc t (t+1))).toReal=1 := by simp [Real.volume_Icc]
  have hc (c : ℝ) : (∫ r in Set.Icc t (t+1),c)=c := by
    rw [integral_const]
    simp only [Measure.real,Measure.restrict_apply_univ,hv,one_smul]
  have hh := setIntegral_mono_on (hi D) ((hi a).add (hg.integrableOn.const_mul b)) measurableSet_Icc h
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi a) (hg.integrableOn.const_mul b),hc D,hc a,integral_const_mul] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hg (ae_of_all _ hg0)) hb))

end WeakPinned.Bounded

namespace WeakPinned.Grid
lemma side_unit_bounds (ω : FullSample) (m ε r : ℝ) (hε : 0<ε)
    (hr : r∈Set.Icc (m-Real.log ε) (m-Real.log ε+1)) :
    ε/(2*Real.exp 1) ≤ side ω r m ∧ side ω r m ≤ ε := by
  have he : Real.exp (Real.log ε-1)/2=ε/(2*Real.exp 1) := by
    rw [Real.exp_sub,Real.exp_log hε]
    ring
  constructor
  · rw [← he]
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hr.2])) (by norm_num)).trans
      (side_bounds ω r m).1.le
  · exact (side_bounds ω r m).2.trans (by rw [← Real.exp_log hε]; exact Real.exp_le_exp.mpr (by linarith [hr.1]))
end WeakPinned.Grid

end
end
section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded
open Hierarchy Variance Global NumberField
variable {P : Type u8} {I : Type u9} [Fintype P] [DecidableEq P] [Fintype I]

lemma grid_test_integrated (d : Depth P) (u : P → ℂ) (ω : Grid.FullSample) (m : ℝ) (b : ℂ)
    (hn : 2≤ Fintype.card P)
    (hshare : ∀ r x y,d.share r x y ↔ Grid.label ω r (u x)=Grid.label ω r (u y))
    (R ε η H M T δ : ℝ) (N : ℕ) (hR : 0≤ R) (hε : 0<ε)
    (hN : 2*R/(ε/(2*Real.exp 1))+1≤ N)
    (hη : 0≤ η) (hH : 0≤ H) (hM : 0≤ M) (hT : 1≤ T) (hδ : 0<δ)
    (w : I → ℝ) (B : I → Finset P)
    (hw : ∀ i,0≤ w i) (hW : ∑ i,w i≤ 1) (hB : ∀ i,2≤ (B i).card)
    (hdom : ∀ x, (∑ i,w i*prob (B i) x)≤ M*prob Finset.univ x)
    (f : ℂ → ℝ) (hbound : ∀ z,|f z|≤ H)
    (hcont : ∀ z z',‖z-z'‖<2*ε → |f z-f z'|≤ η)
    (hout : ∀ z,R<‖z‖ → |f z|≤ η) :
    testDiscrep w B (fun x => f ((Real.exp m:ℂ)*u x+b)) ≤
      2*η+H*(weightedIntegral d.mass (varianceCell w B T)/δ+
        ((2*N+1)^2:ℕ)*(δ+(M+1)*T/Fintype.card P)) := by
  have hq (C) : 0≤ varianceCell w B T C := varianceCell_nonneg w B T hw C
  have hi := d.integrable_sumCells hn _ (varianceCell_singleton w B T hT hB)
  have hsum (r) : 0≤ d.sumCells (varianceCell w B T) r := by
    rw [d.sumCells_count]
    exact Finset.sum_nonneg (fun C _ => mul_nonneg (d.count_nonneg r C) (hq C))
  let a := 2*η+H*((((2*N+1)^2:ℕ):ℝ)*(δ+(M+1)*T/Fintype.card P))
  have hh := le_unit_integral _ hi hsum (m-Real.log ε)
    (testDiscrep w B (fun x => f ((Real.exp m:ℂ)*u x+b))) a (H/δ) (by positivity) ?_
  · rw [d.integral_sumCells hn _ (varianceCell_singleton w B T hT hB)] at hh
    convert hh using 1; simp only [a,weightedIntegral]; ring
  · intro r hr
    have hs := Grid.side_unit_bounds ω m ε r hε hr
    obtain ⟨A,v,hA,hAc,hf,hv⟩ := grid_test_data d u ω r m b (by omega) (hshare r)
      R (ε/(2*Real.exp 1)) η H ε N hR (by positivity) hs.1 hs.2 hN f hbound hcont hout
    have h := family_partition_test_bound d r A (((2*N+1)^2:ℕ):ℝ) M T δ η H w B
      (by omega) hA (by exact_mod_cast hAc) hw hW
      (fun i => Finset.card_pos.mp (by have := hB i; omega)) hM (by linarith) hδ hη hH hdom _ v hf hv
    convert h using 1; simp only [a]; ring

variable {K : Type u10} [Field K] [NumberField K]

omit [NumberField K] in
lemma arch_test_bound (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
    (v : InfinitePlace K) (m : ℝ) (b : ℂ) (hn : 2≤ Fintype.card P)
    (R ε η H M T δ : ℝ) (N : ℕ) (hR : 0≤ R) (hε : 0<ε)
    (hN : 2*R/(ε/(2*Real.exp 1))+1≤ N)
    (hη : 0≤ η) (hH : 0≤ H) (hM : 0≤ M) (hT : 1≤ T) (hδ : 0<δ)
    (w : I → ℝ) (B : I → Finset P)
    (hw : ∀ i,0≤ w i) (hW : ∑ i,w i≤ 1) (hB : ∀ i,2≤ (B i).card)
    (hdom : ∀ x, (∑ i,w i*prob (B i) x)≤ M*prob Finset.univ x)
    (f : ℂ → ℝ) (hbound : ∀ z,|f z|≤ H)
    (hcont : ∀ z z',‖z-z'‖<2*ε → |f z-f z'|≤ η)
    (hout : ∀ z,R<‖z‖ → |f z|≤ η) :
    testDiscrep w B (fun x => f ((Real.exp m:ℂ)*v.embedding (Z₁ x)+b)) ≤
      2*η+H*(archMean Z₁ Z₂ (massEval (varianceCell w B T)) v/δ+
        ((2*N+1)^2:ℕ)*(δ+(M+1)*T/Fintype.card P)) := by
  let D := testDiscrep w B (fun x => f ((Real.exp m:ℂ)*v.embedding (Z₁ x)+b))
  let a := 2*η+H*((((2*N+1)^2:ℕ):ℝ)*(δ+(M+1)*T/Fintype.card P))
  let q := varianceCell w B T
  have hq (C) : 0≤ q C := varianceCell_nonneg w B T hw C
  have hi := integrable_massEval Z₁ Z₂ h₁ h₂ hn q v
  have hh : ∀ᵐ ω ∂ Grid.fullLaw,D≤ a+(H/δ)*massEval q (arch Z₁ v ω) (arch Z₂ v ω) := by
    filter_upwards [arch_label_ae Z₁ h₁ v] with ω hω
    have hh := grid_test_integrated (arch Z₁ v ω) (fun x => v.embedding (Z₁ x)) ω m b hn hω
      R ε η H M T δ N hR hε hN hη hH hM hT hδ w B hw hW hB hdom f hbound hcont hout
    have hmass : weightedIntegral (arch Z₁ v ω).mass q≤ massEval q (arch Z₁ v ω) (arch Z₂ v ω) := by
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg (fun C _ => mul_nonneg ((arch Z₂ v ω).mass_nonneg C) (hq C))
    have he : 2*η+H*(weightedIntegral (arch Z₁ v ω).mass q/δ+
        ((2*N+1)^2:ℕ)*(δ+(M+1)*T/Fintype.card P))=a+(H/δ)*weightedIntegral (arch Z₁ v ω).mass q := by
      simp only [a]; ring
    rw [show varianceCell w B T=q from rfl,he] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass (by positivity)))
  have hh' := integral_mono_ae (integrable_const D) ((integrable_const a).add (hi.const_mul (H/δ))) hh
  simp only [Pi.add_apply] at hh'
  rw [integral_add (integrable_const a) (hi.const_mul (H/δ)),integral_const_mul] at hh'
  simp only [integral_const,probReal_univ,one_smul] at hh'
  calc
    _ ≤ a+(H/δ)*archMean Z₁ Z₂ (massEval q) v := hh'
    _ = _ := by dsimp only [a,q]; ring

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/VarianceRates.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/VarianceRates.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: replace uniform incoming fibers with the axis mixture and an L¹ bound.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11

section
noncomputable section
open scoped BigOperators Topology ZeroAtInfty
open Filter MeasureTheory
namespace WeakPinned.Bounded

lemma test_bound_rate (D V A : ℕ → ℝ) (H M : ℝ)
    (hD : ∀ n,0≤ D n) (hH : 0≤ H)
    (hV : Tendsto V atTop (𝓝 0)) (hA : Tendsto A atTop (𝓝 0))
    (h : ∀ η,0<η → ∃ N : ℝ,0≤ N ∧ ∀ δ,0<δ →
      ∀ n,D n≤ 2*η+H*(V n/δ+N*(δ+(M+1)*A n))) :
    Tendsto D atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (hD n))
  · intro b hb
    obtain ⟨N,hN,h⟩ := h (b/8) (by positivity)
    let δ := b/(4*(H*N+1))
    have hδ : 0<δ := by dsimp [δ]; positivity
    have he : (H*N+1)*δ=b/4 := by dsimp [δ]; field_simp
    have hNd : H*N*δ≤ b/4 := by nlinarith
    have hlt : 2*(b/8)+H*(0/δ+N*(δ+(M+1)*0))<b := by simp only [zero_div,mul_zero,add_zero]; nlinarith
    have ht := (tendsto_const_nhds.add ((hV.div_const δ).add
      ((tendsto_const_nhds.add (hA.const_mul (M+1))).const_mul N) |>.const_mul H)).eventually
      (eventually_lt_nhds hlt)
    exact ht.mono (fun n hn => (h δ hδ n).trans_lt hn)

lemma zeroAtInfty_tail (f : C₀(ℂ,ℝ)) (η : ℝ) (hη : 0<η) :
    ∃ R : ℝ,0≤ R ∧ ∀ z,R<‖z‖ → |f z|≤ η := by
  have hf := (Metric.tendsto_nhds.mp (zero_at_infty f) η hη)
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp hf
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  refine ⟨max R 0,le_max_right _ _,?_⟩
  intro z hz
  have hzK : z∉K := by
    intro hzK
    have hh := Metric.mem_closedBall.mp (hR hzK)
    simp only [dist_zero_right] at hh
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hz)) hh
  simpa only [Real.dist_eq,sub_zero] using (show dist (f z) 0<η from hsub hzK).le

lemma zeroAtInfty_modulus (f : C₀(ℂ,ℝ)) (η : ℝ) (hη : 0<η) :
    ∃ ε : ℝ,0<ε ∧ ∀ z w,‖z-w‖<2*ε → |f z-f w|≤ η := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f) η hη
  refine ⟨δ/2,by positivity,?_⟩
  intro z w hzw
  have hh := hd (show dist z w<δ by rw [dist_eq_norm]; linarith)
  exact (by simpa only [Real.dist_eq] using hh.le)

local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

def sphereTest (f : C(Sphere,ℝ)) : C₀(ℂ,ℝ) where
  toFun := fun z => f (z:Sphere)-f OnePoint.infty
  continuous_toFun := (f.continuous.comp OnePoint.continuous_coe).sub continuous_const
  zero_at_infty' := by
    have hco : Tendsto ((↑) : ℂ → Sphere) (cocompact ℂ) (𝓝 OnePoint.infty) :=
      OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact
    simpa using ((f.continuous.tendsto OnePoint.infty).comp hco).sub_const (f OnePoint.infty)

lemma sphereTest_bound (f : C(Sphere,ℝ)) (z : ℂ) : |sphereTest f z|≤ 2*‖f‖ := by
  have h₁ := f.norm_coe_le_norm (z:Sphere)
  have h₂ := f.norm_coe_le_norm OnePoint.infty
  change |f (z:Sphere)-f OnePoint.infty|≤ 2*‖f‖
  simpa only [Real.norm_eq_abs,two_mul] using
    (norm_sub_le (f (z:Sphere)) (f OnePoint.infty)).trans (add_le_add h₁ h₂)

end WeakPinned.Bounded

end
end
section
noncomputable section
open scoped BigOperators Topology ZeroAtInfty
open Filter MeasureTheory
namespace WeakPinned.Bounded
open Hierarchy Variance Global NumberField
variable {P : Type u1} {I : Type u2} [Fintype P] [DecidableEq P] [Fintype I]

lemma testDiscrep_sub_const (w : I → ℝ) (B : I → Finset P) (f : P → ℝ) (c : ℝ)
    (hn : 0<Fintype.card P) (hB : ∀ i,(B i).Nonempty) :
    testDiscrep w B (fun x => f x-c)=testDiscrep w B f := by
  have hh (S : Finset P) (hS : S.Nonempty) :
      (∑ x,prob S x*(f x-c))=(∑ x,prob S x*f x)-c := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,sum_prob S hS,one_mul]
  unfold testDiscrep
  simp_rw [hh _ (hB _),hh Finset.univ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn))]
  simp only [sub_sub_sub_cancel_right]

variable {V : ℕ → Type u3} {J : ℕ → Type u4} {K : ℕ → Type u5}
  [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (J n)]
  [∀ n,Field (K n)] [∀ n,NumberField (K n)]

omit [∀ (n : ℕ), NumberField (K n)] in
lemma C0_arch_test_rate (Z₁ Z₂ : ∀ n,V n → K n)
    (h₁ : ∀ n,Function.Injective (Z₁ n)) (h₂ : ∀ n,Function.Injective (Z₂ n))
    (v : ∀ n,InfinitePlace (K n)) (m : ℕ → ℝ) (b : ℕ → ℂ)
    (w : ∀ n,J n → ℝ) (B : ∀ n,J n → Finset (V n)) (T : ℕ → ℝ) (M H : ℝ)
    (hn : ∀ n,2≤ Fintype.card (V n)) (hT : ∀ n,1≤ T n) (hM : 0≤ M) (hH : 0≤ H)
    (hw : ∀ n i,0≤ w n i) (hW : ∀ n,∑ i,w n i≤ 1) (hB : ∀ n i,2≤ (B n i).card)
    (hdom : ∀ n x,(∑ i,w n i*prob (B n i) x)≤ M*prob Finset.univ x)
    (hvar : Tendsto (fun n => archMean (Z₁ n) (Z₂ n) (massEval (varianceCell (w n) (B n) (T n))) (v n)) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => T n/Fintype.card (V n)) atTop (𝓝 0))
    (f : C₀(ℂ,ℝ)) (hbound : ∀ z,|f z|≤ H) :
    Tendsto (fun n => testDiscrep (w n) (B n)
      (fun x => f ((Real.exp (m n):ℂ)*(v n).embedding (Z₁ n x)+b n))) atTop (𝓝 0) := by
  apply test_bound_rate _ _ _ H M (fun n => testDiscrep_nonneg _ _ _ (hw n)) hH hvar hsmall
  intro η hη
  obtain ⟨R,hR,hout⟩ := zeroAtInfty_tail f η hη
  obtain ⟨ε,hε,hcont⟩ := zeroAtInfty_modulus f η hη
  obtain ⟨N,hN⟩ := exists_nat_ge (2*R/(ε/(2*Real.exp 1))+1)
  refine ⟨((2*N+1)^2:ℕ),by positivity,?_⟩
  intro δ hδ n
  have hh := arch_test_bound (Z₁ n) (Z₂ n) (h₁ n) (h₂ n) (v n) (m n) (b n) (hn n)
    R ε η H M (T n) δ N hR hε hN hη.le hH hM (hT n) hδ
    (w n) (B n) (hw n) (hW n) (hB n) (hdom n) f hbound hcont hout
  convert hh using 1
  ring

local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

omit [∀ (n : ℕ), NumberField (K n)] in
lemma sphere_arch_test_rate (Z₁ Z₂ : ∀ n,V n → K n)
    (h₁ : ∀ n,Function.Injective (Z₁ n)) (h₂ : ∀ n,Function.Injective (Z₂ n))
    (v : ∀ n,InfinitePlace (K n)) (m : ℕ → ℝ) (b : ℕ → ℂ)
    (w : ∀ n,J n → ℝ) (B : ∀ n,J n → Finset (V n)) (T : ℕ → ℝ) (M : ℝ)
    (hn : ∀ n,2≤ Fintype.card (V n)) (hT : ∀ n,1≤ T n) (hM : 0≤ M)
    (hw : ∀ n i,0≤ w n i) (hW : ∀ n,∑ i,w n i≤ 1) (hB : ∀ n i,2≤ (B n i).card)
    (hdom : ∀ n x,(∑ i,w n i*prob (B n i) x)≤ M*prob Finset.univ x)
    (hvar : Tendsto (fun n => archMean (Z₁ n) (Z₂ n) (massEval (varianceCell (w n) (B n) (T n))) (v n)) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => T n/Fintype.card (V n)) atTop (𝓝 0))
    (f : C(Sphere,ℝ)) :
    Tendsto (fun n => testDiscrep (w n) (B n)
      (fun x => f (((Real.exp (m n):ℂ)*(v n).embedding (Z₁ n x)+b n):Sphere))) atTop (𝓝 0) := by
  have ht := C0_arch_test_rate Z₁ Z₂ h₁ h₂ v m b w B T M (2*‖f‖) hn hT hM (by positivity)
    hw hW hB hdom hvar hsmall (sphereTest f) (sphereTest_bound f)
  convert ht using 1
  funext n
  symm
  apply testDiscrep_sub_const _ _ _ _ (by have := hn n; omega)
  intro i
  exact Finset.card_pos.mp (by have := hB n i; omega)

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace WeakPinned.Bounded
open Variance
variable {V : Type u6} {I : Type u7} [Fintype V] [DecidableEq V] [Fintype I]
variable (G : Erdos1087.Sampling V I)

lemma incoming_discrep_bound (H : ℝ) (hn : 2≤Fintype.card V)
    (f : V → ℝ) (hf : ∀ x,|f x|≤H) :
    (∑ y,G.incomingWeight y*|(∑ x,G.conditionalSource y x*f x)-∑ x,prob Finset.univ x*f x|)≤
      testDiscrep G.retainedWeight G.retainedSet f+2*H*G.loss := by
  have hA : |∑ x,prob (Finset.univ : Finset V) x*f x|≤H :=
    avg_abs_bound _ _ _ (Erdos1087.prob_pos _) (sum_prob _
      (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))) hf
  exact G.centered hn f (fun x => (abs_sub _ _).trans
    ((add_le_add (hf x) hA).trans_eq (two_mul _).symm))

lemma incoming_test_bound (H C : ℝ) (hn : 2≤Fintype.card V)
    (f g : V → ℝ) (hf : ∀ x,|f x|≤H) (hg : ∀ y,|g y|≤C) :
    |(∑ e,G.fiberWeight e*∑ y,prob (G.targets e) y*(f (G.source e)*g y))-
      (∑ x,prob Finset.univ x*f x)*(∑ y,G.incomingWeight y*g y)|≤
      C*(testDiscrep (G.retainedWeight) (G.retainedSet) f+2*H*G.loss) := by
  have hC : 0≤C := (abs_nonneg (g (Classical.choice (Fintype.card_pos_iff.mp (by omega))))).trans (hg _)
  rw [← G.incoming_eval (fun x y => f x*g y)]
  have he : (∑ y,G.incomingWeight y*∑ x,G.conditionalSource y x*(f x*g y))-
      (∑ x,prob Finset.univ x*f x)*(∑ y,G.incomingWeight y*g y)=
      ∑ y,G.incomingWeight y*((∑ x,G.conditionalSource y x*f x)-∑ x,prob Finset.univ x*f x)*g y := by
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he]
  calc
    _ ≤ ∑ y,|G.incomingWeight y*((∑ x,G.conditionalSource y x*f x)-∑ x,prob Finset.univ x*f x)*g y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ C*(∑ y,G.incomingWeight y*|(∑ x,G.conditionalSource y x*f x)-∑ x,prob Finset.univ x*f x|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul,abs_mul,abs_of_nonneg (G.incomingWeight_nonneg y)]
      nlinarith [mul_le_mul_of_nonneg_left (hg y) (mul_nonneg (G.incomingWeight_nonneg y) (abs_nonneg ((∑ x,G.conditionalSource y x*f x)-∑ x,prob Finset.univ x*f x)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (incoming_discrep_bound G H hn f hf) hC

lemma target_bound (hG : G.Normalized) (g : V → ℝ) :
    |(∑ y,G.incomingWeight y*g y)-(∑ x,prob Finset.univ x*g x)| ≤
      testDiscrep G.fiberWeight G.targets g := by
  have he : (∑ y,G.incomingWeight y*g y)-(∑ x,prob Finset.univ x*g x) =
      ∑ i,G.fiberWeight i*((∑ y,prob (G.targets i) y*g y)-(∑ x,prob Finset.univ x*g x)) := by
    rw [G.incoming_repr]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,G.sum_fiberWeight hG,one_mul]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm (s:=Finset.univ (α:=V))]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [testDiscrep,abs_mul,abs_of_nonneg (G.fiberWeight_nonneg _)]
  exact le_rfl

lemma joint_bound (hG : G.Normalized) (H C : ℝ) (hn : 2≤Fintype.card V)
    (f g : V → ℝ) (hf : ∀ x,|f x|≤H) (hg : ∀ y,|g y|≤C) :
    |(∑ e,G.fiberWeight e*∑ y,prob (G.targets e) y*(f (G.source e)*g y))-
      (∑ x,prob Finset.univ x*f x)*(∑ y,prob Finset.univ y*g y)|≤
      C*(testDiscrep G.retainedWeight G.retainedSet f+2*H*G.loss)+
        H*testDiscrep G.fiberWeight G.targets g := by
  have hA : |∑ x,prob (Finset.univ : Finset V) x*f x|≤H :=
    avg_abs_bound _ _ _ (Erdos1087.prob_pos _) (sum_prob _
      (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))) hf
  refine (abs_sub_le _ _ _).trans (add_le_add (incoming_test_bound G H C hn f g hf hg) ?_)
  rw [←mul_sub,abs_mul]
  exact mul_le_mul hA (target_bound G hG g) (abs_nonneg _) ((abs_nonneg _).trans hA)

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction
namespace WeakPinned.Bounded
open Variance
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
local instance : MeasurableSingletonClass (Quad Sphere) := inferInstance
local instance : MeasurableSingletonClass ((Sphere × Sphere) × (Sphere × Sphere)) := inferInstance
local instance : MeasurableSingletonClass (Expanded Sphere) := Prod.instMeasurableSingletonClass
variable {V : Type u8} {I : Type u9} [Fintype V] [DecidableEq V] [Fintype I]
variable (G : Erdos1087.Sampling V I)

omit G [Fintype I] in
lemma integral_uniformLaw (U : V → Sphere) (f : Sphere → ℝ) :
    (∫ z,f z ∂  uniformLaw U)=∑ x,prob Finset.univ x*f (U x) := by
  rw [uniformLaw,integral_finiteLaw _ _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))]
  simp only [prob,Finset.mem_univ,ite_true,Finset.card_univ,one_div]

lemma integral_edgeProbability (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) (f : Quad Sphere → ℝ) :
    (∫ q,f q ∂ (edgeProbability G U₁ U₂ hG hB:Measure (Quad Sphere)))=
      ∑ e,G.fiberWeight e*∑ y,prob (G.targets e) y*f (edgeValue G.source U₁ U₂ (e,y)) := by
  change (∫ q,f q ∂ finiteLaw _ _)=_
  rw [integral_finiteLaw _ _ (graph_edgeWeight_nonneg G)]
  simp only [edgeWeight,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum]

lemma integral_expandedProbability (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) (f : Expanded Sphere → ℝ) :
    (∫ r,f r ∂ (expandedProbability G U₁ U₂ hG hB:Measure (Expanded Sphere)))=
      ∑ r,tripleWeight G.fiberWeight (fun e => prob (G.targets e)) r*f (tripleValue G.source U₁ U₂ r) := by
  change (∫ r,f r ∂ finiteLaw (tripleWeight G.fiberWeight (fun e => prob (G.targets e))) (tripleValue G.source U₁ U₂))=_
  exact integral_finiteLaw _ _ (graph_tripleWeight_nonneg G) f

lemma expanded_test_bound (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) (hn : 2≤Fintype.card V)
    (π : Sphere × Sphere → Sphere) (f : Quad Sphere → ℝ) (g h : Sphere → ℝ) (C H₁ H₂ : ℝ)
    (hC : 0≤C) (hf : ∀ q,|f q|≤C) (hg : ∀ z,|g z|≤H₁) (hh : ∀ z,|h z|≤H₂) :
    |(∫ r,f r.1*g (π r.2.1)*h (π r.2.2) ∂ (expandedProbability G U₁ U₂ hG hB:Measure (Expanded Sphere)))-
      (∫ q,f q ∂ (edgeProbability G U₁ U₂ hG hB:Measure (Quad Sphere)))*
        (∫ z,g z ∂ uniformLaw (fun x => π (U₁ x,U₂ x)))*(∫ z,h z ∂ uniformLaw (fun x => π (U₁ x,U₂ x)))|≤
      C*(H₂*testDiscrep G.fiberWeight G.targets (fun x => g (π (U₁ x,U₂ x)))+
        H₁*testDiscrep G.fiberWeight G.targets (fun x => h (π (U₁ x,U₂ x)))) := by
  rw [integral_expandedProbability,integral_edgeProbability,integral_uniformLaw,integral_uniformLaw]
  have hA : |∑ x,prob (Finset.univ : Finset V) x*g (π (U₁ x,U₂ x))|≤H₁ := by
    exact avg_abs_bound _ _ _ (Erdos1087.prob_pos _) (sum_prob _
      (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))) (fun x => hg _)
  have hb := mixture_pair_test_bound G.fiberWeight (fun e => prob (G.targets e))
    (fun e y => f (edgeValue G.source U₁ U₂ (e,y))) (fun x => g (π (U₁ x,U₂ x))) (fun x => h (π (U₁ x,U₂ x)))
    (∑ x,prob Finset.univ x*g (π (U₁ x,U₂ x))) (∑ x,prob Finset.univ x*h (π (U₁ x,U₂ x)))
    C H₁ H₂ G.fiberWeight_nonneg (fun e => Erdos1087.prob_pos _) (fun e => sum_prob _ (hB e))
    hC (fun e y => hf _) (fun x => hh _) hA
  simpa only [tripleValue,testDiscrep,edgeWeight,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum] using hb

lemma integral_target (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) (g : Sphere × Sphere → ℝ) :
    (∫ q,g q.2.2 ∂ (edgeProbability G U₁ U₂ hG hB:Measure (Quad Sphere)))=
      ∑ y,G.incomingWeight y*g (U₁ y,U₂ y) := by
  rw [integral_edgeProbability]
  simp only [edgeValue,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul,G.incoming_repr]

lemma incoming_law_test_bound (U₁ U₂ : V → Sphere) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty) (hn : 2≤Fintype.card V) (H C : ℝ)
    (f : Sphere → ℝ) (g : Sphere × Sphere → ℝ) (hf : ∀ z,|f z|≤H) (hg : ∀ z,|g z|≤C) :
    |(∫ q,f q.1*g q.2.2 ∂ (edgeProbability G U₁ U₂ hG hB:Measure (Quad Sphere)))-
      (∫ z,f z ∂ uniformLaw U₁)*(∫ q,g q.2.2 ∂ (edgeProbability G U₁ U₂ hG hB:Measure (Quad Sphere)))|≤
      C*(testDiscrep (G.retainedWeight) (G.retainedSet) (fun x => f (U₁ x))+2*H*G.loss) := by
  rw [integral_target,integral_edgeProbability,integral_uniformLaw]
  exact incoming_test_bound G H C hn (fun x => f (U₁ x)) (fun x => g (U₁ x,U₂ x))
    (fun x => hf _) (fun x => hg _)

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {V : ℕ → Type u10} {I : ℕ → Type u11} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (I n)]
variable (G : ∀ n,Erdos1087.Sampling (V n) (I n)) (U₁ U₂ : ∀ n,V n → Sphere)
  (hG : ∀ n,(G n).Normalized) (hB : ∀ n e,((G n).targets e).Nonempty)
  (hn : ∀ n,2≤Fintype.card (V n))

include hn
lemma expanded_test_rate (π : Sphere × Sphere → Sphere)
    (hd : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f (π (U₁ n x,U₂ n x)))) atTop (𝓝 0))
    (f : Quad Sphere →ᵇ ℝ) (g h : Sphere →ᵇ ℝ) :
    Tendsto (fun n => (∫ r,f r.1*g (π r.2.1)*h (π r.2.2)
      ∂ (expandedProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n):Measure (Expanded Sphere)))-
      (∫ q,f q ∂ (edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n):Measure (Quad Sphere)))*
        (∫ z,g z ∂ uniformLaw (fun x => π (U₁ n x,U₂ n x)))*
        (∫ z,h z ∂ uniformLaw (fun x => π (U₁ n x,U₂ n x)))) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := ((hd g.toContinuousMap).const_mul ‖h‖ |>.add
    ((hd h.toContinuousMap).const_mul ‖g‖)).const_mul ‖f‖
  simp only [mul_zero,zero_add] at ht
  apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) ht
  exact expanded_test_bound (G n) (U₁ n) (U₂ n) (hG n) (hB n) (hn n) π f g h
    ‖f‖ ‖g‖ ‖h‖ (norm_nonneg _) (fun q => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm q)
    (fun z => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm z)
    (fun z => by simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm z)

lemma incoming_law_test_rate
    (hd : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f (U₁ n x))) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n).loss) atTop (𝓝 0))
    (f : Sphere →ᵇ ℝ) (g : Sphere × Sphere →ᵇ ℝ) :
    Tendsto (fun n => (∫ q,f q.1*g q.2.2 ∂ (edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n):Measure (Quad Sphere)))-
      (∫ z,f z ∂ uniformLaw (U₁ n))*(∫ q,g q.2.2 ∂ (edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n):Measure (Quad Sphere))))
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := ((hd f.toContinuousMap).add (ho.const_mul (2*‖f‖))).const_mul ‖g‖
  simp only [mul_zero,zero_add] at ht
  apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) ht
  exact incoming_law_test_bound (G n) (U₁ n) (U₂ n) (hG n) (hB n) (hn n) ‖f‖ ‖g‖ f g
    (fun z => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z)
    (fun z => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm z)

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/ProductLimits.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/ProductLimits.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14

section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace WeakPinned.Bounded

variable {E : Type u1} {X : Type u2} {J : Type u3} [MeasurableSpace E] [MeasurableSpace X]
  [TopologicalSpace E] [TopologicalSpace X] [BorelSpace E] [BorelSpace X]
  [SecondCountableTopology E] [SecondCountableTopology X]
  [HasOuterApproxClosed E] [HasOuterApproxClosed X] [Fintype J]

omit [SecondCountableTopology E] in
lemma weak_product_limit
    (Rn : ℕ → ProbabilityMeasure (E × (J → X))) (R : ProbabilityMeasure (E × (J → X)))
    (Qn : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (αn : ℕ → J → ProbabilityMeasure X) (β : J → ProbabilityMeasure X)
    (hR : Tendsto Rn atTop (𝓝 R)) (hQ : Tendsto Qn atTop (𝓝 Q))
    (hα : ∀ j,Tendsto (fun n => αn n j) atTop (𝓝 (β j)))
    (herr : ∀ (f : E →ᵇ ℝ) (g : J → X →ᵇ ℝ),
      Tendsto (fun n => (∫ p,f p.1*(∏ j,g j (p.2 j)) ∂ (Rn n : Measure (E × (J → X))))-
        (∫ e,f e ∂ (Qn n : Measure E))*(∏ j,∫ x,g j x ∂ (αn n j : Measure X))) atTop (𝓝 0)) :
    (R : Measure (E × (J → X)))=(Q : Measure E).prod (Measure.pi (fun j => (β j : Measure X))) := by
  apply Measure.eq_prod_of_integral_mul_prod_boundedContinuousFunction
  intro f g
  let F : E × (J → X) →ᵇ ℝ :=
    f.compContinuous ⟨Prod.fst,continuous_fst⟩ *
      ∏ j,(g j).compContinuous ⟨fun p : E × (J → X) => p.2 j,by fun_prop⟩
  have hRf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hR F
  have hQf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ f
  have hβg (j) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hα j) (g j)
  have ht := hRf.sub (hQf.mul (tendsto_finsetProd Finset.univ (fun j _ => hβg j)))
  have hF (p : E × (J → X)) : F p=f p.1 * ∏ j,g j (p.2 j) := by simp [F]
  simp only [hF] at ht
  have he := tendsto_nhds_unique ht (herr f g)
  rw [integral_fintype_prod_eq_prod]
  exact sub_eq_zero.mp he

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace WeakPinned.Bounded

lemma weak_pair_product_limit {X : Type u4} {Y : Type u5} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [HasOuterApproxClosed X] [HasOuterApproxClosed Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (Rn : ℕ → ProbabilityMeasure (X × Y)) (R : ProbabilityMeasure (X × Y))
    (μn : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (νn : ℕ → ProbabilityMeasure Y) (ν : ProbabilityMeasure Y)
    (hR : Tendsto Rn atTop (𝓝 R)) (hμ : Tendsto μn atTop (𝓝 μ)) (hν : Tendsto νn atTop (𝓝 ν))
    (herr : ∀ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ),
      Tendsto (fun n => (∫ p,f p.1*g p.2 ∂ (Rn n : Measure (X × Y)))-
        (∫ x,f x ∂ (μn n : Measure X))*(∫ y,g y ∂ (νn n : Measure Y))) atTop (𝓝 0)) :
    (R : Measure (X × Y))=(μ : Measure X).prod (ν : Measure Y) := by
  apply Measure.eq_prod_of_integral_mul_boundedContinuousFunction
  intro f g
  let F : X × Y →ᵇ ℝ := f.compContinuous ⟨Prod.fst,continuous_fst⟩ *
    g.compContinuous ⟨Prod.snd,continuous_snd⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hR F).sub
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f).mul
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν g))
  exact sub_eq_zero.mp (tendsto_nhds_unique ht (herr f g))

lemma pair_of_pi_map {T : Type u6} {E : Type u7} {X : Type u8} [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace X]
    (R : Measure T) (Q : Measure E) (μ : Measure X) [SFinite Q] [IsFiniteMeasure μ]
    (e : T → E) (z w : T → X) (he : Measurable e) (hz : Measurable z) (hw : Measurable w)
    (hm : R.map (fun r => (e r,![z r,w r]))=Q.prod (Measure.pi (fun _ : Fin 2 => μ))) :
    R.map (fun r => (e r,(z r,w r)))=Q.prod (μ.prod μ) := by
  have hp : Measurable (fun r => (e r,![z r,w r])) := by
    apply he.prodMk
    apply measurable_pi_iff.mpr
    intro j
    fin_cases j
    · exact hz
    · exact hw
  let hme := MeasurableEquiv.finTwoArrow (α:=X)
  have hm2 : Measurable (Prod.map (id : E → E) hme) := measurable_id.prodMap hme.measurable
  have hh := congrArg (fun m : Measure (E × (Fin 2 → X)) => m.map (Prod.map id hme)) hm
  rw [Measure.map_map hm2 hp,← Measure.map_prod_map _ _ measurable_id hme.measurable,
    Measure.map_id,(measurePreserving_finTwoArrow μ).map_eq] at hh
  exact hh

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace WeakPinned.Bounded

variable {E : Type u9} {X : Type u10} {T : Type u11} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace T]
  [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace T]
  [BorelSpace E] [BorelSpace X] [BorelSpace T]
  [SecondCountableTopology E] [SecondCountableTopology X]
  [HasOuterApproxClosed E] [HasOuterApproxClosed X]

lemma weak_double_product_limit (Rn : ℕ → ProbabilityMeasure T) (R : ProbabilityMeasure T)
    (Qn : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (αn : ℕ → ProbabilityMeasure X) (β : ProbabilityMeasure X)
    (e : T → E) (z w : T → X) (he : Continuous e) (hz : Continuous z) (hw : Continuous w)
    (hR : Tendsto Rn atTop (𝓝 R)) (hQ : Tendsto Qn atTop (𝓝 Q)) (hα : Tendsto αn atTop (𝓝 β))
    (herr : ∀ (f : E →ᵇ ℝ) (g h : X →ᵇ ℝ),
      Tendsto (fun n => (∫ r,f (e r)*g (z r)*h (w r) ∂ (Rn n : Measure T))-
        (∫ q,f q ∂ (Qn n : Measure E))*(∫ x,g x ∂ (αn n : Measure X))*
          (∫ x,h x ∂ (αn n : Measure X))) atTop (𝓝 0)) :
    (R:Measure T).map (fun r => (e r,(z r,w r)))=(Q:Measure E).prod ((β:Measure X).prod β) := by
  let k : T → E × (Fin 2 → X) := fun r => (e r,![z r,w r])
  have hk : Continuous k := by
    apply he.prodMk
    apply continuous_pi
    intro i
    fin_cases i
    · exact hz
    · exact hw
  have hRm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Rn R hR hk
  have hh := weak_product_limit (fun n => (Rn n).map hk.measurable.aemeasurable)
    (R.map hk.measurable.aemeasurable) Qn Q (fun n _ => αn n) (fun _ : Fin 2 => β) hRm hQ (fun _ => hα) ?_
  · exact pair_of_pi_map (R:Measure T) (Q:Measure E) (β:Measure X) e z w he.measurable hz.measurable hw.measurable hh
  · intro f g
    have hl := herr f (g 0) (g 1)
    convert hl using 1
    funext n
    rw [show ((Rn n).map hk.measurable.aemeasurable : Measure (E × (Fin 2 → X)))=(Rn n:Measure T).map k from rfl]
    rw [integral_map_of_stronglyMeasurable hk.measurable (by fun_prop)]
    simp only [Fin.prod_univ_two,k,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_assoc]

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace WeakPinned.Bounded

variable {X : Type u12} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X]

lemma measure_le_of_continuous_lintegral (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : X →ᵇ ℝ≥0,(∫⁻ x,f x ∂ μ)≤∫⁻ x,f x ∂ ν) : μ≤ν := by
  have hclosed (K : Set X) (hK : IsClosed K) : μ K≤ν K := by
    exact le_of_tendsto_of_tendsto
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK μ)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν)
      (Eventually.of_forall (fun n => h (hK.apprSeq n)))
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ s)]
  exact iSup_le (fun K => iSup_le (fun hKs => iSup_le (fun hK => (hclosed K hK).trans (measure_mono hKs))))

lemma weak_domination (μn νn : ℕ → ProbabilityMeasure X) (μ ν : ProbabilityMeasure X)
    (hμ : Tendsto μn atTop (𝓝 μ)) (hν : Tendsto νn atTop (𝓝 ν)) (c : ℝ≥0)
    (hle : ∀ n,(μn n : Measure X)≤(c:ℝ≥0∞) • (νn n : Measure X)) :
    (μ : Measure X)≤(c:ℝ≥0∞) • (ν : Measure X) := by
  have : IsFiniteMeasure ((c:ℝ≥0∞) • (ν:Measure X)) := (ν:Measure X).smul_finite ENNReal.coe_ne_top
  apply measure_le_of_continuous_lintegral
  intro f
  have hμf := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ f
  have hνf := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hν f
  rw [lintegral_smul_measure]
  apply le_of_tendsto_of_tendsto hμf
    (ENNReal.Tendsto.const_mul hνf (Or.inr ENNReal.coe_ne_top))
  filter_upwards [] with n
  simpa only [lintegral_smul_measure,smul_eq_mul] using lintegral_mono' (hle n) (le_refl (fun x => (f x:ℝ≥0∞)))

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace WeakPinned.Bounded
variable {X : Type u13} {Y : Type u14} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
  [HasOuterApproxClosed Y]

lemma weak_map_eq (αn : ℕ → ProbabilityMeasure X) (α : ProbabilityMeasure X)
    (βn : ℕ → ProbabilityMeasure Y) (β : ProbabilityMeasure Y)
    (f : X → Y) (hf : Continuous f) (hα : Tendsto αn atTop (𝓝 α))
    (hβ : Tendsto βn atTop (𝓝 β)) (hm : ∀ n,(αn n:Measure X).map f=(βn n:Measure Y)) :
    (α:Measure X).map f=(β:Measure Y) := by
  have he (n) : (αn n).map hf.measurable.aemeasurable=βn n := ProbabilityMeasure.toMeasure_injective (hm n)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous αn α hα hf
  simp only [he] at hl
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hl hβ)

omit [HasOuterApproxClosed Y] in
lemma weak_map_domination [TopologicalSpace.PseudoMetrizableSpace Y]
    (αn : ℕ → ProbabilityMeasure X) (α : ProbabilityMeasure X)
    (βn : ℕ → ProbabilityMeasure Y) (β : ProbabilityMeasure Y)
    (f : X → Y) (hf : Continuous f) (hα : Tendsto αn atTop (𝓝 α))
    (hβ : Tendsto βn atTop (𝓝 β)) (c : ℝ≥0)
    (hm : ∀ n,(αn n:Measure X).map f≤(c:ℝ≥0∞) • (βn n:Measure Y)) :
    (α:Measure X).map f≪(β:Measure Y) := by
  have hl := weak_domination (fun n => (αn n).map hf.measurable.aemeasurable)
    βn (α.map hf.measurable.aemeasurable) β
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous αn α hα hf) hβ c hm
  exact Measure.absolutelyContinuous_of_le_smul hl

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/MeasureLimits.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/MeasureLimits.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: derive the two product marginals from the sampling tests, without pointwise edge bounds.
-/

namespace OAI

universe u1 u2 u3 u4 u5 u6

section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction NNReal ENNReal
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {V : ℕ → Type u1} {I : ℕ → Type u2} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (I n)]
variable (G : ∀ n,Erdos1087.Sampling (V n) (I n)) (U₁ U₂ : ∀ n,V n → Sphere)
  (hG : ∀ n,(G n).Normalized) (hB : ∀ n e,((G n).targets e).Nonempty)
  (hn : ∀ n,2≤Fintype.card (V n))

lemma expanded_marginal_limit (π : Sphere × Sphere → Sphere) (hπ : Continuous π)
    (β : ProbabilityMeasure Sphere) (Q : ProbabilityMeasure (Quad Sphere))
    (R : ProbabilityMeasure (Expanded Sphere))
    (hα : Tendsto (fun n => uniformProbability (fun x => π (U₁ n x,U₂ n x)) (by have:=hn n;omega)) atTop (𝓝 β))
    (hQ : Tendsto (fun n => edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)) atTop (𝓝 Q))
    (hR : Tendsto (fun n => expandedProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)) atTop (𝓝 R))
    (hd : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f (π (U₁ n x,U₂ n x)))) atTop (𝓝 0)) :
    (R:Measure (Expanded Sphere)).map (fun r => (r.1,(π r.2.1,π r.2.2)))=
      (Q:Measure (Quad Sphere)).prod ((β:Measure Sphere).prod β) := by
  apply weak_double_product_limit (fun n => expandedProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)) R
    (fun n => edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)) Q
    (fun n => uniformProbability (fun x => π (U₁ n x,U₂ n x)) (by have:=hn n;omega)) β
    Prod.fst (fun r => π r.2.1) (fun r => π r.2.2) continuous_fst
    (hπ.comp (continuous_fst.comp continuous_snd)) (hπ.comp (continuous_snd.comp continuous_snd)) hR hQ hα
  exact expanded_test_rate G U₁ U₂ hG hB hn π hd

lemma incoming_limit
    (β : ProbabilityMeasure Sphere) (Q : ProbabilityMeasure (Quad Sphere))
    (hα : Tendsto (fun n => uniformProbability (U₁ n) (by have:=hn n;omega)) atTop (𝓝 β))
    (hQ : Tendsto (fun n => edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)) atTop (𝓝 Q))
    (hd : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f (U₁ n x))) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n).loss) atTop (𝓝 0)) :
    (Q:Measure (Quad Sphere)).map (fun q => (q.1,q.2.2))=
      (β:Measure Sphere).prod ((Q:Measure (Quad Sphere)).map (fun q => q.2.2)) := by
  let Qn := fun n => edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)
  have hc : Continuous (fun q : Quad Sphere => (q.1,q.2.2)) := by fun_prop
  have ht : Continuous (fun q : Quad Sphere => q.2.2) := by fun_prop
  apply weak_pair_product_limit (fun n => (Qn n).map hc.measurable.aemeasurable)
    (Q.map hc.measurable.aemeasurable)
    (fun n => uniformProbability (U₁ n) (by have:=hn n;omega)) β
    (fun n => (Qn n).map ht.measurable.aemeasurable) (Q.map ht.measurable.aemeasurable)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Qn Q hQ hc) hα
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Qn Q hQ ht)
  intro f g
  have hh := incoming_law_test_rate G U₁ U₂ hG hB hn hd ho f g
  convert hh using 1
  funext n
  change (∫ q,f q.1*g q.2 ∂ (Qn n:Measure (Quad Sphere)).map (fun q => (q.1,q.2.2)))-
    (∫ z,f z ∂ uniformLaw (U₁ n))*(∫ p,g p ∂ (Qn n:Measure (Quad Sphere)).map (fun q => q.2.2))=_
  rw [integral_map_of_stronglyMeasurable hc.measurable (by fun_prop),
    integral_map_of_stronglyMeasurable ht.measurable g.continuous.stronglyMeasurable]

/-- Each projected leg converges to two independent uniform-law limits. -/
lemma edge_product_limit (π : Sphere × Sphere → Sphere) (hπ : Continuous π)
    (β : ProbabilityMeasure Sphere) (Q : ProbabilityMeasure (Quad Sphere))
    (hα : Tendsto (fun n => uniformProbability (fun x => π (U₁ n x,U₂ n x)) (by have:=hn n;omega))
      atTop (𝓝 β))
    (hQ : Tendsto (fun n => edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)) atTop (𝓝 Q))
    (hd : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f (π (U₁ n x,U₂ n x)))) atTop (𝓝 0))
    (hr : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).retainedWeight (G n).retainedSet
      (fun x => f (π (U₁ n x,U₂ n x)))) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n).loss) atTop (𝓝 0)) :
    (Q:Measure (Quad Sphere)).map (fun q => (π (q.1,q.2.1),π q.2.2))=(β:Measure Sphere).prod β := by
  let Qn := fun n => edgeProbability (G n) (U₁ n) (U₂ n) (hG n) (hB n)
  let αn := fun n => uniformProbability (fun x => π (U₁ n x,U₂ n x)) (by have:=hn n;omega)
  let ψ := fun q : Quad Sphere => (π (q.1,q.2.1),π q.2.2)
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  apply weak_pair_product_limit (fun n => (Qn n).map hψ.measurable.aemeasurable) (Q.map hψ.measurable.aemeasurable) αn β αn β
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Qn Q hQ hψ) hα hα
  intro f g
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := (((hr f.toContinuousMap).add (ho.const_mul (2*‖f‖))).const_mul ‖g‖).add
    ((hd g.toContinuousMap).const_mul ‖f‖)
  simp only [mul_zero,zero_add] at ht
  apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) ht
  change |(∫ q,f q.1*g q.2 ∂ (Qn n:Measure (Quad Sphere)).map ψ)-
    (∫ z,f z ∂ uniformLaw (fun x => π (U₁ n x,U₂ n x)))*
    (∫ z,g z ∂ uniformLaw (fun x => π (U₁ n x,U₂ n x)))|≤_
  rw [integral_map_of_stronglyMeasurable hψ.measurable (by fun_prop),
    integral_uniformLaw,integral_uniformLaw]
  unfold Qn
  rw [integral_edgeProbability]
  exact joint_bound (G n) (hG n) ‖f‖ ‖g‖ (hn n)
    (fun x => f (π (U₁ n x,U₂ n x))) (fun y => g (π (U₁ n y,U₂ n y)))
    (fun x => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (π (U₁ n x,U₂ n x)))
    (fun y => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (π (U₁ n y,U₂ n y)))

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded

local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

lemma quadCoe_range (q : Quad Sphere)
    (h₁ : (q.1,q.2.2.1)∈range pairCoe) (h₂ : (q.2.1,q.2.2.2)∈range pairCoe) :
    q∈range quadCoe := by
  obtain ⟨⟨a,c⟩,ha⟩ := h₁
  obtain ⟨⟨b,d⟩,hb⟩ := h₂
  exact ⟨(a,b,c,d),by ext <;> simp_all [pairCoe,quadCoe,Prod.mk.injEq]⟩

lemma expandedCoe_range (r : Expanded Sphere)
    (h₁ : (r.1,(r.2.1.1,r.2.2.1))∈range (Prod.map quadCoe pairCoe))
    (h₂ : (r.1,(r.2.1.2,r.2.2.2))∈range (Prod.map quadCoe pairCoe)) :
    r∈range expandedCoe := by
  obtain ⟨⟨q,z,w⟩,hz⟩ := h₁
  obtain ⟨⟨q',v,t⟩,hv⟩ := h₂
  refine ⟨(q,((z,v),(w,t))),?_⟩
  have he : quadCoe q=r.1 := congrArg Prod.fst hz
  have hz' := congrArg Prod.snd hz
  have hv' := congrArg Prod.snd hv
  apply Prod.ext he
  dsimp [expandedCoe]
  ext <;> simp_all [pairCoe,Prod.mk.injEq]

lemma map_transport_ac {A : Type u3} {B : Type u4} {X : Type u5} {Y : Type u6} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y] (j : A → X) (k : B → Y)
    (hj : Measurable j) (hk : MeasurableEmbedding k)
    (f : A → B) (g : X → Y) (hf : Measurable f) (hg : Measurable g)
    (μ : Measure A) (ν : Measure B) (hcomm : k ∘ f=g ∘ j)
    (hm : (μ.map j).map g≪ν.map k) : μ.map f≪ν := by
  apply map_pull_ac k hk
  rw [Measure.map_map hk.measurable hf,hcomm,← Measure.map_map hg hj]
  exact hm

lemma sphere_quad_finite (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Measure (Quad Sphere))
    (h₁ : Q.map (fun q => (q.1,q.2.2.1))≪(μ.map OnePoint.some).prod (μ.map OnePoint.some))
    (h₂ : Q.map (fun q => (q.2.1,q.2.2.2))≪(ν.map OnePoint.some).prod (ν.map OnePoint.some)) :
    ∀ᵐ q ∂ Q,q∈range quadCoe := by
  have hpμ := map_full_range pairCoe pairCoe_open.measurableEmbedding (μ.prod μ)
  have hpν := map_full_range pairCoe pairCoe_open.measurableEmbedding (ν.prod ν)
  rw [← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
    measurableEmbedding_sphere_coe.measurable] at hpμ hpν
  have hq₁ := (ae_map_iff (by fun_prop) pairCoe_open.measurableEmbedding.measurableSet_range).mp
    (h₁.ae_le hpμ)
  have hq₂ := (ae_map_iff (by fun_prop) pairCoe_open.measurableEmbedding.measurableSet_range).mp
    (h₂.ae_le hpν)
  exact (hq₁.and hq₂).mono (fun q h => quadCoe_range q h.1 h.2)

lemma sphere_expanded_finite (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Measure (Quad ℂ)) (R : Measure (Expanded Sphere)) [IsProbabilityMeasure Q]
    (h₁ : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=
      (Q.map quadCoe).prod ((μ.map OnePoint.some).prod (μ.map OnePoint.some)))
    (h₂ : R.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=
      (Q.map quadCoe).prod ((ν.map OnePoint.some).prod (ν.map OnePoint.some))) :
    ∀ᵐ r ∂ R,r∈range expandedCoe := by
  have hj := quadCoe_open.measurableEmbedding.prodMap pairCoe_open.measurableEmbedding
  have hpμ := map_full_range _ hj (Q.prod (μ.prod μ))
  have hpν := map_full_range _ hj (Q.prod (ν.prod ν))
  rw [← Measure.map_prod_map _ _ quadCoe_open.measurableEmbedding.measurable
    pairCoe_open.measurableEmbedding.measurable,
    ← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
    measurableEmbedding_sphere_coe.measurable,← h₁] at hpμ
  rw [← Measure.map_prod_map _ _ quadCoe_open.measurableEmbedding.measurable
    pairCoe_open.measurableEmbedding.measurable,
    ← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
    measurableEmbedding_sphere_coe.measurable,← h₂] at hpν
  have hq₁ := (ae_map_iff (by fun_prop) hj.measurableSet_range).mp hpμ
  have hq₂ := (ae_map_iff (by fun_prop) hj.measurableSet_range).mp hpν
  exact (hq₁.and hq₂).mono (fun r h => expandedCoe_range r h.1 h.2)

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/FiniteObstruction.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/FiniteObstruction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use weighted sampling.
-/

namespace OAI

universe u1 u2

section
noncomputable section
open MeasureTheory Filter
namespace WeakPinned.Bounded
lemma no_finite_expanded (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (Quad ℂ)) (R : Measure (Expanded ℂ))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (he : R.map Prod.fst=Q)
    (hm₁ : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hm₂ : R.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
    (hind : Q.map (fun q => (q.1,q.2.2))=μ.prod (Q.map (fun q => q.2.2)))
    (hac₁ : Q.map (fun q => (q.1,q.2.2.1))≪μ.prod μ)
    (hac₂ : Q.map (fun q => (q.2.1,q.2.2.2))≪ν.prod ν)
    (hz : ∀ᵐ r ∂  R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw : ∀ᵐ r ∂  R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) : False := by
  have hbd : ∀ᵐ q ∂  Q,q.2.1≠q.2.2.2 :=
    (ae_map_iff (μ:=Q) (f:=fun q => (q.2.1,q.2.2.2)) (p:=fun p : ℂ × ℂ => p.1≠p.2) (by fun_prop)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mp (hac₂.ae_le (ae_distinct_pair ν))
  have hsupp : ∀ᵐ q ∂  Q,q.2.2.1∈μ.support := by
    have hs : ∀ᵐ p ∂  μ.prod μ,p.2∈μ.support := by
      rw [Measure.ae_prod_iff_ae_ae (μ.isClosed_support.measurableSet.preimage measurable_snd)]
      exact Eventually.of_forall (fun _ => μ.support_mem_ae)
    exact (ae_map_iff (μ:=Q) (f:=fun q => (q.1,q.2.2.1)) (p:=fun p : ℂ × ℂ => p.2∈μ.support) (by fun_prop)
      (μ.isClosed_support.measurableSet.preimage measurable_snd)).mp (hac₁.ae_le hs)
  exact no_energy_law μ ν Q hind hsupp
    (expanded_energy_eq μ ν Q R hm₁ hm₂ (expanded_kernel_eq μ ν Q R he hm₁ hbd hz hw))
end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩

lemma no_sphere_expanded (β₁ β₂ : ProbabilityMeasure Sphere)
    [NullSingletonClass (β₁ : Measure Sphere)] [NullSingletonClass (β₂ : Measure Sphere)]
    (Q : Measure (Quad Sphere)) (R : Measure (Expanded Sphere))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (he : R.map Prod.fst=Q)
    (hm₁ : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod ((β₁:Measure Sphere).prod β₁))
    (hm₂ : R.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Q.prod ((β₂:Measure Sphere).prod β₂))
    (hind : Q.map (fun q => (q.1,q.2.2))=(β₁:Measure Sphere).prod (Q.map (fun q => q.2.2)))
    (hac₁ : Q.map (fun q => (q.1,q.2.2.1))≪(β₁:Measure Sphere).prod β₁)
    (hac₂ : Q.map (fun q => (q.2.1,q.2.2.2))≪(β₂:Measure Sphere).prod β₂)
    (hz : ∀ᵐ r ∂ R.comap expandedCoe,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw : ∀ᵐ r ∂ R.comap expandedCoe,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) : False := by
  let μ := finitePart β₁
  let ν := finitePart β₂
  have hμ : μ.map OnePoint.some=(β₁:Measure Sphere) := finitePart_map β₁ (measure_singleton _)
  have hν : ν.map OnePoint.some=(β₂:Measure Sphere) := finitePart_map β₂ (measure_singleton _)
  let : IsProbabilityMeasure μ := finitePart_probability β₁ (measure_singleton _)
  let : IsProbabilityMeasure ν := finitePart_probability β₂ (measure_singleton _)
  let : NullSingletonClass μ := finitePart_nonatomic β₁
  let : NullSingletonClass ν := finitePart_nonatomic β₂
  have hQfin : ∀ᵐ q ∂ Q,q∈range quadCoe := sphere_quad_finite μ ν Q
    (by simpa only [hμ] using hac₁) (by simpa only [hν] using hac₂)
  let Qc := Q.comap quadCoe
  let : IsProbabilityMeasure Qc := chart_probability _ quadCoe_open.measurableEmbedding Q hQfin
  have hQ : Qc.map quadCoe=Q := chart_map_comap _ quadCoe_open.measurableEmbedding Q hQfin
  have hRfin : ∀ᵐ r ∂ R,r∈range expandedCoe := sphere_expanded_finite μ ν Qc R
    (by simpa only [hQ,hμ] using hm₁) (by simpa only [hQ,hν] using hm₂)
  let Rc := R.comap expandedCoe
  let : IsProbabilityMeasure Rc := chart_probability _ expandedCoe_open.measurableEmbedding R hRfin
  have hR : Rc.map expandedCoe=R := chart_map_comap _ expandedCoe_open.measurableEmbedding R hRfin
  have hec : Rc.map Prod.fst=Qc := by
    apply map_transport expandedCoe quadCoe expandedCoe_open.measurableEmbedding.measurable
      quadCoe_open.measurableEmbedding Prod.fst Prod.fst measurable_fst measurable_fst Rc Qc rfl
    rw [hR,hQ,he]
  have hm₁c : Rc.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Qc.prod (μ.prod μ) := by
    apply map_transport expandedCoe (Prod.map quadCoe pairCoe)
      expandedCoe_open.measurableEmbedding.measurable
      (quadCoe_open.measurableEmbedding.prodMap pairCoe_open.measurableEmbedding)
      (fun r => (r.1,(r.2.1.1,r.2.2.1))) (fun r => (r.1,(r.2.1.1,r.2.2.1)))
      (by fun_prop) (by fun_prop) Rc (Qc.prod (μ.prod μ)) rfl
    rw [hR,hm₁,← Measure.map_prod_map _ _ quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding.measurable,← Measure.map_prod_map _ _
      measurableEmbedding_sphere_coe.measurable measurableEmbedding_sphere_coe.measurable,hQ,hμ]
  have hm₂c : Rc.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Qc.prod (ν.prod ν) := by
    apply map_transport expandedCoe (Prod.map quadCoe pairCoe)
      expandedCoe_open.measurableEmbedding.measurable
      (quadCoe_open.measurableEmbedding.prodMap pairCoe_open.measurableEmbedding)
      (fun r => (r.1,(r.2.1.2,r.2.2.2))) (fun r => (r.1,(r.2.1.2,r.2.2.2)))
      (by fun_prop) (by fun_prop) Rc (Qc.prod (ν.prod ν)) rfl
    rw [hR,hm₂,← Measure.map_prod_map _ _ quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding.measurable,← Measure.map_prod_map _ _
      measurableEmbedding_sphere_coe.measurable measurableEmbedding_sphere_coe.measurable,hQ,hν]
  have htarget : (Qc.map (fun q => q.2.2)).map pairCoe=Q.map (fun q => q.2.2) := by
    rw [Measure.map_map pairCoe_open.measurableEmbedding.measurable (by fun_prop)]
    change Qc.map ((fun q : Quad Sphere => q.2.2) ∘ quadCoe)=_
    rw [← Measure.map_map (by fun_prop) quadCoe_open.measurableEmbedding.measurable,hQ]
  have hindc : Qc.map (fun q => (q.1,q.2.2))=μ.prod (Qc.map (fun q => q.2.2)) := by
    apply map_transport quadCoe (Prod.map OnePoint.some pairCoe)
      quadCoe_open.measurableEmbedding.measurable
      (measurableEmbedding_sphere_coe.prodMap pairCoe_open.measurableEmbedding)
      (fun q => (q.1,q.2.2)) (fun q => (q.1,q.2.2))
      (by fun_prop) (by fun_prop) Qc (μ.prod (Qc.map (fun q => q.2.2))) rfl
    rw [hQ,hind,← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
      pairCoe_open.measurableEmbedding.measurable,hμ,htarget]
  have hac₁c : Qc.map (fun q => (q.1,q.2.2.1))≪μ.prod μ := by
    apply map_transport_ac quadCoe pairCoe quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding (fun q => (q.1,q.2.2.1)) (fun q => (q.1,q.2.2.1))
      (by fun_prop) (by fun_prop) Qc (μ.prod μ) rfl
    rw [hQ,← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
      measurableEmbedding_sphere_coe.measurable,hμ]
    exact hac₁
  have hac₂c : Qc.map (fun q => (q.2.1,q.2.2.2))≪ν.prod ν := by
    apply map_transport_ac quadCoe pairCoe quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding (fun q => (q.2.1,q.2.2.2)) (fun q => (q.2.1,q.2.2.2))
      (by fun_prop) (by fun_prop) Qc (ν.prod ν) rfl
    rw [hQ,← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
      measurableEmbedding_sphere_coe.measurable,hν]
    exact hac₂
  exact no_finite_expanded μ ν Qc Rc hec hm₁c hm₂c hindc hac₁c hac₂c hz hw

end WeakPinned.Bounded

end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace WeakPinned.Bounded
open Variance
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
local instance : MeasurableSingletonClass (Quad Sphere) := inferInstance
local instance : MeasurableSingletonClass ((Sphere × Sphere) × (Sphere × Sphere)) := inferInstance
local instance : MeasurableSingletonClass (Expanded Sphere) := Prod.instMeasurableSingletonClass
variable {V : Type u1} {I : Type u2} [Fintype V] [DecidableEq V] [Fintype I]
variable (G : Erdos1087.Sampling V I)

def zEquation : Set (Expanded ℂ) := {r | (r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
    (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}
def wEquation : Set (Expanded ℂ) := {r | (r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
    (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}

lemma zEquation_closed : IsClosed zEquation := isClosed_eq (by fun_prop) (by fun_prop)
lemma wEquation_closed : IsClosed wEquation := isClosed_eq (by fun_prop) (by fun_prop)

omit [Fintype V] [Fintype I] in
lemma tripleWeight_mem {r : I × V × V × V}
    (hr : tripleWeight G.fiberWeight (fun e => prob (G.targets e)) r≠0) :
    r.2.1∈G.targets r.1 ∧ r.2.2.1∈G.targets r.1 ∧ r.2.2.2∈G.targets r.1 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    by_contra h
    simp [tripleWeight,prob,h] at hr

lemma expanded_chart_zero (U₁ U₂ : V → ℂ) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty)
    (hrel : ∀ e y z,y∈G.targets e → z∈G.targets e →
      (U₁ y-U₁ (G.source e))*(U₂ y-U₂ (G.source e))=
      (U₁ z-U₁ (G.source e))*(U₂ z-U₂ (G.source e))) :
    (expandedProbability G (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)) hG hB :
      Measure (Expanded Sphere)) (expandedCoe '' zEquationᶜ)=0 ∧
    (expandedProbability G (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)) hG hB :
      Measure (Expanded Sphere)) (expandedCoe '' wEquationᶜ)=0 := by
  have hzero (s : Set (Expanded ℂ))
      (hs : ∀ r,tripleWeight G.fiberWeight (fun e => prob (G.targets e)) r≠0 →
        tripleValue G.source U₁ U₂ r∈s) :
      (expandedProbability G (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)) hG hB :
        Measure (Expanded Sphere)) (expandedCoe '' sᶜ)=0 := by
    have hh : ∀ᵐ r ∂  finiteLaw (tripleWeight G.fiberWeight (fun e => prob (G.targets e)))
        (tripleValue G.source (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere))),
        r∉expandedCoe '' sᶜ := by
      apply finiteLaw_ae
      intro r hr
      rintro ⟨q,hq,hqe⟩
      have he : q=tripleValue G.source U₁ U₂ r := expandedCoe_open.injective hqe
      subst q
      exact hq (hs r hr)
    change (finiteLaw (tripleWeight G.fiberWeight (fun e => prob (G.targets e)))
      (tripleValue G.source (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)))) (expandedCoe '' sᶜ)=0
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hh
  constructor
  · apply hzero
    intro r hr
    have hm := tripleWeight_mem G hr
    exact hrel r.1 r.2.2.1 r.2.1 hm.2.1 hm.1
  · apply hzero
    intro r hr
    have hm := tripleWeight_mem G hr
    exact hrel r.1 r.2.2.2 r.2.1 hm.2.2 hm.1

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/LimitObstruction.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/LimitObstruction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use both incoming tests and the product limit to handle weighted sampling.
-/

namespace OAI

universe u1 u2

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {V : ℕ → Type u1} {I : ℕ → Type u2} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (I n)]

/-- The actual finite expanded graph laws cannot have nonatomic coordinate limits
and the two test-independence properties supplied by the variance estimates. -/
theorem graph_limit_impossible
    (G : ∀ n,Erdos1087.Sampling (V n) (I n)) (U₁ U₂ : ∀ n,V n → ℂ)
    (hG : ∀ n,(G n).Normalized) (hB : ∀ n e,((G n).targets e).Nonempty)
    (hn : ∀ n,2≤Fintype.card (V n))
    (β₁ β₂ : ProbabilityMeasure Sphere) (Q : ProbabilityMeasure (Quad Sphere))
    (R : ProbabilityMeasure (Expanded Sphere))
    [NullSingletonClass (β₁:Measure Sphere)] [NullSingletonClass (β₂:Measure Sphere)]
    (hα₁ : Tendsto (fun n => uniformProbability (fun x => (U₁ n x:Sphere)) (by have:=hn n;omega)) atTop (𝓝 β₁))
    (hα₂ : Tendsto (fun n => uniformProbability (fun x => (U₂ n x:Sphere)) (by have:=hn n;omega)) atTop (𝓝 β₂))
    (hQ : Tendsto (fun n => edgeProbability (G n) (fun x => (U₁ n x:Sphere))
      (fun x => (U₂ n x:Sphere)) (hG n) (hB n)) atTop (𝓝 Q))
    (hR : Tendsto (fun n => expandedProbability (G n) (fun x => (U₁ n x:Sphere))
      (fun x => (U₂ n x:Sphere)) (hG n) (hB n)) atTop (𝓝 R))
    (hd₁ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f (U₁ n x:Sphere))) atTop (𝓝 0))
    (hd₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f (U₂ n x:Sphere))) atTop (𝓝 0))
    (hdR : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f (U₁ n x:Sphere))) atTop (𝓝 0))
    (hdR₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f (U₂ n x:Sphere))) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n).loss) atTop (𝓝 0))
    (hrel : ∀ n e y z,y∈(G n).targets e → z∈(G n).targets e →
      (U₁ n y-U₁ n ((G n).source e))*(U₂ n y-U₂ n ((G n).source e))=
      (U₁ n z-U₁ n ((G n).source e))*(U₂ n z-U₂ n ((G n).source e))) : False := by
  let : TopologicalSpace.PseudoMetrizableSpace Sphere := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Quad Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Sphere × Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Expanded Sphere) := inferInstance
  let S₁ := fun n x => (U₁ n x:Sphere)
  let S₂ := fun n x => (U₂ n x:Sphere)
  have hm₁ := expanded_marginal_limit G S₁ S₂ hG hB hn Prod.fst continuous_fst β₁ Q R hα₁ hQ hR hd₁
  have hm₂ := expanded_marginal_limit G S₁ S₂ hG hB hn Prod.snd continuous_snd β₂ Q R hα₂ hQ hR hd₂
  have he := weak_map_eq
    (fun n => expandedProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R
    (fun n => edgeProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) Q
    Prod.fst continuous_fst hR hQ
    (fun n => expandedProbability_edge (G n) (S₁ n) (S₂ n) (hG n) (hB n))
  have hi := incoming_limit G S₁ S₂ hG hB hn β₁ Q hα₁ hQ hdR ho
  have hp₁ := edge_product_limit G S₁ S₂ hG hB hn Prod.fst continuous_fst β₁ Q hα₁ hQ hd₁ hdR ho
  have hp₂ := edge_product_limit G S₁ S₂ hG hB hn Prod.snd continuous_snd β₂ Q hα₂ hQ hd₂ hdR₂ ho
  have hz := weak_chart_closed expandedCoe expandedCoe_open
    (fun n => expandedProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R hR
    zEquation zEquation_closed
    (fun n => (expanded_chart_zero (G n) (U₁ n) (U₂ n) (hG n) (hB n) (hrel n)).1)
  have hw := weak_chart_closed expandedCoe expandedCoe_open
    (fun n => expandedProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R hR
    wEquation wEquation_closed
    (fun n => (expanded_chart_zero (G n) (U₁ n) (U₂ n) (hG n) (hB n) (hrel n)).2)
  exact no_sphere_expanded β₁ β₂ Q R he hm₁ hm₂ hi (le_of_eq hp₁).absolutelyContinuous
    (le_of_eq hp₂).absolutelyContinuous hz hw

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/NormalizedGraphs.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/NormalizedGraphs.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use both incoming tests and the product limit to handle weighted sampling.
-/

namespace OAI

universe u1 u2

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {V : ℕ → Type u1} {I : ℕ → Type u2} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (I n)]

/-- Compactness is applied to the four genuine empirical graph laws together.
The only asymptotic hypotheses are the proved test-discrepancy estimates. -/
theorem normalized_graph_impossible
    (G : ∀ n,Erdos1087.Sampling (V n) (I n)) (u₁ u₂ : ∀ n,V n → ℂ)
    (x₁ x₂ : ∀ n,V n) (hu₁ : ∀ n,Function.Injective (u₁ n)) (hu₂ : ∀ n,Function.Injective (u₂ n))
    (hG : ∀ n,(G n).Normalized) (hB : ∀ n e,((G n).targets e).Nonempty)
    (hn : ∀ n,2≤Fintype.card (V n))
    (hcard : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (C : ℝ) (hC : 0≤C) (hlog₁ : ∀ n,logAverage (u₁ n)≤C) (hlog₂ : ∀ n,logAverage (u₂ n)≤C)
    (hx₁ : ∀ n,(∑ y,logCost (u₁ n) (x₁ n) y)≤C*(Fintype.card (V n):ℝ))
    (hx₂ : ∀ n,(∑ y,logCost (u₂ n) (x₂ n) y)≤C*(Fintype.card (V n):ℝ))
    (hd₁ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f ((u₁ n x-u₁ n (x₁ n)):Sphere))) atTop (𝓝 0))
    (hd₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f ((u₂ n x-u₂ n (x₂ n)):Sphere))) atTop (𝓝 0))
    (hdR : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f ((u₁ n x-u₁ n (x₁ n)):Sphere))) atTop (𝓝 0))
    (hdR₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f ((u₂ n x-u₂ n (x₂ n)):Sphere))) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n).loss) atTop (𝓝 0))
    (hrel : ∀ n e y z,y∈(G n).targets e → z∈(G n).targets e →
      (u₁ n y-u₁ n ((G n).source e))*(u₂ n y-u₂ n ((G n).source e))=
      (u₁ n z-u₁ n ((G n).source e))*(u₂ n z-u₂ n ((G n).source e))) : False := by
  let : TopologicalSpace.PseudoMetrizableSpace Sphere := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Quad Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Sphere × Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Expanded Sphere) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure Sphere) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure (Quad Sphere)) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure (Expanded Sphere)) := inferInstance
  let : CompactSpace (Quad Sphere) := inferInstance
  let : CompactSpace (Expanded Sphere) := inferInstance
  let : CompactSpace (ProbabilityMeasure Sphere) := inferInstance
  let : CompactSpace (ProbabilityMeasure (Quad Sphere)) := inferInstance
  let : CompactSpace (ProbabilityMeasure (Expanded Sphere)) := inferInstance
  let U₁ := fun n x => u₁ n x-u₁ n (x₁ n)
  let U₂ := fun n x => u₂ n x-u₂ n (x₂ n)
  let α₁ := fun n => uniformProbability (fun x => (U₁ n x:Sphere)) (by have:=hn n;omega)
  let α₂ := fun n => uniformProbability (fun x => (U₂ n x:Sphere)) (by have:=hn n;omega)
  let Qn := fun n => edgeProbability (G n) (fun x => (U₁ n x:Sphere))
    (fun x => (U₂ n x:Sphere)) (hG n) (hB n)
  let Rn := fun n => expandedProbability (G n) (fun x => (U₁ n x:Sphere))
    (fun x => (U₂ n x:Sphere)) (hG n) (hB n)
  let L := fun n => (α₁ n,α₂ n,Qn n,Rn n)
  obtain ⟨l,_,φ,hφ,hl⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (L n))
  have ha₁ : Tendsto (α₁ ∘ φ) atTop (𝓝 l.1) := continuous_fst.tendsto l |>.comp hl
  have ha₂ : Tendsto (α₂ ∘ φ) atTop (𝓝 l.2.1) :=
    (continuous_fst.comp continuous_snd).tendsto l |>.comp hl
  have hq : Tendsto (Qn ∘ φ) atTop (𝓝 l.2.2.1) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto l |>.comp hl
  have hr : Tendsto (Rn ∘ φ) atTop (𝓝 l.2.2.2) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto l |>.comp hl
  let : NullSingletonClass (l.1:Measure Sphere) := normalized_empirical_nonatomic
    (fun n => u₁ (φ n)) (fun n => x₁ (φ n)) (fun n => hu₁ (φ n)) (fun n => hn (φ n))
    (hcard.comp hφ.tendsto_atTop) C hC (fun n => hlog₁ (φ n)) (fun n => hx₁ (φ n)) l.1 ha₁
  let : NullSingletonClass (l.2.1:Measure Sphere) := normalized_empirical_nonatomic
    (fun n => u₂ (φ n)) (fun n => x₂ (φ n)) (fun n => hu₂ (φ n)) (fun n => hn (φ n))
    (hcard.comp hφ.tendsto_atTop) C hC (fun n => hlog₂ (φ n)) (fun n => hx₂ (φ n)) l.2.1 ha₂
  apply graph_limit_impossible (fun n => G (φ n)) (fun n => U₁ (φ n)) (fun n => U₂ (φ n))
    (fun n => hG (φ n)) (fun n => hB (φ n)) (fun n => hn (φ n))
    l.1 l.2.1 l.2.2.1 l.2.2.2 ha₁ ha₂ hq hr
    (fun f => (hd₁ f).comp hφ.tendsto_atTop) (fun f => (hd₂ f).comp hφ.tendsto_atTop)
    (fun f => (hdR f).comp hφ.tendsto_atTop) (fun f => (hdR₂ f).comp hφ.tendsto_atTop)
    (ho.comp hφ.tendsto_atTop)
  intro n e y z hy hz
  simpa only [U₁,U₂,sub_sub_sub_cancel_right] using hrel (φ n) e y z hy hz

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/BoundedRates.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/BoundedRates.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: use local predecessors.
-/

namespace OAI

universe u1 u2 u3 u4

section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace WeakPinned.Bounded
open Hierarchy Global Variance NumberField

lemma bounded_denominator_rate (x w : ℕ → ℝ) (C : ℝ)
    (hx : ∀ n,0≤x n) (hw : ∀ n,0≤w n) (hC : ∀ n,w n≤C)
    (ht : Tendsto (fun n => x n/(w n+1)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  apply squeeze_zero hx _ (by simpa only [mul_zero] using tendsto_const_nhds.mul ht (a:=C+1))
  intro n
  have hp : 0<w n+1 := by linarith [hw n]
  calc
    x n = (w n+1)*(x n/(w n+1)) := by field_simp
    _ ≤ (C+1)*(x n/(w n+1)) :=
      mul_le_mul_of_nonneg_right (by linarith [hC n]) (div_nonneg (hx n) hp.le)

variable {P : Type u1} [Fintype P] [DecidableEq P]
variable {K : Type u2} [Field K] [NumberField K]

lemma massEval_add (q r : Finset P → ℝ) (d d' : Depth P) :
    massEval (fun C => q C+r C) d d'=massEval q d d'+massEval r d d' := by
  simp only [massEval,weightedIntegral,mul_add,Finset.sum_add_distrib]
  ring

omit [NumberField K] in
lemma archMean_mass_add (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
    (hn : 2≤Fintype.card P) (q r : Finset P → ℝ) (v : InfinitePlace K) :
    archMean Z₁ Z₂ (massEval (fun C => q C+r C)) v=
      archMean Z₁ Z₂ (massEval q) v+archMean Z₁ Z₂ (massEval r) v := by
  unfold archMean
  simp only [massEval_add]
  exact integral_add (integrable_massEval Z₁ Z₂ h₁ h₂ hn q v)
    (integrable_massEval Z₁ Z₂ h₁ h₂ hn r v)

omit [NumberField K] in
lemma archMean_mass_swap (Z₁ Z₂ : P → K) (q : Finset P → ℝ) (v : InfinitePlace K) :
    archMean Z₂ Z₁ (massEval q) v=archMean Z₁ Z₂ (massEval q) v := by
  unfold archMean
  congr 1
  funext ω
  exact add_comm _ _

omit [NumberField K] in
lemma archMean_scale_swap (Z₁ Z₂ : P → K) (v : InfinitePlace K) :
    archMean Z₂ Z₁ scaleEval v=archMean Z₁ Z₂ scaleEval v := by
  unfold archMean
  congr 1
  funext ω
  simp only [scaleEval,massEval,potentialEval]
  congr 1
  · exact add_comm _ _
  · apply Finset.sum_congr rfl
    intro x _
    rw [add_comm ((arch Z₂ v ω).potential x)]

omit [DecidableEq P] in
lemma weightedIntegral_add (m q r : Finset P → ℝ) :
    weightedIntegral m (fun C => q C+r C)=weightedIntegral m q+weightedIntegral m r := by
  simp only [weightedIntegral,mul_add,Finset.sum_add_distrib]

variable {V : ℕ → Type u3} {L : ℕ → Type u4} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)]
  [∀ n,Field (L n)] [∀ n,NumberField (L n)]

lemma bounded_place_selection (Z₁ Z₂ : ∀ n,V n → L n)
    (h₁ : ∀ n,Function.Injective (Z₁ n)) (h₂ : ∀ n,Function.Injective (Z₂ n))
    (hn : ∀ n,2≤Fintype.card (V n)) (q r : ∀ n,Finset (V n) → ℝ)
    (hq : ∀ n C,0≤q n C) (hr : ∀ n C,0≤r n C)
    (C : ℝ) (hC : 0≤C)
    (hscale : ∀ n,overlapScale (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)+
      potentialScale (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)≤C)
    (hqt : Tendsto (fun n => weightedIntegral (totalMass (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)) (q n)) atTop (𝓝 0))
    (hrt : Tendsto (fun n => weightedIntegral (totalMass (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)) (r n)) atTop (𝓝 0)) :
    ∃ v : ∀ n,InfinitePlace (L n),
      (∀ n,archMean (Z₁ n) (Z₂ n) scaleEval (v n)≤2*C+1) ∧
      Tendsto (fun n => archMean (Z₁ n) (Z₂ n) (massEval (q n)) (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n => archMean (Z₁ n) (Z₂ n) (massEval (r n)) (v n)) atTop (𝓝 0) := by
  let m := fun n => totalMass (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)
  let ε := fun n => weightedIntegral (m n) (q n)+weightedIntegral (m n) (r n)+1/((n:ℝ)+1)
  have hq0 (n) : 0≤weightedIntegral (m n) (q n) :=
    Finset.sum_nonneg (fun D _ => mul_nonneg (totalMass_nonneg _ _ _ _ _) (hq n D))
  have hr0 (n) : 0≤weightedIntegral (m n) (r n) :=
    Finset.sum_nonneg (fun D _ => mul_nonneg (totalMass_nonneg _ _ _ _ _) (hr n D))
  have he (n) : 0<ε n := by
    have hh : 0<1/((n:ℝ)+1) := by positivity
    dsimp only [ε]
    linarith [hq0 n,hr0 n]
  have het : Tendsto ε atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using (hqt.add hrt).add hi
  have hs (n) := select_arch (Z₁ n) (Z₂ n) (h₁ n) (h₂ n) (hn n)
    (fun D => q n D+r n D) (fun D => add_nonneg (hq n D) (hr n D)) C (ε n) hC (he n) (hscale n)
    (by rw [weightedIntegral_add]; dsimp [ε,m]; linarith [show 0≤1/((n:ℝ)+1) by positivity])
  choose v hvscale hv using hs
  have hvq (n) : 0≤archMean (Z₁ n) (Z₂ n) (massEval (q n)) (v n) :=
    archMean_nonneg _ _ _ (massEval_nonneg _ (hq n)) _
  have hvr (n) : 0≤archMean (Z₁ n) (Z₂ n) (massEval (r n)) (v n) :=
    archMean_nonneg _ _ _ (massEval_nonneg _ (hr n)) _
  have hsum (n) := hv n
  simp only [archMean_mass_add _ _ (h₁ _) (h₂ _) (hn _)] at hsum
  refine ⟨v,hvscale,?_,?_⟩
  · apply squeeze_zero hvq _ (by simpa only [mul_zero] using het.const_mul 2)
    intro n
    linarith [hsum n,hvr n]
  · apply squeeze_zero hvr _ (by simpa only [mul_zero] using het.const_mul 2)
    intro n
    linarith [hsum n,hvq n]

lemma power_fraction_rate (n : ℕ → ℝ) (hn : ∀ j,0<n j)
    (ht : Tendsto n atTop atTop) (c : ℝ) (hc : 0<c) :
    Tendsto (fun j => (n j)^(1-c)/n j) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop hc).comp ht
  convert hh using 1
  funext j
  rw [show 1-c=1+(-c) by ring,Real.rpow_add (hn j),Real.rpow_one]
  simp only [Function.comp_apply]
  exact mul_div_cancel_left₀ _ (hn j).ne'

end WeakPinned.Bounded

end
end

end OAI

end

-- Adapted from Erdos1087/BoundedContradiction.lean
section

/-
Adapted from OpenAI, math, Apache-2.0, see LICENSE.
lean/OAI/Geometry/PinnedDistances/BoundedContradiction.lean
231fff3d84657fd4e36282e32c099d048bbe6b68.
Change: apply weighted projections to both the incoming and outgoing families.
-/

namespace OAI

universe u1 u2 u3

section
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace WeakPinned
open Bounded Global Variance Hierarchy NumberField

variable {V : ℕ → Type u1} {I : ℕ → Type u2} {K : ℕ → Type u3} [∀ j,Fintype (V j)] [∀ j,Fintype (I j)] [∀ j,DecidableEq (V j)]
  [∀ j,Field (K j)] [∀ j,NumberField (K j)]
variable (G : ∀ j,Erdos1087.Sampling (V j) (I j))
  (Z₁ Z₂ : ∀ j,V j → K j) (h₁ : ∀ j,Function.Injective (Z₁ j)) (h₂ : ∀ j,Function.Injective (Z₂ j))

/-- The limiting obstruction for weighted laws with vanishing variance. -/
theorem weighted_no_bounded (d M : ℝ) (hM : 0 ≤ M)
    (hn : Tendsto (fun j => (Fintype.card (V j):ℝ)) atTop atTop)
    (hpos : ∀ j, (G j).Normalized)
    (hout : ∀ j, Erdos1087.Family (G j).fiberWeight (G j).targets d M)
    (hinc : ∀ j, Erdos1087.Family (G j).retainedWeight (G j).retainedSet d M)
    (T : ℕ → ℝ) (hT : ∀ j, 1 ≤ T j)
    (hsmall : Tendsto (fun j => T j / Fintype.card (V j)) atTop (𝓝 0))
    (hft : Tendsto (fun j => weightedIntegral (totalMass (Z₁ j) (Z₂ j) (h₁ j) (h₂ j))
      (varianceCell (G j).fiberWeight (G j).targets (T j))) atTop (𝓝 0))
    (hrt : Tendsto (fun j => weightedIntegral (totalMass (Z₁ j) (Z₂ j) (h₁ j) (h₂ j))
      (varianceCell (G j).retainedWeight (G j).retainedSet (T j))) atTop (𝓝 0))
    (ho : Tendsto (fun j => (G j).loss) atTop (𝓝 0))
    (t : ∀ j,I j → K j) (ht : ∀ j e y,y∈(G j).targets e →
      (Z₁ j ((G j).source e)-Z₁ j y)*(Z₂ j ((G j).source e)-Z₂ j y)=t j e)
    (C : ℝ) (hC : 0≤C) (hscale : ∀ j,overlapScale (Z₁ j) (Z₂ j) (h₁ j) (h₂ j)+
      potentialScale (Z₁ j) (Z₂ j) (h₁ j) (h₂ j)≤C) : False := by
  let q := fun j => varianceCell (G j).fiberWeight (G j).targets (T j)
  let r := fun j => varianceCell (G j).retainedWeight (G j).retainedSet (T j)
  have hq (j D) : 0≤q j D := varianceCell_nonneg _ _ _ (hout j).nn D
  have hr (j D) : 0≤r j D := varianceCell_nonneg _ _ _ (hinc j).nn D
  have h2 (j) : 2≤Fintype.card (V j) := (hout j).population
  obtain ⟨v,hv,hvf,hvr⟩ := bounded_place_selection Z₁ Z₂ h₁ h₂ h2 q r hq hr C hC hscale hft hrt
  let z₁ := fun j x => (v j).embedding (Z₁ j x)
  let z₂ := fun j x => (v j).embedding (Z₂ j x)
  have hz₁ (j) : Function.Injective (z₁ j) := (v j).embedding.injective.comp (h₁ j)
  have hz₂ (j) : Function.Injective (z₂ j) := (v j).embedding.injective.comp (h₂ j)
  let u₁ := fun j => logNormalize (z₁ j)
  let u₂ := fun j => logNormalize (z₂ j)
  let D : ℝ := 4*(2*C+1)+8
  have hD : 0≤D := by dsimp [D]; positivity
  have hlog₁ (j) : logAverage (u₁ j)≤D := by
    rw [logNormalize_bound _ (hz₁ j) (h2 j)]
    exact (arch_log_center_bound (Z₁ j) (Z₂ j) (h₁ j) (h₂ j) (h2 j) (v j)).trans (by dsimp [D]; linarith [hv j])
  have hlog₂ (j) : logAverage (u₂ j)≤D := by
    rw [logNormalize_bound _ (hz₂ j) (h2 j)]
    have hh := arch_log_center_bound (Z₂ j) (Z₁ j) (h₂ j) (h₁ j) (h2 j) (v j)
    rw [archMean_scale_swap] at hh
    exact hh.trans (by dsimp [D]; linarith [hv j])
  choose x₁ hx₁ using (fun j => log_center (u₁ j) D (h2 j) (hlog₁ j))
  choose x₂ hx₂ using (fun j => log_center (u₂ j) D (h2 j) (hlog₂ j))
  let m₁ := fun j => pairMean (rawDepth (z₁ j))
  let m₂ := fun j => pairMean (rawDepth (z₂ j))
  have hvf₂ : Tendsto (fun j => archMean (Z₂ j) (Z₁ j) (massEval (q j)) (v j)) atTop (𝓝 0) := by
    simpa only [archMean_mass_swap] using hvf
  have hvr₂ : Tendsto (fun j => archMean (Z₂ j) (Z₁ j) (massEval (r j)) (v j)) atTop (𝓝 0) := by
    simpa only [archMean_mass_swap] using hvr
  have hd₁ := sphere_arch_test_rate Z₁ Z₂ h₁ h₂ v m₁ (fun j => -u₁ j (x₁ j))
    (fun j => (G j).fiberWeight) (fun j => (G j).targets) T M h2 hT hM
    (fun j => (hout j).nn) (fun j => (hout j).total.le) (fun j => (hout j).size)
    (fun j => (hout j).dom) hvf hsmall
  have hd₂ := sphere_arch_test_rate Z₂ Z₁ h₂ h₁ v m₂ (fun j => -u₂ j (x₂ j))
    (fun j => (G j).fiberWeight) (fun j => (G j).targets) T M h2 hT hM
    (fun j => (hout j).nn) (fun j => (hout j).total.le) (fun j => (hout j).size)
    (fun j => (hout j).dom) hvf₂ hsmall
  have hdR := sphere_arch_test_rate Z₁ Z₂ h₁ h₂ v m₁ (fun j => -u₁ j (x₁ j))
    (fun j => (G j).retainedWeight) (fun j => (G j).retainedSet) T M h2 hT hM
    (fun j => (hinc j).nn) (fun j => (hinc j).total.le) (fun j => (hinc j).size)
    (fun j => (hinc j).dom) hvr hsmall
  have hdR₂ := sphere_arch_test_rate Z₂ Z₁ h₂ h₁ v m₂ (fun j => -u₂ j (x₂ j))
    (fun j => (G j).retainedWeight) (fun j => (G j).retainedSet) T M h2 hT hM
    (fun j => (hinc j).nn) (fun j => (hinc j).total.le) (fun j => (hinc j).size)
    (fun j => (hinc j).dom) hvr₂ hsmall
  apply normalized_graph_impossible G u₁ u₂ x₁ x₂
    (fun j => logNormalize_injective _ (hz₁ j)) (fun j => logNormalize_injective _ (hz₂ j))
    hpos (fun j => (G j).nonempty) h2 hn D hD hlog₁ hlog₂ hx₁ hx₂
    (by simpa only [sub_eq_add_neg,u₁,logNormalize,z₁,m₁] using hd₁)
    (by simpa only [sub_eq_add_neg,u₂,logNormalize,z₂,m₂] using hd₂)
    (by simpa only [sub_eq_add_neg,u₁,logNormalize,z₁,m₁] using hdR)
    (by simpa only [sub_eq_add_neg,u₂,logNormalize,z₂,m₂] using hdR₂)
    ho
  intro j e y z hy hz
  have he := (ht j e y hy).trans (ht j e z hz).symm
  have hem := congrArg (v j).embedding he
  simp only [map_mul,map_sub] at hem
  dsimp only [u₁,u₂,logNormalize,z₁,z₂]
  linear_combination (Real.exp (pairMean (rawDepth (z₁ j))):ℂ)*
    (Real.exp (pairMean (rawDepth (z₂ j))):ℂ)*hem

end WeakPinned

end
end

end OAI

end

-- Adapted from Erdos1087/FrameBound.lean
section

open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section

/-- Bundling permits the finite index types to vary with the configuration. -/
structure Data (δ b d M : ℝ) where
  m : Model δ b
  U : Type
  J : Type
  fu : Fintype U
  fj : Fintype J
  G : @Sampling m.Q U _
  S : @ShellLaw m.Q J _ fj
  frame : @Model.Frame δ b m J U fj fu G S d M

instance {δ b d M : ℝ} (X : Data δ b d M) : Fintype X.U := X.fu
instance {δ b d M : ℝ} (X : Data δ b d M) : Fintype X.J := X.fj

namespace Data
variable {δ b d M : ℝ} (D : ℕ → Data δ b d M)

def n (X : Data δ b d M) := Fintype.card X.m.Q

lemma variance_lim {C : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hc : 0 < C)
    (hn : Tendsto (fun j => (D j).n) atTop atTop)
    (hscale : ∀ j, (D j).m.scale ≤ C)
    (I : ℕ → Type) [∀ j, Fintype (I j)] (w : ∀ j, I j → ℝ)
    (B : ∀ j, I j → Finset (D j).m.Q) (hf : ∀ j, Family (w j) (B j) d M) :
    Tendsto (fun j => weightedIntegral (D j).m.weight
      (varianceCell (w j) (B j) (cutoff (D j).n (d/2)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hM : 0 < M := by linarith
  have ht := hn.eventually (eventual_family δ b hd hd' hm hM (div_pos he hc))
  filter_upwards [ht] with j hj
  have hh := hj _ _ _ (D j).G.axes (D j).S (D j).frame.full rfl _ (w j) (B j) (hf j)
  have h0 : 0 ≤ weightedIntegral (D j).m.weight
      (varianceCell (w j) (B j) (cutoff (D j).n (d/2))) :=
    sum_nonneg fun C _ => mul_nonneg ((D j).m.weight_nonneg C)
      (varianceCell_nonneg _ _ _ (hf j).nn C)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  have hh' := (div_lt_iff₀ (D j).m.scale_pos).mp hh
  exact hh'.trans_le ((mul_le_mul_of_nonneg_left (hscale j)
    (div_pos he hc).le).trans_eq (div_mul_cancel₀ _ hc.ne'))

theorem impossible {C : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hc : 0 < C)
    (hn : Tendsto (fun j => (D j).n) atTop atTop)
    (hscale : ∀ j, (D j).m.scale ≤ C) : False := by
  let T := fun j => cutoff (D j).n (d/2)
  have hT (j) : 1 ≤ T j := by
    have hp : 0 < (D j).n := (D j).m.Npos
    unfold T
    rw [cutoff_pow hp]
    exact Real.one_le_rpow (by exact_mod_cast hp) (by linarith)
  have hsmall : Tendsto (fun j => T j / (D j).n) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ ((decay_lim (half_pos hd)).comp hn)
    refine Eventually.of_forall fun j => ?_
    exact (mul_div_cancel_right₀ _ (show ((D j).n:ℝ) ≠ 0 by
      exact_mod_cast (show 0 < (D j).n from (D j).m.Npos).ne')).symm
  have hlo : Tendsto (fun j => (D j).G.loss) atTop (𝓝 0) := by
    have hl := ((decay_lim hd).comp hn).const_mul M
    rw [mul_zero] at hl
    exact squeeze_zero (fun j => (D j).G.loss_nn) (fun j => (D j).frame.loss) hl
  have ho := variance_lim D hd hd' hm hc hn hscale (fun j => (D j).U)
    (fun j => (D j).G.fiberWeight) (fun j => (D j).G.targets) (fun j => (D j).frame.out)
  have hi := variance_lim D hd hd' hm hc hn hscale (fun j => (D j).G.Inc)
    (fun j => (D j).G.retainedWeight) (fun j => (D j).G.retainedSet) (fun j => (D j).frame.inc)
  choose t ht using (fun j => (D j).frame.radii)
  let _ : ∀ j, NumberField (D j).m.K := fun j => (D j).m.field
  refine OAI.WeakPinned.weighted_no_bounded (V := fun j => (D j).m.Q)
    (I := fun j => (D j).U) (K := fun j => (D j).m.K)
    (fun j => (D j).G) (fun j => (D j).m.Z₁) (fun j => (D j).m.Z₂)
    (fun j => (D j).m.inj₁) (fun j => (D j).m.inj₂)
    d M (by linarith) (tendsto_natCast_atTop_atTop.comp hn) (fun j => (D j).frame.norm)
    (fun j => (D j).frame.out) (fun j => (D j).frame.inc) T hT hsmall ho hi hlo t ht C hc.le ?_
  intro j
  change (D j).m.W₂ + (D j).m.meanPotential ≤ C
  have hh := hscale j
  unfold Model.scale at hh
  linarith

end Data

theorem frame_bound {d M : ℝ} (δ b : ℝ) (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) :
    ∃ N : ℕ, ∀ X : Data δ b d M, X.n ≤ N := by
  obtain ⟨C,hC,h⟩ := eventual_bounded δ b hd hd' hm
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  by_contra! hf
  choose D hD using (fun j => hf (n+j))
  have ht : Tendsto (fun j => (D j).n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => le_trans (Nat.le_add_left j n) (hD j).le)
      tendsto_id
  exact Data.impossible D hd hd' hm hC ht fun j =>
    hn (D j).n (by have := hD j; omega) _ _ _ _ _ (D j).frame rfl

end
end Erdos1087

end

-- Adapted from Erdos1087/Saturation.lean
section

/-! Enlarge the selected family by every axis having both required sizes.
The deletion inequality survives this enlargement. -/
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

lemma retain_mono {Q : Finset ℝ²} {A B : Finset Axis} (h : A ⊆ B) :
    retain Q A ⊆ retain Q B :=
  fun _ hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,h (mem_filter.mp hq).2⟩

lemma Core.enlarge {P Q : Finset ℝ²} {A B : Finset Axis} {t : ℕ} {b : ℝ}
    (h : Core P Q A t b) (hab : A ⊆ B) (hb : B ⊆ axes P)
    (hl : ∀ L ∈ B, t ≤ #(centers Q L) ∧ t ≤ #(ends Q L)) : Core P Q B t b := by
  refine ⟨h.sub,hb,hl,h.upper,h.sites,
    h.mass.trans (Nat.mul_le_mul_left _ (card_le_card (retain_mono hab))),?_⟩
  intro R hr
  have he : retain R B \ retain R A ⊆ retain Q B \ retain Q A := by
    intro q hq
    obtain ⟨hrb,hra⟩ := mem_sdiff.mp hq
    have hr' := (mem_filter.mp hrb).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨retain_sub hr B hrb,(mem_filter.mp hrb).2⟩,
      fun ha => hra (mem_filter.mpr ⟨hr',(mem_filter.mp ha).2⟩)⟩
  have he' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card he)
  rw [card_sdiff_of_subset (retain_mono hab),card_sdiff_of_subset (retain_mono hab),
    Nat.cast_sub (card_le_card (retain_mono hab)),
    Nat.cast_sub (card_le_card (retain_mono hab))] at he'
  linarith [h.delete R hr]

namespace Model
variable {δ b : ℝ} (m : Model δ b)

abbrev k := threshold δ #m.P
abbrev W := (#(isoTriples m.Q) : ℝ)
abbrev W₀ := (#(isoTriples m.P) : ℝ)
abbrev R := (#(retain m.Q m.A) : ℝ)

lemma k2 : 2 ≤ m.k := (by decide : 2 ≤ 256).trans m.threshold_ge

def Filled : Prop := m.W ≤ m.R + 2 * m.k * (#m.P : ℝ)^2

theorem fill : ∃ m' : Model δ b, #m.P = #m'.P ∧ m'.Filled := by
  let B := (axes m.P).filter fun L => m.k ≤ #(centers m.Q L) ∧ m.k ≤ #(bases m.Q L)
  have hs : m.A ⊆ B := by
    intro L hl
    have he := m.active.large L hl
    rw [ends_card (m.k2.trans he.1)] at he
    exact mem_filter.mpr ⟨m.active.axes_sub hl,he⟩
  have hl : ∀ L ∈ B, m.k ≤ #(centers m.Q L) ∧ m.k ≤ #(ends m.Q L) := by
    intro L hL
    have he := (mem_filter.mp hL).2
    rw [ends_card (m.k2.trans he.1)]
    exact he
  have hb : B ⊆ axes m.P := filter_subset _ _
  refine ⟨{ m with A := B, active := m.active.enlarge hs hb hl },rfl,?_⟩
  change m.W ≤ (#(retain m.Q B) : ℝ) + 2 * m.k * (#m.P : ℝ)^2
  have ht : #(isoTriples m.Q) ≤ #(retain m.Q B) + 2 * m.k * #m.P^2 := by
    rw [← retain_all m.active.sub,retain_sum,retain_sum,← sum_sdiff hb,add_comm]
    refine Nat.add_le_add_left ?_ _
    refine le_trans (sum_le_sum ?_) (le_trans
      (sum_le_sum_of_subset (sdiff_subset (s := axes m.P) (t := B))) (fee_sum m.P m.k))
    intro L hL
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hL
    apply fee_of_small m.active.sub m.k2
    by_contra! h
    exact h₂ (mem_filter.mpr ⟨h₁,h⟩)
  exact_mod_cast ht

lemma W₀_pos : 0 < m.W₀ := m.record.mass_pos

lemma original_bound : m.W₀ ≤ 2 * m.R := by
  have h := Nat.cast_le (α := ℝ) |>.mpr m.active.mass
  push_cast at h
  change 31 * m.W₀ ≤ 32 * m.R at h
  linarith [m.W₀_pos]

lemma R_pos : 0 < m.R := by linarith [m.original_bound,m.W₀_pos]

lemma R_le : m.R ≤ m.W := Nat.cast_le.mpr (card_filter_le _ _)

lemma W_pos : 0 < m.W := m.R_pos.trans_le m.R_le

lemma W_le : m.W ≤ m.W₀ := by
  have he := retain_sub m.active.sub (axes m.P)
  rw [retain_all m.active.sub] at he
  exact Nat.cast_le.mpr (card_le_card he)

lemma W₀_le : m.W₀ ≤ 2 * m.W :=
  m.original_bound.trans (by gcongr; exact m.R_le)

lemma size_le : (Fintype.card m.Q : ℝ) ≤ #m.P := by
  rw [Fintype.card_coe]
  exact_mod_cast card_le_card m.active.sub

lemma size_bound : (#m.P : ℝ) ≤ 2 * Fintype.card m.Q := by
  rw [Fintype.card_coe]
  have h := m.active.sites
  exact_mod_cast (show #m.P ≤ 2 * #m.Q by omega)

lemma n_pos : (0:ℝ) < Fintype.card m.Q := by exact_mod_cast m.Npos

lemma k_large (hd : 0 < δ) : (Fintype.card m.Q : ℝ)^(δ/4) ≤ m.k := by
  have hx := m.record.pos
  have hp := Real.rpow_pos_of_pos hx (δ/4)
  have he : ((#m.P : ℝ)^(δ/4))^2 = (#m.P:ℝ)^(δ/2) := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
    ring_nf
  have hu := m.grow
  have hg : (#m.P:ℝ)^(δ/2) < (m.k:ℝ) + 1 := Nat.lt_floor_add_one _
  refine (Real.rpow_le_rpow (by positivity) m.size_le (by positivity : 0 ≤ δ/4)).trans ?_
  nlinarith

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/Sites.lean
section

/-! Passing between the ambient plane and its finite subtype. -/
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

def sites (Q B : Finset ℝ²) : Finset Q := univ.filter fun x => x.val ∈ B

def planeSet {Q : Finset ℝ²} (C : Finset Q) := C.image Subtype.val

variable {Q B : Finset ℝ²}

@[simp] lemma mem_sites {x : Q} : x ∈ sites Q B ↔ x.val ∈ B := by simp [sites]

@[simp] lemma mem_planeSet {x : Q} {C : Finset Q} : x.val ∈ planeSet C ↔ x ∈ C := by
  simp [planeSet]

lemma planeSet_sub (C : Finset Q) : planeSet C ⊆ Q := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property

@[simp] lemma planeSet_card (C : Finset Q) : #(planeSet C) = #C :=
  card_image_of_injective _ Subtype.val_injective

lemma planeSet_sites (hb : B ⊆ Q) : planeSet (sites Q B) = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_sites.mp hy
  · exact fun h => mem_image.mpr ⟨⟨x,hb h⟩,mem_sites.mpr h,rfl⟩

lemma sites_card (hb : B ⊆ Q) : #(sites Q B) = #B := by
  rw [← planeSet_card,planeSet_sites hb]

lemma sum_sites (hb : B ⊆ Q) (f : ℝ² → ℝ) : ∑ x ∈ sites Q B, f x = ∑ x ∈ B, f x := by
  conv => rhs; rw [← planeSet_sites hb, planeSet, sum_image (Subtype.val_injective.injOn)]

lemma sum_index {α : Type*} (F : Finset α) (f : α → ℝ) :
    (∑ i : F, f i) = ∑ i ∈ F, f i := by
  rw [univ_eq_attach,sum_attach]

lemma prob_sum_weight {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (f : V → ℝ) : ∑ y, prob C y * f y = (∑ y ∈ C, f y) / #C := by
  simp [prob,div_eq_mul_inv,mul_comm,sum_mul]

lemma mass_sites (x : ℝ²) (r : ℝ) (C : Finset Q) :
    OAI.WeakPinned.SmallFiber.mass (prob (sites Q (shell Q x r))) C =
      (#(shell (planeSet C) x r) : ℝ) / #(shell Q x r) := by
  have he : sites Q (shell Q x r) ∩ C = sites Q (shell (planeSet C) x r) := by
    ext y
    simp [shell,y.property,and_comm]
  rw [OAI.WeakPinned.SmallFiber.mass,sum_prob_cell,cellProb,he,
    sites_card (B:=shell (planeSet C) x r) ((filter_subset _ _).trans (planeSet_sub C)),sites_card (B:=shell Q x r) (filter_subset _ _)]

lemma ends_subset (Q : Finset ℝ²) (L : Axis) : ends Q L ⊆ Q := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact (mem_offDiag.mp (mem_filter.mp hp).1).1

lemma centers_subset (Q : Finset ℝ²) (L : Axis) : centers Q L ⊆ Q := filter_subset _ _

/-- Equality of the integrals against every function of a directed leg. -/
def Counts (T : Finset Triple) (q : Q → Q → ℝ) : Prop :=
  ∀ f : ℝ² → ℝ² → ℝ, (#T : ℝ) * (∑ x, ∑ y, q x y * f x y) =
    ∑ t ∈ T, f t.2 t.1.1

namespace Counts
variable {T U : Finset Triple} {q p : Q → Q → ℝ}

lemma point (h : Counts T q) (x y : Q) : (#T : ℝ) * q x y =
    #({t ∈ T | t.2 = x.val ∧ t.1.1 = y.val}) := by
  have e := h (fun a b => if a = x.val ∧ b = y.val then 1 else 0)
  rw [sum_boole] at e
  simpa [mul_ite,ite_and] using e

lemma mono (h : Counts T q) (g : Counts U p) (hs : T ⊆ U) (x y : Q) :
    (#T : ℝ) * q x y ≤ (#U : ℝ) * p x y := by
  rw [h.point,g.point]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))

lemma square (h : Counts T q) (C : Finset Q) :
    (#T : ℝ) * box q C C = #({t ∈ T | t.2 ∈ planeSet C ∧ t.1.1 ∈ planeSet C}) := by
  have e := h (fun a b => if a ∈ planeSet C ∧ b ∈ planeSet C then 1 else 0)
  rw [sum_boole] at e
  simpa [box,mul_ite,ite_and,-univ_eq_attach] using e

lemma crossing (h : Counts T q) (C : Finset Q) :
    (#T : ℝ) * (box q C Cᶜ + box q Cᶜ C) =
      #({t ∈ T | separated (planeSet C) t.2 t.1.1}) := by
  have e := h (fun a b => if separated (planeSet C) a b then 1 else 0)
  rw [sum_boole] at e
  suffices ∀ x y : Q, q x y * (if separated (planeSet C) x y then 1 else 0) =
      (if x ∈ C then if y ∈ Cᶜ then q x y else 0 else 0) +
      (if x ∈ Cᶜ then if y ∈ C then q x y else 0 else 0) by
    rw [← e]
    simp only [this,sum_add_distrib]
    simp [box,-univ_eq_attach,-mem_compl]
  intro x y
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [separated,hx,hy]

lemma marginals (h : Counts T q) {P : Finset ℝ²} (ht : T ⊆ isoTriples P)
    (x : Q) : (#T : ℝ) * ((∑ y, q x y) + ∑ y, q y x) ≤ 2 * #(hitOne P {x.val}) := by
  have h1 : (#T : ℝ) * (∑ y, q x y) = #({t ∈ T | t.2 = x.val}) := by
    have e := h (fun a _ => if a = x.val then 1 else 0)
    rw [sum_boole] at e
    simpa [mul_ite] using e
  have h2 : (#T : ℝ) * (∑ y, q y x) = #({t ∈ T | t.1.1 = x.val}) := by
    have e := h (fun _ b => if b = x.val then 1 else 0)
    rw [sum_boole] at e
    simpa [mul_ite] using e
  rw [mul_add,h1,h2,two_mul]
  apply add_le_add <;> apply Nat.cast_le.mpr <;> apply card_le_card
  · intro t ht'
    obtain ⟨hT,hx⟩ := mem_filter.mp ht'
    exact mem_filter.mpr ⟨ht hT,Or.inr (Or.inr (mem_singleton.mpr hx))⟩
  · intro t ht'
    obtain ⟨hT,hx⟩ := mem_filter.mp ht'
    exact mem_filter.mpr ⟨ht hT,Or.inl (mem_singleton.mpr hx)⟩

end Counts

end
end Erdos1087

end

-- Adapted from Erdos1087/CircleCounts.lean
section

/-! Ordered wedges split according to their center and radius. -/
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

abbrev Pin := ℝ² × ℝ
def allPins (Q : Finset ℝ²) := Q ×ˢ radii Q
def ringSet (Q : Finset ℝ²) (p : Pin) := shell Q p.1 p.2
def pins (Q : Finset ℝ²) (k : ℕ) := (allPins Q).filter fun p => k ≤ #(ringSet Q p)
def pinOf (t : Triple) : Pin := (t.2,dist t.2 t.1.1)
def wedges (Q : Finset ℝ²) (k : ℕ) :=
  (isoTriples Q).filter fun t => k ≤ #(ringSet Q (pinOf t))

lemma ring_subset (Q : Finset ℝ²) (p : Pin) : ringSet Q p ⊆ Q := filter_subset _ _

lemma wedges_two (Q : Finset ℝ²) : wedges Q 2 = isoTriples Q := by
  refine filter_true_of_mem ?_
  intro t ht
  obtain ⟨hu,hn,he⟩ := mem_filter.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hu).1
  exact one_lt_card.mpr ⟨t.1.1,mem_filter.mpr ⟨ha,rfl⟩,
    t.1.2,mem_filter.mpr ⟨hb,he.symm⟩,hn⟩

lemma pin_fiber {Q : Finset ℝ²} {k : ℕ} {p : Pin} (hp : p ∈ pins Q k) :
    (wedges Q k).filter (fun q => pinOf q = p) =
      (ringSet Q p).offDiag ×ˢ {p.1} := by
  ext q
  constructor
  · intro h
    obtain ⟨h₁,rfl⟩ := mem_filter.mp h
    obtain ⟨hu,hn,he⟩ := mem_filter.mp (mem_filter.mp h₁).1
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hu).1
    exact mem_product.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨ha,rfl⟩,
      mem_filter.mpr ⟨hb,he.symm⟩,hn⟩,mem_singleton.mpr rfl⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp h₁
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    obtain ⟨hb',he'⟩ := mem_filter.mp hb
    have hx := mem_singleton.mp h₂
    have hi : pinOf q = p := Prod.ext hx (show dist q.2 q.1.1 = p.2 by rw [hx]; exact he)
    have hc : q.2 ∈ Q := hx.symm ▸ (mem_product.mp (mem_filter.mp hp).1).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨ha',hb'⟩,hc⟩,hn,by rw [hx]; exact he.trans he'.symm⟩,
      by rw [hi]; exact (mem_filter.mp hp).2⟩,hi⟩

lemma offDiag_eval (S : Finset ℝ²) (f : ℝ² → ℝ) :
    ∑ p ∈ S.offDiag, f p.1 = ((#S - 1 : ℕ):ℝ) * ∑ y ∈ S, f y := by
  have hh : ∀ p ∈ S.offDiag, p.1 ∈ S := fun _ h => (mem_offDiag.mp h).1
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) hh,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have he : S.offDiag.filter (fun p => p.1 = y) = {y} ×ˢ S.erase y := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_offDiag,mem_product,mem_singleton,mem_erase]
    constructor
    · rintro ⟨⟨_, hb, hab⟩, rfl⟩
      exact ⟨rfl, hab.symm, hb⟩
    · rintro ⟨rfl, hba, hb⟩
      exact ⟨⟨hy, hb, hba.symm⟩, rfl⟩
  rw [he,sum_product,sum_singleton]
  simp only [sum_const,card_erase_of_mem hy,nsmul_eq_mul]

theorem pin_sum (Q : Finset ℝ²) (k : ℕ) (f : ℝ² → ℝ² → ℝ) :
    ∑ t ∈ wedges Q k, f t.2 t.1.1 =
      ∑ p ∈ pins Q k, ((#(ringSet Q p) - 1 : ℕ):ℝ) * ∑ y ∈ ringSet Q p, f p.1 y := by
  have hs : ∀ t ∈ wedges Q k, pinOf t ∈ pins Q k := by
    intro t h
    obtain ⟨ht,hh⟩ := mem_filter.mp h
    obtain ⟨hab,hx⟩ := mem_product.mp (mem_filter.mp ht).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_image.mpr ⟨(t.2,t.1.1),
      mem_product.mpr ⟨hx,(mem_product.mp hab).1⟩,rfl⟩⟩,hh⟩
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun p hp => ?_
  rw [pin_fiber hp,sum_product]
  simp only [sum_singleton]
  exact offDiag_eval _ _

def pinWeight (Q : Finset ℝ²) (p : Pin) : ℝ :=
  ((#(ringSet Q p) - 1 : ℕ):ℝ) * #(ringSet Q p)

theorem pin_count (Q : Finset ℝ²) (k : ℕ) :
    ∑ p ∈ pins Q k, pinWeight Q p = #(wedges Q k) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,pinWeight] using
    (pin_sum Q k (fun _ _ => 1)).symm

theorem thin_cost (Q : Finset ℝ²) (k : ℕ) :
    (#(isoTriples Q):ℝ) ≤ #(wedges Q k) + (k:ℝ) * (#Q:ℝ)^2 := by
  have h : ∑ p ∈ allPins Q, pinWeight Q p = #(isoTriples Q) := by
    unfold allPins
    rw [sum_product,← shell_count Q]
    simp only [Nat.cast_sum,Nat.cast_mul,pinWeight,ringSet,mul_comm]
  have hb : pins Q k ⊆ allPins Q := filter_subset _ _
  rw [← h,← pin_count,← sum_sdiff hb,add_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ p ∈ allPins Q \ pins Q k, (k:ℝ) * #(ringSet Q p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
      have hl : #(ringSet Q p) < k := lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨ha,hh⟩)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
    _ ≤ ∑ p ∈ allPins Q, (k:ℝ) * #(ringSet Q p) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
    _ = _ := by
      rw [← mul_sum,allPins,sum_product]
      simp only [ringSet, ← Nat.cast_sum]
      rw [sum_congr rfl (shell_first (Subset.refl Q)),sum_const,smul_eq_mul]
      push_cast
      ring

end
end Erdos1087

end

-- Adapted from Erdos1087/CircleLaw.lean
section

open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

variable {Q : Finset ℝ²} {k : ℕ}

def apex (j : pins Q k) : Q := ⟨j.val.1,(mem_product.mp (mem_filter.mp j.property).1).1⟩
def orbit (j : pins Q k) : Finset Q := sites Q (ringSet Q j.val)

lemma orbit_card (j : pins Q k) : #(orbit j) = #(ringSet Q j.val) :=
  sites_card (ring_subset _ _)

lemma orbit_large (j : pins Q k) : k ≤ #(orbit j) :=
  (mem_filter.mp j.property).2.trans_eq (orbit_card j).symm

lemma orbit_nonempty (hk : 2 ≤ k) (j : pins Q k) : (orbit j).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) (orbit_large j))

lemma apex_off (hk : 2 ≤ k) (j : pins Q k) : apex j ∉ orbit j := by
  intro h
  have he : dist j.val.1 j.val.1 = j.val.2 := (mem_filter.mp (mem_sites.mp h)).2
  rw [dist_self] at he
  have hh : orbit j ⊆ {apex j} := by
    intro y hy
    have h0 : dist j.val.1 y.val = j.val.2 := (mem_filter.mp (mem_sites.mp hy)).2
    exact mem_singleton.mpr (Subtype.ext (dist_eq_zero.mp (h0.trans he.symm)).symm)
  have ht := (hk.trans (orbit_large j)).trans (card_le_card hh)
  simp at ht

def circles (Q : Finset ℝ²) (k : ℕ) (hk : 2 ≤ k) (hw : (0:ℝ) < #(wedges Q k)) :
    ShellLaw Q (pins Q k) where
  w j := pinWeight Q j.val / #(wedges Q k)
  p j := prob (orbit j)
  x := apex
  nn _ := by unfold pinWeight; positivity
  total := by
    rw [← sum_div,sum_index _ (pinWeight Q),pin_count,div_self hw.ne']
  pos _ _ := prob_pos _ _
  unit j := sum_prob _ (orbit_nonempty hk j)
  off j := by simp [prob,apex_off hk]

lemma circle_eval (hk : 2 ≤ k) (hw : (0:ℝ) < #(wedges Q k))
    (j : pins Q k) (f : ℝ² → ℝ² → ℝ) :
    (#(wedges Q k):ℝ) * ((circles Q k hk hw).w j *
      ∑ y, (circles Q k hk hw).p j y * f ((circles Q k hk hw).x j) y) =
    ((#(ringSet Q j.val) - 1 : ℕ):ℝ) * ∑ y ∈ ringSet Q j.val, f j.val.1 y := by
  have hp : (0:ℝ) < #(ringSet Q j.val) := by
    rw [← orbit_card]
    exact_mod_cast card_pos.mpr (orbit_nonempty hk j)
  change (#(wedges Q k):ℝ) * (pinWeight Q j.val / #(wedges Q k) *
    ∑ y : Q, prob (orbit j) y * f j.val.1 y) = _
  rw [prob_sum_weight (orbit j) (fun y => f j.val.1 y),orbit_card,orbit,
    sum_sites (ring_subset Q j.val) (f j.val.1),pinWeight]
  field_simp

theorem circle_counts (hk : 2 ≤ k) (hw : (0:ℝ) < #(wedges Q k)) :
    Counts (wedges Q k) (circles Q k hk hw).joint := by
  intro f
  rw [ShellLaw.joint,ShellLaw.edge_expectation _ _ _ (fun x y : Q => f x y),
    mul_sum,pin_sum]
  exact (sum_congr rfl fun j _ => circle_eval hk hw j f).trans
    (sum_index (pins Q k) (fun p => ((#(ringSet Q p) - 1 : ℕ):ℝ) *
      ∑ y ∈ ringSet Q p, f p.1 y))

namespace Model
variable {δ b : ℝ} (m : Model δ b)

lemma circle_radii {k : ℕ} (hk : 2 ≤ k) :
    ∃ t : pins m.Q k → m.K, ∀ j y, y ∈ orbit j →
      (m.Z₁ (apex j)-m.Z₁ y)*(m.Z₂ (apex j)-m.Z₂ y) = t j := by
  choose a ha using (fun j : pins m.Q k => orbit_nonempty hk j)
  refine ⟨fun j => (m.Z₁ (apex j)-m.Z₁ (a j))*(m.Z₂ (apex j)-m.Z₂ (a j)),?_⟩
  intro j y hy
  apply (m.pattern _ _ _ _).mpr
  have he : dist j.val.1 y.val = j.val.2 := (mem_filter.mp (mem_sites.mp hy)).2
  exact he.trans (show dist j.val.1 (a j).val = j.val.2 from
    (mem_filter.mp (mem_sites.mp (ha j))).2).symm

lemma full_pos : (0:ℝ) < #(wedges m.Q 2) := by rw [wedges_two]; exact m.W_pos

def full : ShellLaw m.Q (pins m.Q 2) := circles m.Q 2 le_rfl m.full_pos

lemma full_counts : Counts (isoTriples m.Q) m.full.joint := by
  have he := circle_counts le_rfl m.full_pos
  change Counts (wedges m.Q 2) m.full.joint at he
  rwa [wedges_two] at he

lemma full_radial : ∃ t : pins m.Q 2 → m.K, m.full.Radial m.Z₁ m.Z₂ t := by
  obtain ⟨t,ht⟩ := m.circle_radii (k:=2) le_rfl
  refine ⟨t,fun j y hy => ht j y ?_⟩
  by_contra h
  exact hy (by simp [full,circles,prob,h])

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/CircleMoment.lean
section

open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

namespace Model
variable {δ b : ℝ} (m : Model δ b)

def charge (B : Finset ℝ²) (p : Pin) : ℝ :=
  pinWeight m.Q p * ((#(ringSet B p):ℝ) / #(ringSet m.Q p)) ^ 2

lemma charge_sum {B : Finset ℝ²} (hs : B ⊆ m.Q) :
    ∑ p ∈ B ×ˢ radii m.Q, m.charge B p ≤ (#(isoTriples B):ℝ) + (#B:ℝ)^2 := by
  have he (s : ℕ) : ((s-1:ℕ):ℝ) * s = (s:ℝ)*((s:ℝ)-1) := by
    cases s <;> simp [mul_comm]
  rw [sum_product]
  simp only [charge,pinWeight,he,ringSet]
  exact weighted_shell_moment hs

lemma charge_eval (C : Finset m.Q) (j : pins m.Q 2) :
    m.W * (m.full.w j * (if m.full.x j ∈ C then
      (OAI.WeakPinned.SmallFiber.mass (m.full.p j) C)^2 else 0)) =
    if j.val.1 ∈ planeSet C then m.charge (planeSet C) j.val else 0 := by
  have he : m.full.w j = pinWeight m.Q j.val / m.W := by
    simp only [full,circles,wedges_two,W]
  have hu : j.val.1 ∈ planeSet C ↔ m.full.x j ∈ C := mem_planeSet (x:=apex j) (C:=C)
  simp only [hu]
  rw [he,← mul_assoc,mul_div_cancel₀ _ m.W_pos.ne']
  by_cases hx : m.full.x j ∈ C
  · simp only [hx,ite_true]
    exact congrArg (fun z => pinWeight m.Q j.val * z^2) (mass_sites j.val.1 j.val.2 C)
  · simp [hx]

theorem full_moment (C : Finset m.Q) :
    m.W * m.full.moment C ≤ (#(isoTriples (planeSet C)):ℝ) + (#C:ℝ)^2 := by
  have hs := m.charge_sum (planeSet_sub C)
  rw [planeSet_card] at hs
  refine le_trans ?_ hs
  unfold ShellLaw.moment
  rw [mul_sum]
  simp_rw [m.charge_eval C]
  rw [sum_index (pins m.Q 2) (fun p =>
    if p.1 ∈ planeSet C then m.charge (planeSet C) p else 0),← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by
    unfold charge pinWeight; positivity
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  exact mem_product.mpr ⟨hb,(mem_product.mp (mem_filter.mp ha).1).2⟩

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/RichAxes.lean
section

open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

namespace Model
variable {δ b : ℝ} (m : Model δ b)

/-- Select an ordered retained triple uniformly and keep its axis mark. -/
def axisLaw : AxisFamily m.Q m.A where
  w i := (#(ends m.Q i.val) : ℝ) * #(centers m.Q i.val) / m.R
  L i := sites m.Q (centers m.Q i.val)
  R i := sites m.Q (ends m.Q i.val)
  nn _ := by have := m.R_pos; positivity
  total := by
    rw [sum_index m.A (fun L => (#(ends m.Q L) : ℝ) * #(centers m.Q L) / m.R),
      ← sum_div,div_eq_iff m.R_pos.ne',one_mul]
    unfold R
    exact_mod_cast (m.active.axis_count m.k2).symm
  L2 i := by
    rw [sites_card (centers_subset _ _)]
    exact m.k2.trans (m.active.large i.val i.property).1
  R2 i := by
    rw [sites_card (ends_subset _ _)]
    exact m.k2.trans (m.active.large i.val i.property).2
  sep i := by
    apply disjoint_left.mpr
    exact fun _ ha hb => disjoint_left.mp Core.axis_disjoint (mem_sites.mp ha) (mem_sites.mp hb)

lemma axis_large (hd : 0 < δ) (i : m.A) :
    (Fintype.card m.Q:ℝ)^(δ/4) ≤ #(m.axisLaw.L i) ∧
    (Fintype.card m.Q:ℝ)^(δ/4) ≤ #(m.axisLaw.R i) := by
  simp only [axisLaw,sites_card (centers_subset _ _),sites_card (ends_subset _ _)]
  exact ⟨(m.k_large hd).trans (Nat.cast_le.mpr (m.active.large i.val i.property).1),
    (m.k_large hd).trans (Nat.cast_le.mpr (m.active.large i.val i.property).2)⟩

lemma axis_integral (i : m.A) (f : ℝ² → ℝ² → ℝ) :
    m.R * (m.axisLaw.w i *
      (∑ x, ∑ y, prob (m.axisLaw.L i) x * prob (m.axisLaw.R i) y * f x y)) =
      ∑ y ∈ ends m.Q i.val, ∑ x ∈ centers m.Q i.val, f x y := by
  let L := m.axisLaw.L i
  let D := m.axisLaw.R i
  have hl : (0:ℝ) < #L := by
    exact_mod_cast (by decide : 0 < 2).trans_le (m.axisLaw.L2 i)
  have hd : (0:ℝ) < #D := by
    exact_mod_cast (by decide : 0 < 2).trans_le (m.axisLaw.R2 i)
  have hw : m.axisLaw.w i = (#D:ℝ) * #L / m.R := by
    simp only [L,D,axisLaw,sites_card (centers_subset _ _),sites_card (ends_subset _ _)]
  have he (y : m.Q) : (∑ x, prob L x * prob D y * f x y) =
      prob D y * ((∑ x ∈ centers m.Q i.val, f x y) / #L) := by
    rw [← sum_sites (centers_subset m.Q i.val) (fun x => f x y)]
    change _ = prob D y * ((∑ x ∈ L, f x y) / #L)
    rw [← prob_sum_weight L (fun x => f x y),mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [hw,sum_comm]
  change m.R * ((#D:ℝ) * #L / m.R * (∑ y, ∑ x, prob L x * prob D y * f x y)) = _
  simp_rw [he]
  rw [prob_sum_weight D (fun y => (∑ x ∈ centers m.Q i.val, f x y) / #L),
    ← sum_div,← sum_sites (ends_subset m.Q i.val)
      (fun y => ∑ x ∈ centers m.Q i.val, f x y)]
  change _ = ∑ y ∈ D, ∑ x ∈ centers m.Q i.val, f x y
  have := m.R_pos
  field_simp

theorem axis_counts : Counts (retain m.Q m.A) m.axisLaw.joint := by
  intro f
  rw [AxisFamily.joint, prodLaw_eval,mul_sum,
    m.active.product_sum m.k2 (fun _ x y => f x y)]
  exact (sum_congr rfl fun i _ => m.axis_integral i f).trans
    (sum_index m.A (fun L => ∑ y ∈ ends m.Q L, ∑ x ∈ centers m.Q L, f x y))

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/Discard.lean
section

/-! Exact loss on passing to the two retained populations. -/
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

lemma Counts.distance {Q : Finset ℝ²} {T U : Finset Triple} {q p : Q → Q → ℝ}
    (h : Counts T q) (g : Counts U p) (hs : T ⊆ U)
    (hn : ∀ x y, 0 ≤ q x y) (hq : (∑ x, ∑ y, q x y) = 1)
    (hp : (∑ x, ∑ y, p x y) = 1) :
    (#U:ℝ) * (∑ x, ∑ y, |q x y - p x y|) ≤ 2 * ((#U:ℝ) - #T) := by
  have he : (#T:ℝ) ≤ #U := by exact_mod_cast card_le_card hs
  have hi (x y : Q) : (#U:ℝ) * |q x y - p x y| ≤
      ((#U:ℝ) - #T) * q x y + ((#U:ℝ) * p x y - #T * q x y) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) #U), ← abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) #U)]
    have hh := h.mono g hs x y
    have ho := mul_nonneg (sub_nonneg.mpr he) (hn x y)
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∑ x, ∑ y, (((#U:ℝ) - #T) * q x y + ((#U:ℝ) * p x y - #T * q x y)) := by
      simp only [mul_sum]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => hi x y
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hq,hp]
      ring

namespace Model
variable {δ b : ℝ} (m : Model δ b)

abbrev H := (#(wedges m.Q m.k):ℝ)

lemma thin : m.W ≤ m.H + m.k * (#m.P:ℝ)^2 := by
  refine (thin_cost m.Q m.k).trans (add_le_add le_rfl ?_)
  have hs := card_le_card m.active.sub
  gcongr

lemma H_le : m.H ≤ m.W := Nat.cast_le.mpr (card_filter_le _ _)

lemma rich_lower : m.W₀ ≤ 4 * m.H := by
  have ht : 256 * (m.k:ℝ) * (#m.P:ℝ)^2 ≤ m.W₀ := m.record.threshold_cost m.grow
  linarith [m.W₀_le,m.thin,m.W₀_pos]

lemma H_pos : 0 < m.H := by linarith [m.rich_lower,m.W₀_pos]

/-- Actual outgoing shells, paired with the actual axis mixture. -/
def sample : Sampling m.Q (pins m.Q m.k) where
  source := apex
  targets := orbit
  fiberWeight := (circles m.Q m.k m.k2 m.H_pos).w
  fiberWeight_nonneg := (circles m.Q m.k m.k2 m.H_pos).nn
  no_loop := apex_off m.k2
  nonempty := orbit_nonempty m.k2
  Inc := m.A
  fin := inferInstance
  axes := m.axisLaw

lemma normalized : m.sample.Normalized := (circles m.Q m.k m.k2 m.H_pos).total

lemma sample_counts : Counts (wedges m.Q m.k) m.sample.edgeLaw :=
  circle_counts m.k2 m.H_pos

lemma total_loss (hf : m.Filled) : m.W * m.sample.loss ≤ 6 * m.k * (#m.P:ℝ)^2 := by
  have hi := m.axis_counts.distance m.full_counts (filter_subset _ _)
    m.axisLaw.joint_nn m.axisLaw.joint_total m.full.joint_total
  have ho := m.sample_counts.distance m.full_counts (filter_subset _ _)
    m.sample.edgeLaw_nonneg (m.sample.sum_edgeLaw m.normalized) m.full.joint_total
  let a : ℝ := ∑ x, ∑ y, |m.axisLaw.joint x y - m.full.joint x y|
  let c : ℝ := ∑ x, ∑ y, |m.sample.edgeLaw x y - m.full.joint x y|
  change m.W * a ≤ 2 * (m.W - m.R) at hi
  change m.W * c ≤ 2 * (m.W - m.H) at ho
  have hu : m.sample.loss ≤ c + a := by
    rw [Sampling.loss,sum_comm]
    unfold c a
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [abs_sub_comm (m.axisLaw.joint x y)]
    exact abs_sub_le _ _ _
  refine (mul_le_mul_of_nonneg_left hu m.W_pos.le).trans ?_
  unfold Filled at hf
  linarith [m.thin]

lemma threshold_decay (hd : 0 < δ) :
    (m.k:ℝ) * (#m.P:ℝ)^2 ≤ m.W₀ * decay (Fintype.card m.Q) (δ/4) := by
  have hx := m.record.pos
  have hn := m.n_pos
  rw [decay,Real.rpow_neg hn.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hk : (m.k:ℝ) ≤ (#m.P:ℝ)^(δ/2) := Nat.floor_le (by positivity)
  have hs := (m.k_large hd).trans hk
  refine le_trans ?_ m.record.above.le
  rw [scale_identity hx,mul_right_comm (m.k:ℝ)]
  gcongr

lemma loss_bound (hd : 0 < δ) (hf : m.Filled) :
    m.sample.loss ≤ 12 * decay (Fintype.card m.Q) (δ/4) := by
  apply le_of_mul_le_mul_left _ m.W_pos
  have hs := mul_le_mul_of_nonneg_right m.W₀_le (decay_pos m.Npos (δ/4)).le
  linarith [m.total_loss hf,m.threshold_decay hd]

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/LegBounds.lean
section

open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

namespace Model
variable {δ b : ℝ} (m : Model δ b)

lemma all_sub : isoTriples m.Q ⊆ isoTriples m.P := by
  have he := retain_sub m.active.sub (axes m.P)
  rwa [retain_all m.active.sub] at he

lemma marginal_bound (hb : 0 < b) {T : Finset Triple} {q : m.Q → m.Q → ℝ}
    (h : Counts T q) (hs : T ⊆ isoTriples m.P) (hu : m.W₀ ≤ 4 * #T) (x : m.Q) :
    (∑ y, q x y) + (∑ y, q y x) ≤ (24/b) * prob univ x := by
  have ht : (0:ℝ) < #T := by linarith [m.W₀_pos]
  have hn := m.n_pos
  simp only [prob,mem_univ,ite_true,card_univ,mul_one_div]
  apply le_of_mul_le_mul_left _ ht
  refine (h.marginals hs x).trans ?_
  have hm : (#(hitOne m.P {x.val}):ℝ) * Fintype.card m.Q * b ≤ 3 * m.W₀ :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left m.size_le (by positivity)) hb.le) (m.active.upper x.val x.property)
  field_simp
  linarith

lemma record_density (C : Finset m.Q) :
    (#(planeSet C):ℝ) / #m.P ≤ dens C := by
  rw [planeSet_card,dens]
  exact div_le_div_of_nonneg_left (by positivity) m.n_pos m.size_le

lemma density_record (C : Finset m.Q) :
    dens C ≤ 2 * ((#(planeSet C):ℝ) / #m.P) := by
  rw [planeSet_card,dens,← mul_div_assoc,div_le_div_iff₀ m.n_pos m.record.pos]
  exact (mul_le_mul_of_nonneg_left m.size_bound (Nat.cast_nonneg #C)).trans_eq (by ring)

lemma record_power (C : Finset m.Q) {u v : ℝ} (hv : 0 < v) (h : v ≤ u) :
    ((#(planeSet C) : ℝ) / #m.P)^u ≤ dens C ^ v := by
  refine (Real.rpow_le_rpow (by positivity) (m.record_density C)
    (hv.le.trans h)).trans ?_
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (dens_nonneg _) (dens_le_one _) h
    (by intro _ hu; linarith)

theorem axis_square (hd : 0 < δ) (hd' : δ < 1) (C : Finset m.Q) :
    box m.axisLaw.joint C C ≤ 32 * dens C ^ (1+δ/4) := by
  rcases Nat.eq_zero_or_pos #C with hc | hc
  · rw [card_eq_zero.mp hc]
    simp only [box,sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (dens_nonneg _) _)
  have hp : 0 < #(planeSet C) := by simpa using hc
  have he := m.leg_concentration hd hd' (planeSet_sub C) hp
  rw [m.leg_product,← m.axis_counts.square] at he
  apply le_of_mul_le_mul_left _ m.R_pos
  refine he.trans ?_
  have hh := m.record_power C (v:=1+δ/4) (u:=1+δ) (by linarith) (by linarith)
  calc
    _ ≤ 16 * (2 * m.R) * dens C ^ (1+δ/4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left m.original_bound (by norm_num)) hh
        (by positivity) (by have := m.R_pos; positivity)
    _ = _ := by ring

theorem axis_cut (hd : 0 < δ) (C : Finset m.Q) (hc : 2 * #C ≤ Fintype.card m.Q) :
    dens C ≤ 32 * (box m.axisLaw.joint C Cᶜ + box m.axisLaw.joint Cᶜ C) := by
  have hs : 2 * #(planeSet C) ≤ #m.Q := by
    simpa only [Fintype.card_coe,planeSet_card] using hc
  have he := m.leg_expansion hd (planeSet_sub C) hs
  unfold mixedLegs at he
  rw [← m.axis_counts.crossing] at he
  have h₁ := mul_le_mul_of_nonneg_left (m.density_record C) m.W₀_pos.le
  have h₂ := mul_le_mul_of_nonneg_right (m.R_le.trans m.W_le) (dens_nonneg C)
  change m.W₀ * _ / 16 ≤ m.R * _ at he
  apply le_of_mul_le_mul_left _ m.R_pos
  linarith

lemma dominated (x y : m.Q) : m.axisLaw.joint x y ≤ 2 * m.full.joint x y := by
  have hh := m.axis_counts.mono m.full_counts (filter_subset _ _) x y
  apply le_of_mul_le_mul_left _ m.R_pos
  exact hh.trans ((mul_le_mul_of_nonneg_right (m.W_le.trans m.original_bound)
    (m.full.joint_nn x y)).trans_eq (by ring))

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/MomentBound.lean
section

open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

namespace Model
variable {δ b : ℝ} (m : Model δ b)

lemma card_squared (hd : 0 < δ) (C : Finset m.Q) :
    (#C:ℝ)^2 ≤ m.W₀ * decay (Fintype.card m.Q) (δ/4) * dens C ^ 2 := by
  have hs : 1 ≤ (m.k:ℝ) := by exact_mod_cast (by decide : 1 ≤ 2).trans m.k2
  have he := m.record_density C
  rw [planeSet_card,div_le_iff₀ m.record.pos] at he
  calc
    _ ≤ (dens C * (#m.P:ℝ))^2 := pow_le_pow_left₀ (by positivity) he 2
    _ ≤ (m.k:ℝ) * (#m.P:ℝ)^2 * dens C ^ 2 := by
      rw [mul_pow,mul_comm (dens C ^ 2)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hs) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (m.threshold_decay hd) (sq_nonneg _)

lemma triples_control (hd : 0 < δ) (C : Finset m.Q) (hc : 2 ≤ #C) :
    (#(isoTriples (planeSet C)):ℝ) ≤ m.W₀ * dens C ^ (δ/4) * dens C ^ 2 := by
  have hu := m.record.extremal (planeSet C) (card_le_card ((planeSet_sub C).trans m.active.sub))
  have hp : 0 < dens C := div_pos (by exact_mod_cast (by omega : 0 < #C)) m.n_pos
  refine hu.trans ?_
  rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (m.record_power C (by push_cast; linarith)
    (by push_cast; linarith)) m.W₀_pos.le

theorem moment_bound (hd : 0 < δ) {M : ℝ} (hm : 4 ≤ M) (C : Finset m.Q) (hc : 2 ≤ #C) :
    m.full.moment C ≤ M * (dens C ^ (δ/4) + decay (Fintype.card m.Q) (δ/4)) *
      pairCell univ C := by
  let a := dens C ^ (δ/4) + decay (Fintype.card m.Q) (δ/4)
  have ha : 0 ≤ a := add_nonneg (Real.rpow_nonneg (dens_nonneg _) _)
    (decay_pos m.Npos _).le
  have hh : 1/2 * dens C ^ 2 ≤ pairCell univ C := by
    simpa only [cellProb,univ_inter,card_univ,dens] using (uniform_pair_comparison C hc).1
  have hw := m.W_pos
  apply le_of_mul_le_mul_left _ hw
  refine (m.full_moment C).trans ?_
  calc
    _ ≤ m.W₀ * a * dens C ^ 2 := by
      unfold a
      rw [mul_add,add_mul]
      exact add_le_add (m.triples_control hd C hc) (m.card_squared hd C)
    _ ≤ 2 * m.W * a * dens C ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m.W₀_le ha) (sq_nonneg _)
    _ = m.W * (4 * a * (1/2 * dens C ^ 2)) := by ring
    _ ≤ m.W * (M * a * pairCell univ C) := by
      gcongr

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/Assembly.lean
section

open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical

namespace Model
variable {δ b : ℝ} (m : Model δ b)

/-- All constants are uniform in the configuration. -/
lemma regular (hd : 0 < δ) (hd' : δ < 1) (hb : 0 < b) {M : ℝ}
    (hm : 32 ≤ M) (hm' : 24/b ≤ M) : m.axisLaw.Regular (δ/4) M := by
  refine ⟨m.N2,by positivity,by linarith,by linarith,
    fun i => (m.axis_large hd i).1, fun i => (m.axis_large hd i).2,?_,?_,?_⟩
  · intro x
    have hu : m.W₀ ≤ 4 * m.R := by linarith [m.R_pos,m.original_bound]
    exact (m.marginal_bound hb m.axis_counts (retain_sub m.active.sub _) hu x).trans
      (mul_le_mul_of_nonneg_right hm' (prob_pos _ _))
  · intro C
    exact (m.axis_square hd hd' C).trans (mul_le_mul_of_nonneg_right hm
      (Real.rpow_nonneg (dens_nonneg _) _))
  · intro C hc
    have hu (C D : Finset m.Q) : 0 ≤ box m.axisLaw.joint C D :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => m.axisLaw.joint_nn x y
    exact (m.axis_cut hd C hc).trans
      (mul_le_mul_of_nonneg_right hm (add_nonneg (hu ..) (hu ..)))

lemma control (hd : 0 < δ) (hb : 0 < b) {M : ℝ}
    (hm : 32 ≤ M) (hm' : 24/b ≤ M) : m.full.Control (δ/4) M := by
  refine ⟨m.N2,by linarith,by positivity,?_,m.moment_bound hd (by linarith)⟩
  intro x
  have hu : m.W₀ ≤ 4 * m.W := by linarith [m.W_pos,m.W₀_le]
  exact (m.marginal_bound hb m.full_counts m.all_sub hu x).trans
    (mul_le_mul_of_nonneg_right hm' (prob_pos _ _))

theorem build_frame (hd : 0 < δ) (hd' : δ < 1) (hb : 0 < b)
    (hf : m.Filled) {M : ℝ} (hm : 32 ≤ M) (hm' : 24/b ≤ M) :
    m.Frame m.sample m.full (δ/4) M := by
  have hu : m.Admissible m.axisLaw m.full (δ/4) M :=
    ⟨m.regular hd hd' hb hm hm',m.control hd hb hm hm',m.dominated,m.full_radial⟩
  refine ⟨hu,m.normalized,fun j => m.k2.trans (orbit_large j),fun j =>
    (m.k_large hd).trans (Nat.cast_le.mpr (orbit_large j)),?_,?_,m.circle_radii m.k2⟩
  · intro x
    exact (m.marginal_bound hb m.sample_counts ((filter_subset _ _).trans m.all_sub)
      m.rich_lower x).trans (mul_le_mul_of_nonneg_right hm' (prob_pos _ _))
  · exact (m.loss_bound hd hf).trans (mul_le_mul_of_nonneg_right (by linarith)
      (decay_pos m.Npos _).le)

end Model

end
end Erdos1087

end

-- Adapted from Erdos1087/Solution.lean
section

/-! The same bound on the surviving population applies to every filled
model for fixed δ and b. A record sequence would violate it. -/
open Filter Finset Asymptotics
namespace Erdos1087

theorem no_large_models : NoLargeModels := by
  intro δ b hd hd' hb h
  let M := 32 + 24/b
  have hm : 32 ≤ M := le_add_of_nonneg_right (by positivity)
  have hm' : 24/b ≤ M := le_add_of_nonneg_left (by norm_num)
  obtain ⟨N,hN⟩ := frame_bound (d:=δ/4) (M:=M) δ b (by positivity)
    (by linarith) (by linarith)
  obtain ⟨m₀,h₀⟩ := h (2*N)
  obtain ⟨m,he,hf⟩ := m₀.fill
  let X : Data δ b (δ/4) M := {
    m := m, U := pins m.Q m.k, J := pins m.Q 2, fu := inferInstance, fj := inferInstance,
    G := m.sample, S := m.full, frame := m.build_frame hd hd' hb hf hm hm' }
  have hu : Fintype.card m.Q ≤ N := hN X
  rw [Fintype.card_coe] at hu
  have hs := m.active.sites
  omega

end Erdos1087

end

open Erdos1087 Filter Asymptotics

private theorem integer_moments
    (growth : ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)) :
    ∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
      (f n) ^ m ≤ C * n ^ (3 * m + 1) := by
  intro m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨c, hc⟩ := isBigO_iff.mp (growth (1 / (m : ℝ)) (by positivity))
  obtain ⟨C, hC⟩ := exists_nat_ge (c ^ m)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ⟨C + 1, N, Nat.succ_pos _, ?_⟩
  intro n hn
  have h := hN n hn
  change ‖(f n : ℝ)‖ ≤ c * ‖(n : ℝ) ^ (3 + 1 / (m : ℝ))‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at h
  have he : (3 + 1 / (m : ℝ)) * m = ↑(3 * m + 1 : ℕ) := by
    push_cast
    field_simp
  have bound : (f n : ℝ) ^ m ≤ ((C + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 * m + 1) := by
    refine (pow_le_pow_left₀ (by positivity) h m).trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), he, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (hC.trans (by norm_num)) (by positivity)
  exact_mod_cast bound

private theorem hR1_H2_R1_H2 : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H2 :=
  integer_moments (erdos_1087_of_noLargeModels no_large_models)

theorem OMA.solution : type_of% @Erdos1087.erdos_1087 :=
  OMA.R_Erdos1087_erdos_1087_R1.main
    hR1_H1
    (OMA.R_Erdos1087_erdos_1087_R1_H2_R1.main hR1_H2_R1_H1 hR1_H2_R1_H2)
