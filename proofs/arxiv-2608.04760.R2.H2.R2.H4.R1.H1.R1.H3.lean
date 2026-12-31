import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1
import Mathlib
section
namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1
open OMA.S_arxiv_2608_04760
def H1:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a
 ≠ l ∧ 2 * A.card ≤ a + 4) → (∀ (B:Finset ℕ) (m:ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B → (∀ b ∈
 B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) → (∀ (A:Finset ℕ) (l:ℕ), 7
 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤
 (restrictedSumset A).card) → (∀ (A:Finset ℕ) (l:ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 *
 A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A:Finset ℕ) (l
:ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤
 (restrictedSumset A).card ∨ (A.card = 7 ∧ ∃ p q:ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧ A = {0, p, q, p + q, 2 * p + q, p + 2 *
 q, 2 * p + 2 * q})) → (∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (∀ a ∈ A, a
 ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∧
 ((restrictedSumset A).card = 3 * A.card - 7 → (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪
 (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨ (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 =
 0) ∪ (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) → ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) → ¬
 (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) → (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card
 + z ≤ l + 8) → ¬ (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 * A.card + y ≤ z + 8) → 3 * A.card - 7 ≤
 (restrictedSumset A).card
def H2:Prop :=
 (∀ (B:Finset ℕ) (m:ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 → (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 *
 (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 → B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → 3 *
 B.card - 5 ≤ (restrictedSumset B).card)
def H3:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a
 ≠ l ∧ 2 * A.card ≤ a + 4) → (∀ (B:Finset ℕ) (m:ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B → (∀ b ∈
 B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) → (∀ (A:Finset ℕ) (l:ℕ), 7
 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3
 * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A,
 a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨ (A.card = 7 ∧ ∃ p q:ℕ, 0 < p ∧
 p < q ∧ p.Coprime q ∧ A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) → (∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card →
 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤
 l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∧ ((restrictedSumset A).card = 3 * A.card - 7 → (A.card % 3 = 0 ∧ A =
 (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪ (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨ (A.card % 3 = 1 ∧ A
 = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪ (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) → ¬ (∀ a ∈ A, ∀ b
 ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) → ¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) → (∃ x ∈ A, ∃ y
 ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card + z ≤ l + 8) → (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 *
 A.card + y ≤ z + 8) → (∀ (B:Finset ℕ) (m:ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 → (∀ x ∈ B, x
 ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 → B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠
 {0,1,3,5,6,8} → 3 * B.card - 5 ≤ (restrictedSumset B).card) → 3 * A.card - 7 ≤ (restrictedSumset A).card
theorem main:H1 → H2 → H3 → OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1.H3:=by
 intro hshort hp16 hlong A l hk h0 hl hu hg hd hs hBF hc hG hBC hF hn1 hn2 h3
 by_cases h:∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 * A.card + y ≤ z + 8
 · exact hlong A l hk h0 hl hu hg hd hs hBF hG hBC hF hn1 hn2 h3 h hp16
 · exact hshort A l hk h0 hl hu hg hd hs hBF hc hG hBC hF hn1 hn2 h3 h
end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1
end
section
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A:Finset ℕ):Finset ℕ :=
 ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471
namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset
abbrev R (A:Finset ℕ):Finset ℕ:=restrictedSumset A
def mem_R {A:Finset ℕ} {s:ℕ}:s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s:=by
 simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
 constructor
 · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
 · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
def R_mono {A B:Finset ℕ} (h:A ⊆ B):R A ⊆ R B:=by
 intro s hs
 obtain ⟨a, ha, b, hb, hab, rfl⟩:=mem_R.1 hs
 exact mem_R.2 ⟨a, h ha, b, h hb, hab, rfl⟩
def SecondMaxLt (A:Finset ℕ) (l t:ℕ):Prop:=∀ a ∈ A, a ≠ l → a < t
def LocallyDense (A:Finset ℕ):Prop :=
 ∀ i, 1 ≤ i → i + 2 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card
def R_add_const (A:Finset ℕ) (c:ℕ) :
   R (A.image (· + c)) = (R A).image (· + 2 * c):=by
 ext s
 simp only [mem_R, mem_image]
 constructor
 · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
   refine ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by ring⟩
 · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
   exact ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, by omega, by ring⟩
def R_reflect (A:Finset ℕ) (l:ℕ) (hA:∀ a ∈ A, a ≤ l) :
   R (A.image (l - ·)) = (R A).image (2 * l - ·):=by
 ext s
 simp only [mem_R, mem_image]
 constructor
 · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
   have:=hA a ha; have:=hA b hb
   exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
 · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
   have:=hA a ha; have:=hA b hb
   exact ⟨l - a, ⟨a, ha, rfl⟩, l - b, ⟨b, hb, rfl⟩, by omega, by omega⟩
def card_R_reflect (A:Finset ℕ) (l:ℕ) (hA:∀ a ∈ A, a ≤ l) :
   (R (A.image (l - ·))).card = (R A).card:=by
 rw [R_reflect A l hA]
 apply card_image_of_injOn
 intro x hx y hy hxy
 obtain ⟨a, ha, b, hb, -, rfl⟩:=mem_R.1 hx
 obtain ⟨c, hc, d, hd, -, rfl⟩:=mem_R.1 hy
 have:=hA a ha; have:=hA b hb; have:=hA c hc; have:=hA d hd
 simp only at hxy
 omega
def card_R_insert_max (A:Finset ℕ) (m:ℕ) (hm:∀ a ∈ A, a < m) (h:2 ≤ A.card) :
   (R A).card + 2 ≤ (R (insert m A)).card:=by
 classical
 have hne:A.Nonempty:=card_pos.1 (by omega)
 set x:=A.max' hne with hx
 have hxA:x ∈ A:=max'_mem A hne
 have hne':(A.erase x).Nonempty:=by
   rw [← card_pos, card_erase_of_mem hxA]; omega
 set y:=(A.erase x).max' hne' with hy
 have hyA':y ∈ A.erase x:=max'_mem _ hne'
 have hyA:y ∈ A:=mem_of_mem_erase hyA'
 have hyx:y < x:=by
   have h1:y ≤ x:=le_max' A y hyA
   have h2:y ≠ x:=ne_of_mem_erase hyA'
   omega
 have hold:∀ s ∈ R A, s ≤ x + y:=by
   intro s hs
   obtain ⟨a, ha, b, hb, hab, rfl⟩:=mem_R.1 hs
   have hax:a ≤ x:=le_max' A a ha
   have hbx:b ≤ x:=le_max' A b hb
   rcases lt_or_eq_of_le hax with hax' | hax'
   · have hay:a ≤ y:=le_max' _ a (mem_erase.2 ⟨by omega, ha⟩)
     omega
   · have hby:b ≤ y:=le_max' _ b (mem_erase.2 ⟨by omega, hb⟩)
     omega
 have hsub:R A ∪ {m + y, m + x} ⊆ R (insert m A):=by
   intro s hs
   rcases mem_union.1 hs with hs | hs
   · exact R_mono (subset_insert m A) hs
   · simp only [mem_insert, mem_singleton] at hs
     rcases hs with rfl | rfl
     · exact mem_R.2 ⟨m, mem_insert_self m A, y, mem_insert_of_mem hyA, by have:=hm y hyA; omega, rfl⟩
     · exact mem_R.2 ⟨m, mem_insert_self m A, x, mem_insert_of_mem hxA, by have:=hm x hxA; omega, rfl⟩
 have hdisj:Disjoint (R A) {m + y, m + x}:=by
   rw [disjoint_left]
   intro s hs hs'
   have:=hold s hs
   have hmx:=hm x hxA
   simp only [mem_insert, mem_singleton] at hs'
   rcases hs' with rfl | rfl <;> omega
 have hpair:({m + y, m + x}:Finset ℕ).card = 2:=by
   rw [card_pair]; omega
 calc (R A).card + 2 = (R A ∪ {m + y, m + x}).card:=by
       rw [card_union_of_disjoint hdisj, hpair]
   _ ≤ _:=card_le_card hsub
def card_R_ge (A:Finset ℕ) (h:2 ≤ A.card):2 * A.card - 3 ≤ (R A).card:=by
 classical
 induction hn:A.card generalizing A with
 | zero => omega
 | succ n ih =>
   rcases Nat.lt_or_ge n 2 with hn2 | hn2
   ·
     have h2:A.card = 2:=by omega
     obtain ⟨a, b, hab, rfl⟩:=card_eq_two.1 h2
     have:a + b ∈ R {a, b}:=mem_R.2 ⟨a, by simp, b, by simp, hab, rfl⟩
     have:=card_pos.2 ⟨_, this⟩
     omega
   · have hne:A.Nonempty:=card_pos.1 (by omega)
     set m:=A.max' hne
     have hmA:m ∈ A:=max'_mem A hne
     have hcard:(A.erase m).card = n:=by rw [card_erase_of_mem hmA]; omega
     have hlt:∀ a ∈ A.erase m, a < m:=fun a ha =>
       lt_of_le_of_ne (le_max' A a (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
     have h1:=ih (A.erase m) (by omega) hcard
     have h2:=card_R_insert_max (A.erase m) m hlt (by omega)
     rw [insert_erase hmA] at h2
     omega
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
def Top2 (A:Finset ℕ):Prop :=
 2 * A.card - 4 ∈ A ∧ 2 * A.card - 3 ∈ A ∧ ∀ a ∈ A, a ≤ 2 * A.card - 3
def Top7 (A:Finset ℕ) (l:ℕ):Prop :=
 2 * A.card - 6 ∈ A ∧ 2 * A.card - 5 ∈ A ∧ l ∈ A ∧
   (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) ∧ (∀ a ∈ A, a ≤ l) ∧
   ∀ a ∈ A, 2 * A.card - 5 < a → a = l
def A12 (A:Finset ℕ) (a₁ a₂:ℕ):Prop :=
 0 < a₁ ∧ a₁ < a₂ ∧ a₁ ∈ A ∧ a₂ ∈ A ∧ (∀ a ∈ A, a ≠ 0 → a₁ ≤ a) ∧
   ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a₂ ≤ a
def GenA2 (A:Finset ℕ) (a₁ α:ℕ):Prop :=
 ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → α ≤ a ∧ a - α ∈ R A
def GenA3 (A:Finset ℕ) (a₁ a₂ α:ℕ):Prop :=
 ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → α ≤ a ∧ a - α ∈ R A
def GenI (A:Finset ℕ) (a₁ a₂:ℕ):Prop :=
 ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → a ∈ R (A.erase 0)
def S2:Finset (Finset ℕ) :=
 {{0, 1, 2, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 11, 12, 13},
  {0, 3, 4, 7, 8, 9, 12, 13}, {0, 1, 2, 6, 7, 8, 9, 14, 15}, {0, 1, 6, 7, 8, 9, 13, 14, 15},
  {0, 3, 4, 7, 8, 10, 11, 14, 15}, {0, 1, 2, 7, 8, 9, 10, 15, 16, 17},
  {0, 1, 5, 6, 7, 10, 11, 12, 16, 17}, {0, 1, 5, 6, 9, 10, 11, 14, 15},
  {0, 1, 4, 5, 6, 9, 10, 14, 15}, {0, 4, 5, 6, 9, 10, 11, 14, 15}}
def S7a:Finset (Finset ℕ) :=
 {{0, 2, 3, 5, 8, 10, 11, 13}, {0, 3, 5, 6, 8, 10, 11, 13}, {0, 2, 5, 7, 9, 10, 12, 14, 15, 17},
  {0, 2, 5, 7, 8, 10, 12, 13, 15}, {0, 3, 5, 7, 8, 10, 12, 13, 15}}
def S7b:Finset (Finset ℕ) :=
 {{0, 1, 5, 6, 7, 10, 11, 12}, {0, 1, 5, 6, 7, 8, 12, 13, 14}, {0, 1, 6, 7, 8, 9, 13, 14, 15, 16}}
def InvT2:Prop :=
 ∀ A:Finset ℕ, 8 ≤ A.card → 0 ∈ A → Top2 A → (R A).card = 3 * A.card - 7 →
   (∃ m, 1 ≤ m ∧ m + 3 ≤ A.card ∧ A = range (m + 1) ∪ Icc (m + A.card - 1) (2 * A.card - 3)) ∨
   (A.card % 3 = 2 ∧ A = (range (2 * A.card - 3)).filter (fun x => x % 3 = 0) ∪
       (Icc (A.card - 1) (2 * A.card - 3)).filter (fun x => x % 3 = (A.card - 1) % 3)) ∨
   (A.card % 2 = 0 ∧ A = (range (2 * A.card - 3)).filter (fun x => x % 4 = 0) ∪
       (range (2 * A.card - 2)).filter (fun x => x % 4 = 1)) ∨
   (A.card % 3 = 0 ∧ A = (range (2 * A.card - 2)).filter (fun x => x % 3 = 0) ∪
       (Icc (A.card - 1) (2 * A.card - 4)).filter (fun x => x % 3 = (A.card - 1) % 3)) ∨
   A ∈ S2
def InvT7a:Prop :=
 ∀ A:Finset ℕ, 8 ≤ A.card → 0 ∈ A → Top7 A (2 * A.card - 3) →
   (R A).card = 3 * A.card - 7 →
   A = (range (2 * A.card - 5)).filter (fun x => x % 2 = 0) ∪ {2 * A.card - 5, 2 * A.card - 3} ∨
   (A.card % 3 = 1 ∧ A = (range (2 * A.card - 4)).filter (fun x => x % 3 = 0) ∪
       (Icc (A.card - 2) (2 * A.card - 3)).filter (fun x => x % 3 = (A.card - 2) % 3)) ∨
   (A.card % 3 = 0 ∧ A = (range (2 * A.card - 2)).filter (fun x => x % 3 = 0) ∪
       (Icc (A.card - 2) (2 * A.card - 5)).filter (fun x => x % 3 = (A.card - 2) % 3)) ∨
   A ∈ S7a
def InvT7b:Prop :=
 ∀ A:Finset ℕ, 8 ≤ A.card → 0 ∈ A → Top7 A (2 * A.card - 4) →
   (R A).card = 3 * A.card - 7 →
   (∃ b, 1 ≤ b ∧ b + 4 ≤ A.card ∧ A = range (b + 1) ∪ Icc (b + A.card - 2) (2 * A.card - 4)) ∨
   A ∈ S7b
def P2:Prop:=∀ (A:Finset ℕ) (a₁ a₂ α:ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → A12 A a₁ a₂ →
 0 < α → GenA2 A a₁ α → 3 * A.card - 6 ≤ (R A).card
def P2_1:Prop:=∀ (A:Finset ℕ) (a₁ a₂ α:ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → A12 A a₁ a₂ →
 a₂ = 2 * a₁ → 0 < α → a₂ ≠ a₁ + α → GenA3 A a₁ a₂ α →
 3 * A.card - 7 ≤ (R A).card ∧
   ((R A).card = 3 * A.card - 7 → A = {0, 1, 2, 6, 7, 8, 12, 13} ∧ α = 5)
def P7:Prop:=∀ (A:Finset ℕ) (l a₁ a₂ α:ℕ), 3 ≤ A.card → 0 ∈ A → Top7 A l →
 A12 A a₁ a₂ → a₂ = 2 * a₁ → 0 < α → a₂ ≠ a₁ + α → GenA3 A a₁ a₂ α →
 3 * A.card - 7 ≤ (R A).card ∧
   ((R A).card = 3 * A.card - 7 →
     (A = {0, 2, 4, 5, 7} ∧ (α = 1 ∨ α = 3)) ∨ (A = {0, 1, 2, 6, 7, 8} ∧ α = 5))
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def Normal (A:Finset ℕ) (l:ℕ):Prop :=
 0 ∈ A ∧ l ∈ A ∧ (∀ a ∈ A, a ≤ l) ∧ A.gcd id = 1
def LD (A:Finset ℕ) (l:ℕ):Prop :=
 (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) ∧ 2 * A.card ≤ l + 2
def HMax (A:Finset ℕ) (l:ℕ):Prop :=
 ∀ a ∈ A, 3 ≤ (A.filter (a < ·)).card → l + a ∈ R (A.erase l)
def E:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → Normal A l → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
   3 * A.card - 7 ≤ (R A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}
def G:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 7 < A.card → Normal A l → 2 * A.card ≤ l + 2 →
   (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (R A).card
def BF (K:ℕ):Prop :=
 ∀ (B:Finset ℕ) (m:ℕ), 3 ≤ B.card → B.card < K → B.card ≠ 7 → Normal B m →
   2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (R B).card
def F:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → Normal A l → LD A l →
   3 * A.card - 7 ≤ (R A).card ∧
   ((R A).card = 3 * A.card - 7 →
     (A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (· % 3 = 0) ∪
       (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
     (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (· % 3 = 0) ∪
       (Icc 1 (A.card - 3)).filter (· % 3 = 1)))
def P4:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → Normal A l → LD A l → HMax A l →
   3 * A.card - 6 ≤ (R A).card
def L4:Prop :=
 ∀ (A:Finset ℕ) (c:ℕ), 9 ≤ A.card → 0 ∈ A → Top2 A → (R A).card = 3 * A.card - 6 →
   c ∈ A → (A.filter (c < ·)).card = 2 → c + 7 ≤ 2 * A.card → c - 1 ∉ A → c - 2 ∉ A →
   c - 1 ∉ R A
def L3:Prop :=
 ∀ (A:Finset ℕ) (a₁ a₂ α d:ℕ), 9 ≤ A.card → 0 ∈ A → Top2 A → 2 * A.card - 7 ∈ A →
   2 * A.card - 6 ∉ A → 2 * A.card - 5 ∉ A → (R A).card = 3 * A.card - 6 →
   2 * A.card - 8 ∉ R A → A12 A a₁ a₂ → 0 < α → GenA2 A a₁ α →
   d ∈ A → (A.filter (d < ·)).card = 3 → d + 2 * A.card ∉ R A
def L5:Prop :=
 ∀ (A:Finset ℕ) (a₁ a₂ d:ℕ), 9 ≤ A.card → 0 ∈ A → Top2 A → 2 * A.card - 7 ∈ A →
   2 * A.card - 6 ∉ A → 2 * A.card - 5 ∉ A → (R A).card = 3 * A.card - 6 →
   2 * A.card - 8 ∉ R A → A12 A a₁ a₂ → a₂ = 2 * a₁ →
   d ∈ A → (A.filter (d < ·)).card = 3 → d + 2 * A.card ∉ R A
def P1:Prop :=
 ∀ (A:Finset ℕ) (a₁ a₂ α n:ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → (R A).card = 3 * A.card - 6 →
   2 * A.card ≤ n → A12 A a₁ a₂ → 0 < α → GenA2 A a₁ α →
   3 * A.card - 3 ≤ (R (insert n A)).card
def P6:Prop :=
 ∀ (A:Finset ℕ) (a₁ a₂ n:ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → (R A).card = 3 * A.card - 6 →
   2 * A.card ≤ n → A12 A a₁ a₂ → a₂ = 2 * a₁ →
   3 * A.card - 3 ≤ (R (insert n A)).card
def P12:Prop :=
 G → ∀ (A:Finset ℕ) (l a₁ a₂:ℕ), 8 ≤ A.card → Normal A l → A12 A a₁ a₂ →
   (2 * A.card ≤ l + 2 → l + 4 < 2 * A.card + a₁ → 3 * A.card - 7 ≤ (R A).card) ∧
   (2 ≤ ((A.erase 0).image (· - a₁)).gcd id ∨ 2 ≤ (A.erase l).gcd id →
     3 * A.card - 6 ≤ (R A).card)
def EngineCtx (A:Finset ℕ) (l a₁ a₂:ℕ):Prop :=
 10 ≤ A.card ∧ Normal A l ∧ 2 * A.card ≤ l + 2 ∧ (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) ∧
   A12 A a₁ a₂ ∧ GenI A a₁ a₂ ∧ HMax A l
def P10:Prop :=
 ∀ (A:Finset ℕ) (l a₁ a₂ a₃ a₄:ℕ), EngineCtx A l a₁ a₂ → BF A.card →
   a₃ ∈ A → (A.filter (· < a₃)).card = 3 → a₄ ∈ A → (A.filter (· < a₄)).card = 4 →
   2 * A.card + a₁ ≤ l + 4 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card + a₁ ≤ a + 6) →
   2 * A.card + a₂ ≤ l + 6 → (∀ a ∈ A, a ≠ l → a + 8 < 2 * A.card + a₂) →
   a₄ = a₁ + a₃ → a₁ + a₃ + a₁ ≠ a₃ + a₂ →
   (∀ x ∈ A, 5 ≤ (A.filter (· < x)).card →
     ∃ u ∈ A, ∃ v ∈ A, a₁ < u ∧ u < v ∧ v < x ∧ x + a₁ = u + v) →
   3 * A.card - 7 ≤ (R A).card
def FactA:Prop :=
 ∀ (A:Finset ℕ) (l a₂:ℕ), EngineCtx A l 1 a₂ → BF A.card → 2 * A.card + 1 ≤ l + 4 →
   ((A.erase 0).image (· - 1)).gcd id = 1 → (A.erase l).gcd id = 1 → a₂ < 4 →
   3 * A.card - 7 ≤ (R A).card
def BC:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → A.card ≤ 9 → Normal A l → 2 * A.card ≤ l + 2 →
   3 * A.card - 7 ≤ (R A).card ∨
     (A.card = 7 ∧ ∃ p q:ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
       A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})
def P6_30:Prop :=
 ∀ (A:Finset ℕ) (l a₁ a₂ a₃ a₄:ℕ), 6 ≤ A.card → Normal A l → A12 A a₁ a₂ →
   a₃ ∈ A → (A.filter (· < a₃)).card = 3 → a₄ ∈ A → (A.filter (· < a₄)).card = 4 →
   (2 ≤ a₁ ∨ a₁ = 1 ∧ 3 ≤ a₂) → a₄ = a₂ + a₃ → GenI A a₁ a₂ →
   3 * A.card - 7 ≤ (R A).card ∨
     4 ≤ (R ((A.erase 0).image (· - a₁)) \ R (((A.erase 0).erase a₁).image (· - a₁))).card
def Ctx6 (A:Finset ℕ) (l a₁ a₂ a₃ a₄:ℕ):Prop :=
 EngineCtx A l a₁ a₂ ∧ BF A.card ∧ a₃ ∈ A ∧ (A.filter (· < a₃)).card = 3 ∧ a₄ ∈ A ∧
   (A.filter (· < a₄)).card = 4 ∧ 2 * A.card + a₁ ≤ l + 4 ∧
   ((A.erase 0).image (· - a₁)).gcd id = 1 ∧ (A.erase l).gcd id = 1 ∧
   (∃ a ∈ A, a ≠ l ∧ 2 * A.card + a₁ ≤ a + 6) ∧ 2 * A.card + a₂ ≤ l + 6
def NF (A:Finset ℕ) (l a₁ a₂ a₃ a₄:ℕ):Prop :=
 (((A.erase 0).erase a₁).image (· - a₂)).gcd id = 1 ∧
   (R (((A.erase 0).erase a₁).image (· - a₂))).card = 3 * A.card - 13 ∧
   a₄ = a₁ + a₃ ∧ a₁ + a₃ + a₁ ≠ a₃ + a₂ ∧ (∃ a ∈ A, a ≠ l ∧ 2 * A.card + a₂ ≤ a + 8) ∧
   (∀ x ∈ A, 5 ≤ (A.filter (· < x)).card →
     ∃ u ∈ A, ∃ v ∈ A, a₁ < u ∧ u < v ∧ v < x ∧ x + a₁ = u + v)
def Claim2:Prop :=
 ∀ (A:Finset ℕ) (l a₁ a₂ a₃ a₄:ℕ), Ctx6 A l a₁ a₂ a₃ a₄ →
   3 * A.card - 7 ≤ (R A).card ∨ NF A l a₁ a₂ a₃ a₄
end OMA.FL.S2
namespace OMA.FL
open Finset
def foldAt (b x:ℕ):ℕ:=min x (b - x)
def foldAt_le_half {b x:ℕ} (hx:x ≤ b):foldAt b x ≤ b / 2:=by
 unfold foldAt
 rcases le_total x (b - x) with h | h
 · rw [min_eq_left h]
   omega
 · rw [min_eq_right h]
   omega
def foldAt_eq_or_sum {b x y:ℕ} (hx:x ≤ b) (hy:y ≤ b)
   (h:foldAt b x = foldAt b y):x = y ∨ x + y = b:=by
 unfold foldAt at h
 rcases le_total x (b - x) with h₁ | h₁ <;>
   rcases le_total y (b - y) with h₂ | h₂
 · rw [min_eq_left h₁, min_eq_left h₂] at h
   omega
 · rw [min_eq_left h₁, min_eq_right h₂] at h
   omega
 · rw [min_eq_right h₁, min_eq_left h₂] at h
   omega
 · rw [min_eq_right h₁, min_eq_right h₂] at h
   omega
def foldAt_injOn {A:Finset ℕ} {b:ℕ} (hb:b ∉ R A) :
   Set.InjOn (foldAt b) (↑(A.filter (· ≤ b)):Set ℕ):=by
 intro x hx y hy heq
 have hx':=mem_filter.mp (show x ∈ A.filter (· ≤ b) from hx)
 have hy':=mem_filter.mp (show y ∈ A.filter (· ≤ b) from hy)
 rcases foldAt_eq_or_sum hx'.2 hy'.2 heq with h | h
 · exact h
 · by_contra hne
   exact hb (mem_R.mpr ⟨x, hx'.1, y, hy'.1, hne, h⟩)
def card_le_half_of_missing {A:Finset ℕ} {b:ℕ} (hb:b ∉ R A) :
   (A.filter (· ≤ b)).card ≤ b / 2 + 1:=by
 have hsub:(A.filter (· ≤ b)).image (foldAt b) ⊆ range (b / 2 + 1):=by
   intro x hx
   obtain ⟨y, hy, rfl⟩:=mem_image.mp hx
   exact mem_range.mpr (by have:=foldAt_le_half (mem_filter.mp hy).2; omega)
 simpa [card_image_of_injOn (foldAt_injOn (A:=A) hb)] using card_le_card hsub
end OMA.FL
namespace OMA.FL.S2
open Finset
abbrev entry (A:Finset ℕ):Fin A.card ↪o ℕ:=A.orderEmbOfFin rfl
def entry_mem (A:Finset ℕ) (i:Fin A.card):entry A i∈A :=
 orderEmbOfFin_mem _ _ _
def exists_entry {A:Finset ℕ} {x:ℕ} (hx:x∈A):∃ i, entry A i=x:=by
 have h:x∈Set.range (entry A):=by rwa [range_orderEmbOfFin]
 exact h
def card_below_entry (A:Finset ℕ) (i:Fin A.card) :
   (A.filter (· < entry A i)).card=i.val:=by
 have heq:A.filter (· < entry A i)=(Iio i).map (entry A).toEmbedding:=by
   ext x
   simp only [mem_filter,mem_map,mem_Iio]
   constructor
   · rintro ⟨hx,he⟩
     obtain ⟨j,rfl⟩:=exists_entry hx
     exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
   · rintro ⟨j,hj,rfl⟩
     exact ⟨entry_mem A j,(entry A).strictMono hj⟩
 rw [heq,card_map,Fin.card_Iio]
def card_above_entry (A:Finset ℕ) (i:Fin A.card) :
   (A.filter (entry A i < ·)).card=A.card-(i.val+1):=by
 have heq:A.filter (entry A i < ·)=(Ioi i).map (entry A).toEmbedding:=by
   ext x
   simp only [mem_filter,mem_map,mem_Ioi]
   constructor
   · rintro ⟨hx,he⟩
     obtain ⟨j,rfl⟩:=exists_entry hx
     exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
   · rintro ⟨j,hj,rfl⟩
     exact ⟨entry_mem A j,(entry A).strictMono hj⟩
 rw [heq,card_map,Fin.card_Ioi]
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def atRank (A:Finset ℕ) (i:ℕ):ℕ :=
 if h:i<A.card then entry A ⟨i,h⟩ else 0
def atRank_eq {A:Finset ℕ} {i:ℕ} (hi:i<A.card) :
   atRank A i=entry A ⟨i,hi⟩:=dif_pos hi
def atRank_mem {A:Finset ℕ} {i:ℕ} (hi:i<A.card):atRank A i ∈ A:=by
 rw [atRank_eq hi]
 exact entry_mem _ _
def atRank_rank {A:Finset ℕ} {i:ℕ} (hi:i<A.card) :
   (A.filter (·<atRank A i)).card=i:=by
 rw [atRank_eq hi]
 exact card_below_entry A _
def atRank_above {A:Finset ℕ} {i:ℕ} (hi:i<A.card) :
   (A.filter (atRank A i<·)).card=A.card-(i+1):=by
 rw [atRank_eq hi]
 exact card_above_entry A _
structure ReflectedCut (A:Finset ℕ) where
 s:ℕ
 hs:2 ≤ s
 hi:s+1<A.card
 prev:atRank A (s-1)=2*s-2
 mid:atRank A s=2*s-1
 next:atRank A (s+1)=2*s ∨ atRank A (s+1)=2*s+1
def ReflectedCut.lo {A:Finset ℕ} (c:ReflectedCut A):ℕ:=2*c.s-2
def ReflectedCut.hiVal {A:Finset ℕ} (c:ReflectedCut A):ℕ:=atRank A (c.s+1)
def ReflectedCut.initialBlock {A:Finset ℕ} (c:ReflectedCut A):Finset ℕ:=A.filter (· ≤ c.hiVal)
def ReflectedCut.suffix {A:Finset ℕ} (c:ReflectedCut A):Finset ℕ:=A.filter (c.lo ≤ ·)
namespace ReflectedCut
variable {A:Finset ℕ} (c:ReflectedCut A)
def prefix_card:c.initialBlock.card=c.s+2:=by
 have hsplit:=card_filter_add_card_filter_not (s:=A) (c.hiVal<·)
 simp only [not_lt] at hsplit
 have h:=atRank_above (A:=A) c.hi
 change (A.filter (c.hiVal<·)).card=A.card-(c.s+1+1) at h
 change (A.filter (· ≤ c.hiVal)).card=_
 have hh:=c.hi
 omega
end ReflectedCut
end OMA.FL.S2
namespace OMA.FL
open Finset
def lowCount (A:Finset ℕ) (i:ℕ):ℕ:=(A.filter (· < 2 * i)).card
def lowCount_succ (A:Finset ℕ) (i:ℕ) :
   lowCount A (i + 1) = lowCount A i + (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card:=by
 unfold lowCount
 rw [← card_union_of_disjoint]
 · congr 1; ext a; simp only [mem_filter, mem_union]; by_cases hA:a ∈ A <;> simp [hA] <;> omega
 · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
def window_card_le (A:Finset ℕ) (i:ℕ) :
   (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card ≤ 2:=by
 calc _ ≤ ({2 * i, 2 * i + 1}:Finset ℕ).card:=by
       apply card_le_card; intro a ha; simp only [mem_filter] at ha
       simp only [mem_insert, mem_singleton]; omega
   _ ≤ 2:=card_le_two
def window_mem (A:Finset ℕ) (i:ℕ) (h:2 ≤ (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card) :
   2 * i ∈ A ∧ 2 * i + 1 ∈ A:=by
 have hsub:A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2) ⊆ {2 * i, 2 * i + 1}:=by
   intro a ha; simp only [mem_filter] at ha; simp only [mem_insert, mem_singleton]; omega
 have heq:=eq_of_subset_of_card_le hsub (by rw [card_pair (by omega)]; exact h)
 constructor
 · have:2 * i ∈ A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2):=by rw [heq]; simp
   exact (mem_filter.1 this).1
 · have:2 * i + 1 ∈ A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2):=by rw [heq]; simp
   exact (mem_filter.1 this).1
def window_pos (A:Finset ℕ) (i:ℕ) (h:1 ≤ (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card) :
   2 * i ∈ A ∨ 2 * i + 1 ∈ A:=by
 obtain ⟨a, ha⟩:=card_pos.1 h
 simp only [mem_filter] at ha
 rcases (show a = 2 * i ∨ a = 2 * i + 1 by omega) with rfl | rfl
 · exact Or.inl ha.1
 · exact Or.inr ha.1
def lowCount_mono (A:Finset ℕ) {i j:ℕ} (h:i ≤ j):lowCount A i ≤ lowCount A j:=by
 unfold lowCount; apply card_le_card; intro a ha; simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
def descent (A:Finset ℕ) (l:ℕ) (hl:l ∈ A) (hle:∀ a ∈ A, a ≤ l) (hk:3 ≤ A.card)
   (hsec:SecondMaxLt A l (2 * A.card - 4)) (hnd:¬ LocallyDense A) :
   ∃ t, 1 ≤ t ∧ t + 3 ≤ A.card ∧ 2 * t ∈ A ∧ 2 * t + 1 ∈ A ∧ lowCount A t = t ∧
     (t + 3 < A.card → (2 * t + 2 ∈ A ∨ 2 * t + 3 ∈ A)) ∧
     ((A.filter (2 * t ≤ ·)).card = A.card - t) ∧
     LocallyDense ((A.filter (2 * t ≤ ·)).image (· - 2 * t)):=by
 classical
 set k:=A.card with hkdef
 have hbadex:∃ i, 1 ≤ i ∧ i + 2 ≤ k ∧ lowCount A i ≤ i:=by
   unfold LocallyDense at hnd; push Not at hnd
   obtain ⟨i, h1, h2, h3⟩:=hnd; exact ⟨i, h1, h2, by unfold lowCount; omega⟩
 have hgood_top:k - 2 + 1 ≤ lowCount A (k - 2):=by
   unfold lowCount
   have hsub:A.erase l ⊆ A.filter (· < 2 * (k - 2)):=by
     intro a ha
     have:=hsec a (mem_of_mem_erase ha) (ne_of_mem_erase ha)
     exact mem_filter.2 ⟨mem_of_mem_erase ha, by omega⟩
   have:=card_le_card hsub; rw [card_erase_of_mem hl] at this; omega
 let bad:=(range (k - 1)).filter (fun i => 1 ≤ i ∧ lowCount A i ≤ i)
 have hbadne:bad.Nonempty:=by
   obtain ⟨i, h1, h2, h3⟩:=hbadex
   exact ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), h1, h3⟩⟩
 set t:=bad.max' hbadne with ht
 have htmem:t ∈ bad:=max'_mem bad hbadne
 simp only [bad, mem_filter, mem_range] at htmem
 obtain ⟨htk, ht1, htbad⟩:=htmem
 have hlast:∀ i, t < i → i + 2 ≤ k → i + 1 ≤ lowCount A i:=by
   intro i hti hik
   by_contra hc; push Not at hc
   have:i ∈ bad:=mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩
   have:=le_max' bad i this; omega
 have htk3:t + 3 ≤ k:=by
   by_contra hc
   have:t = k - 2:=by omega
   rw [this] at htbad; omega
 have hstep:=lowCount_succ A t
 have hgood1:=hlast (t + 1) (by omega) (by omega)
 have hw:=window_card_le A t
 have htt:lowCount A t = t:=by omega
 obtain ⟨h2t, h2t1⟩:=window_mem A t (by omega)
 refine ⟨t, ht1, htk3, h2t, h2t1, htt, ?_, ?_, ?_⟩
 · intro hlt
   have hgood2:=hlast (t + 2) (by omega) (by omega)
   have hstep2:=lowCount_succ A (t + 1)
   rw [show t + 1 + 1 = t + 2 from rfl] at hstep2
   have:=window_pos A (t + 1) (by omega)
   simpa [show 2 * (t + 1) = 2 * t + 2 by ring] using this
 ·
   have hsplit:(A.filter (· < 2 * t)).card + (A.filter (2 * t ≤ ·)).card = k:=by
     rw [← card_union_of_disjoint]
     · congr 1; ext a; simp only [mem_union, mem_filter]; by_cases hA:a ∈ A <;> simp [hA] <;> omega
     · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
   unfold lowCount at htt; omega
 ·
   intro i hi1 hi2
   have hinj:Set.InjOn (· - 2 * t) (A.filter (2 * t ≤ ·):Set ℕ):=by
     intro x hx y hy hxy; simp only [coe_filter, Set.mem_setOf_eq] at hx hy; simp only at hxy; omega
   have hcardS:((A.filter (2 * t ≤ ·)).image (· - 2 * t)).card = (A.filter (2 * t ≤ ·)).card :=
     card_image_of_injOn hinj
   have hsplit:(A.filter (· < 2 * t)).card + (A.filter (2 * t ≤ ·)).card = k:=by
     rw [← card_union_of_disjoint]
     · congr 1; ext a; simp only [mem_union, mem_filter]; by_cases hA:a ∈ A <;> simp [hA] <;> omega
     · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
   have hSk:(A.filter (2 * t ≤ ·)).card = k - t:=by unfold lowCount at htt; omega
   rw [hcardS, hSk] at hi2
   have heq:((A.filter (2 * t ≤ ·)).image (· - 2 * t)).filter (· < 2 * i) =
       ((A.filter (fun a => 2 * t ≤ a ∧ a < 2 * (t + i))).image (· - 2 * t)):=by
     ext x; simp only [mem_filter, mem_image]
     constructor
     · rintro ⟨⟨a, ⟨ha, hta⟩, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hta, by omega⟩, rfl⟩
     · rintro ⟨a, ⟨ha, hta, hat⟩, rfl⟩; exact ⟨⟨a, ⟨ha, hta⟩, rfl⟩, by omega⟩
   rw [heq, card_image_of_injOn]
   · have hgood:=hlast (t + i) (by omega) (by omega)
     have hdiff:lowCount A (t + i) = lowCount A t +
         (A.filter (fun a => 2 * t ≤ a ∧ a < 2 * (t + i))).card:=by
       unfold lowCount; rw [← card_union_of_disjoint]
       · congr 1; ext a; simp only [mem_union, mem_filter]; by_cases hA:a ∈ A <;> simp [hA] <;> omega
       · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
     omega
   · intro x hx y hy hxy; simp only [coe_filter, Set.mem_setOf_eq] at hx hy; simp only at hxy; omega
end OMA.FL
namespace OMA.FL
open Finset
def R_sub_const (S:Finset ℕ) (c:ℕ) (hS:∀ a ∈ S, c ≤ a) :
   R (S.image (· - c)) = (R S).image (· - 2 * c):=by
 ext s
 simp only [mem_R, mem_image]
 constructor
 · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
   have:=hS a ha; have:=hS b hb
   exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
 · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
   have:=hS a ha; have:=hS b hb
   exact ⟨a - c, ⟨a, ha, rfl⟩, b - c, ⟨b, hb, rfl⟩, by omega, by omega⟩
def card_R_sub_const (S:Finset ℕ) (c:ℕ) (hS:∀ a ∈ S, c ≤ a) :
   (R (S.image (· - c))).card = (R S).card:=by
 rw [R_sub_const S c hS]
 apply card_image_of_injOn
 intro x hx y hy hxy
 obtain ⟨a, ha, b, hb, -, rfl⟩:=mem_R.1 hx
 obtain ⟨d, hd, e, he, -, rfl⟩:=mem_R.1 hy
 have:=hS a ha; have:=hS b hb; have:=hS d hd; have:=hS e he
 simp only at hxy; omega
def prefix_card (A:Finset ℕ) (t x:ℕ) (hlow:lowCount A t = t) (h2t:2 * t ∈ A)
   (h2t1:2 * t + 1 ∈ A) (hx:x ∈ A) (hx2:2 * t + 2 ≤ x)
   (hgap:∀ a ∈ A, 2 * t + 1 < a → a < x → False) :
   (A.filter (· ≤ x)).card = t + 3:=by
 have hsplit:A.filter (· ≤ x) = A.filter (· < 2 * t) ∪ {2 * t, 2 * t + 1, x}:=by
   ext a
   simp only [mem_filter, mem_union, mem_insert, mem_singleton]
   constructor
   · rintro ⟨ha, hax⟩
     by_cases h1:a < 2 * t
     · exact Or.inl ⟨ha, h1⟩
     · right
       by_cases h2:a ≤ 2 * t + 1
       · omega
       · by_cases h3:a < x
         · exact (hgap a ha (by omega) h3).elim
         · omega
   · rintro (⟨ha, h1⟩ | rfl | rfl | rfl)
     · exact ⟨ha, by omega⟩
     · exact ⟨h2t, by omega⟩
     · exact ⟨h2t1, by omega⟩
     · exact ⟨hx, le_rfl⟩
 rw [hsplit, card_union_of_disjoint]
 · unfold lowCount at hlow
   rw [hlow, card_insert_of_notMem (by simp; omega), card_pair (by omega)]
 · rw [disjoint_left]; intro a ha hb
   simp only [mem_filter] at ha; simp only [mem_insert, mem_singleton] at hb; omega
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
def LD_of_LocallyDense {A:Finset ℕ} {l:ℕ} (h0:0 ∈ A) (hl:l ∈ A)
   (hle:∀ a ∈ A, a ≤ l) (hld:LocallyDense A) (hlarge:2 * A.card ≤ l + 2):LD A l:=by
 refine ⟨fun a ha ha0 hal => ?_, hlarge⟩
 have hal':a < l:=lt_of_le_of_ne (hle a ha) hal
 have hi1:1 ≤ (A.filter (· < a)).card :=
   card_pos.2 ⟨0, mem_filter.2 ⟨h0, Nat.pos_of_ne_zero ha0⟩⟩
 have hik:(A.filter (· < a)).card + 2 ≤ A.card:=by
   have hsub:A.filter (· < a) ⊆ (A.erase a).erase l:=by
     intro x hx
     simp only [mem_filter] at hx
     exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hx.1⟩⟩
   have h1:=card_le_card hsub
   rw [card_erase_of_mem (mem_erase.2 ⟨fun h => hal h.symm, hl⟩), card_erase_of_mem ha] at h1
   have:2 ≤ A.card:=by
     have:=card_le_card (show ({0, l}:Finset ℕ) ⊆ A by
       intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
     rw [card_pair (by omega)] at this; exact this
   omega
 by_contra hc
 push Not at hc
 have h:=hld _ hi1 hik
 have hsub:A.filter (· < 2 * (A.filter (· < a)).card) ⊆ A.filter (· < a):=by
   intro x hx
   simp only [mem_filter] at hx ⊢
   exact ⟨hx.1, by omega⟩
 have:=card_le_card hsub
 omega
def card_R_erase_zero_add_two {A:Finset ℕ} {a₁ a₂:ℕ} (h0:0 ∈ A) (h12:A12 A a₁ a₂) :
   (R (A.erase 0)).card + 2 ≤ (R A).card:=by
 obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩:=h12
 have hlow:∀ x ∈ R (A.erase 0), a₁ + a₂ ≤ x:=by
   intro x hx
   obtain ⟨u, hu, v, hv, huv, rfl⟩:=mem_R.1 hx
   have hu0:=ne_of_mem_erase hu; have hv0:=ne_of_mem_erase hv
   have hu':=mem_of_mem_erase hu; have hv':=mem_of_mem_erase hv
   have h1u:=hmin1 u hu' hu0; have h1v:=hmin1 v hv' hv0
   by_cases hua:u = a₁
   · have:=hmin2 v hv' hv0 (by omega); omega
   · have:=hmin2 u hu' hu0 hua; omega
 have hsub:insert a₁ (insert a₂ (R (A.erase 0))) ⊆ R A:=by
   intro x hx
   simp only [mem_insert] at hx
   rcases hx with rfl | rfl | hx
   · exact mem_R.2 ⟨0, h0, x, ha1, by omega, by omega⟩
   · exact mem_R.2 ⟨0, h0, x, ha2, by omega, by omega⟩
   · exact R_mono (erase_subset 0 A) hx
 have h1:a₂ ∉ R (A.erase 0):=fun h => by have:=hlow _ h; omega
 have h2:a₁ ∉ insert a₂ (R (A.erase 0)):=by
   simp only [mem_insert, not_or]; exact ⟨by omega, fun h => by have:=hlow _ h; omega⟩
 have:=card_le_card hsub
 rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at this
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def card_R_le_choose (M:Finset ℕ):(R M).card ≤ M.card.choose 2:=by
 classical
 have hsub:R M ⊆ (M.powersetCard 2).image (fun s => s.sum id):=by
   intro v hv
   obtain ⟨a, ha, b, hb, hab, rfl⟩:=mem_R.1 hv
   refine mem_image.2 ⟨{a, b}, mem_powersetCard.2 ⟨?_, card_pair hab⟩, by simp [sum_pair hab]⟩
   intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
 calc (R M).card ≤ ((M.powersetCard 2).image (fun s => s.sum id)).card:=card_le_card hsub
   _ ≤ (M.powersetCard 2).card:=card_image_le
   _ = M.card.choose 2:=card_powersetCard 2 M
def R_prefix_inter_suffix (A:Finset ℕ) {x y:ℕ} :
   R (A.filter (· ≤ x)) ∩ R (A.filter (y ≤ ·)) ⊆ R (A.filter (fun z => y ≤ z ∧ z ≤ x)):=by
 intro v hv
 obtain ⟨h1, h2⟩:=mem_inter.1 hv
 obtain ⟨p, hp, q, hq, hpq, hs⟩:=mem_R.1 h1
 obtain ⟨r, hr, s, hs', hrs, hs2⟩:=mem_R.1 h2
 simp only [mem_filter] at hp hq hr hs'
 by_cases hsx:s ≤ x ∧ r ≤ x
 · exact mem_R.2 ⟨r, mem_filter.2 ⟨hr.1, hr.2, hsx.2⟩, s, mem_filter.2 ⟨hs'.1, hs'.2, hsx.1⟩,
     hrs, hs2⟩
 · by_cases hpy:y ≤ p ∧ y ≤ q
   · exact mem_R.2 ⟨p, mem_filter.2 ⟨hp.1, hpy.1, hp.2⟩, q, mem_filter.2 ⟨hq.1, hpy.2, hq.2⟩,
       hpq, hs⟩
   · exfalso; omega
def card_R_glue (A:Finset ℕ) (x y:ℕ) :
   (R (A.filter (· ≤ x))).card + (R (A.filter (y ≤ ·))).card ≤
     (R A).card + (R (A.filter (fun z => y ≤ z ∧ z ≤ x))).card:=by
 have hU:R (A.filter (· ≤ x)) ∪ R (A.filter (y ≤ ·)) ⊆ R A :=
   union_subset (R_mono (filter_subset _ _)) (R_mono (filter_subset _ _))
 have h1:=card_le_card hU
 have h2:=card_union_add_card_inter (R (A.filter (· ≤ x))) (R (A.filter (y ≤ ·)))
 have h3:=card_le_card (R_prefix_inter_suffix A (x:=x) (y:=y))
 omega
def gcd_suffix_of_HMax {A:Finset ℕ} {l p:ℕ} (h0:0 ∈ A) (hl:l ∈ A)
   (hle:∀ a ∈ A, a ≤ l) (hg:A.gcd id = 1) (hmax:HMax A l) (hp:p ∈ A)
   (h3:3 ≤ (A.filter (p ≤ ·)).card) :
   ((A.filter (p ≤ ·)).image (· - p)).gcd id = 1:=by
 classical
 set d:=((A.filter (p ≤ ·)).image (· - p)).gcd id with hd
 have hcong:∀ z ∈ A, p ≤ z → z ≡ p [MOD d]:=by
   intro z hz hpz
   have:d ∣ z - p:=gcd_dvd (mem_image.2 ⟨z, mem_filter.2 ⟨hz, hpz⟩, rfl⟩)
   exact ((Nat.modEq_iff_dvd' hpz).2 this).symm
 by_contra hd1
 set N:=A.filter (fun z => ¬ z ≡ p [MOD d]) with hN
 have hNne:N.Nonempty:=by
   by_contra hne
   rw [not_nonempty_iff_eq_empty] at hne
   have hall:∀ z ∈ A, z ≡ p [MOD d]:=by
     intro z hz; by_contra h
     have:z ∈ N:=mem_filter.2 ⟨hz, h⟩
     rw [hne] at this; simp at this
   apply hd1
   apply Nat.dvd_one.1
   rw [← hg]
   apply Finset.dvd_gcd
   intro z hz
   exact Nat.modEq_zero_iff_dvd.1 ((hall z hz).trans (hall 0 h0).symm)
 set m:=N.max' hNne with hm
 have hmN:m ∈ N:=max'_mem N hNne
 have hmA:=(mem_filter.1 hmN).1
 have hmp:m < p:=by
   by_contra h; exact (mem_filter.1 hmN).2 (hcong m hmA (by omega))
 have habove:3 ≤ (A.filter (m < ·)).card:=by
   refine le_trans h3 (card_le_card ?_)
   intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
 obtain ⟨u, hu, v, hv, huv, hs⟩:=mem_R.1 (hmax m hmA habove)
 have hul:=ne_of_mem_erase hu; have hvl:=ne_of_mem_erase hv
 have hu':=mem_of_mem_erase hu; have hv':=mem_of_mem_erase hv
 have hul':=lt_of_le_of_ne (hle u hu') hul; have hvl':=lt_of_le_of_ne (hle v hv') hvl
 have hcongN:∀ z ∈ A, m < z → z ≡ p [MOD d]:=by
   intro z hz hmz
   by_contra h
   have:=le_max' N z (mem_filter.2 ⟨hz, h⟩)
   omega
 have hu1:=hcongN u hu' (by omega)
 have hv1:=hcongN v hv' (by omega)
 have hl1:=hcong l hl (hle p hp)
 have hsum:m + p ≡ p + p [MOD d]:=by
   have e1:m + l ≡ m + p [MOD d]:=Nat.ModEq.add_left m hl1
   have e2:u + v ≡ p + p [MOD d]:=Nat.ModEq.add hu1 hv1
   rw [show m + l = u + v by omega] at e1
   exact e1.symm.trans e2
 exact (mem_filter.1 hmN).2 (Nat.ModEq.add_right_cancel' p hsum)
def factA (hF:F) (hG:G) (hP12:P12) (hP630:P6_30):FactA:=by
 classical
 intro A l a₂ hctx hBF hlow hgB hgP ha24
 obtain ⟨hk10, ⟨h0, hl, hle, hgcd⟩, hlarge, ⟨s, hs, hsl, hs4⟩, h12, hgen, hmax⟩:=hctx
 have h12':=h12
 obtain ⟨-, ha12, h1A, ha2, hmin1, hmin2⟩:=h12
 set k:=A.card with hk
 have hpos:∀ z ∈ A, z ≠ 0 → z ≠ 1 → a₂ ≤ z:=fun z hz h0 h1 => hmin2 z hz h0 h1
 obtain ⟨a₃, ha3A, ha23, ha3min⟩:∃ a₃ ∈ A, a₂ < a₃ ∧ ∀ z ∈ A, a₂ < z → a₃ ≤ z:=by
   have hne3:(A.filter (a₂ < ·)).Nonempty:=⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
   obtain ⟨h1, h2⟩:=mem_filter.1 (min'_mem _ hne3)
   exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (a₂ < ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
 have hbelow3:∀ z ∈ A, z < a₃ → z = 0 ∨ z = 1 ∨ z = a₂:=by
   intro z hz hz3
   by_contra h; push Not at h
   have:=hpos z hz h.1 h.2.1
   have:=ha3min z hz (by omega); omega
 have ha3v:a₃ = a₂ + 1:=by
   obtain ⟨u, hu, v, hv, huv, hs⟩:=mem_R.1 (hgen a₃ ha3A (by omega) (by omega) (by omega))
   have hu0:=ne_of_mem_erase hu; have hv0:=ne_of_mem_erase hv
   rcases hbelow3 u (mem_of_mem_erase hu) (by omega) with h | h | h <;>
   rcases hbelow3 v (mem_of_mem_erase hv) (by omega) with h' | h' | h' <;> omega
 obtain ⟨a₄, ha4A, ha34, ha4min⟩:∃ a₄ ∈ A, a₃ < a₄ ∧ ∀ z ∈ A, a₃ < z → a₄ ≤ z:=by
   have hne4:(A.filter (a₃ < ·)).Nonempty:=⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
   obtain ⟨h1, h2⟩:=mem_filter.1 (min'_mem _ hne4)
   exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (a₃ < ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
 have hbelow4:∀ z ∈ A, z < a₄ → z = 0 ∨ z = 1 ∨ z = a₂ ∨ z = a₃:=by
   intro z hz hz4
   by_cases h:z < a₃
   · rcases hbelow3 z hz h with h | h | h <;> simp [h]
   · have:¬ a₃ < z:=fun h' => by have:=ha4min z hz h'; omega
     right; right; right; omega
 have ha4v:a₄ ≤ 7:=by
   obtain ⟨u, hu, v, hv, huv, hs⟩:=mem_R.1 (hgen a₄ ha4A (by omega) (by omega) (by omega))
   have hu0:=ne_of_mem_erase hu; have hv0:=ne_of_mem_erase hv
   rcases hbelow4 u (mem_of_mem_erase hu) (by omega) with h | h | h | h <;>
   rcases hbelow4 v (mem_of_mem_erase hv) (by omega) with h' | h' | h' | h' <;> omega
 have hgood:∀ j, 1 ≤ j → j ≤ 4 → j + 1 ≤ lowCount A j:=by
   intro j hj1 hj4
   unfold lowCount
   have key:∀ S:Finset ℕ, S ⊆ A → (∀ z ∈ S, z < 2 * j) → j + 1 ≤ S.card →
       j + 1 ≤ (A.filter (· < 2 * j)).card:=by
     intro S hSA hS hc
     exact le_trans hc (card_le_card (fun z hz => mem_filter.2 ⟨hSA hz, hS z hz⟩))
   have hsub:∀ S:Finset ℕ, S ⊆ {0, 1, a₂, a₃, a₄} → S ⊆ A:=by
     intro S hS z hz
     have:=hS hz; simp only [mem_insert, mem_singleton] at this
     rcases this with rfl | rfl | rfl | rfl | rfl
     · exact h0
     · exact h1A
     · exact ha2
     · exact ha3A
     · exact ha4A
   interval_cases j
   · refine key {0, 1} (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
       (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) (by simp)
   · refine key {0, 1, a₂} (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
       (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
     rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
   · refine key {0, 1, a₂, a₃}
       (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
       (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
     rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
       card_pair (by omega)]
   · refine key {0, 1, a₂, a₃, a₄}
       (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
       (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
     rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
       card_insert_of_notMem (by simp; omega), card_pair (by omega)]
 have hbadk:lowCount A (k - 2) ≤ k - 2:=by
   unfold lowCount
   have hsub:A.filter (· < 2 * (k - 2)) ⊆ (A.erase l).erase s:=by
     intro z hz; simp only [mem_filter] at hz
     exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hz.1⟩⟩
   have:=card_le_card hsub
   rw [card_erase_of_mem (mem_erase.2 ⟨hsl, hs⟩), card_erase_of_mem hl] at this
   omega
 have hex:∃ j, 1 ≤ j ∧ lowCount A j ≤ j:=⟨k - 2, by omega, hbadk⟩
 set t:=Nat.find hex with ht
 have htspec:1 ≤ t ∧ lowCount A t ≤ t:=Nat.find_spec hex
 have htmin:∀ j, 1 ≤ j → j < t → j + 1 ≤ lowCount A j:=by
   intro j hj hjt
   have:=Nat.find_min hex hjt
   push Not at this
   exact this hj
 have ht5:5 ≤ t:=by
   by_contra h
   have:=hgood t htspec.1 (by omega); omega
 have htk:t ≤ k - 2:=Nat.find_min' hex ⟨by omega, hbadk⟩
 have hlt:lowCount A t = t:=by
   have h1:=htmin (t - 1) (by omega) (by omega)
   have h2:=lowCount_mono A (show t - 1 ≤ t by omega)
   have:=htspec.2
   rw [show t - 1 + 1 = t by omega] at h1
   omega
 obtain ⟨x, hxA, hx2t, hxmin⟩:∃ x ∈ A, 2 * t ≤ x ∧ ∀ z ∈ A, 2 * t ≤ z → x ≤ z:=by
   have hne:(A.filter (2 * t ≤ ·)).Nonempty:=⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
   obtain ⟨h1, h2⟩:=mem_filter.1 (min'_mem _ hne)
   exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (2 * t ≤ ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
 set A1:=A.filter (· ≤ x) with hA1
 have hcut:∀ c, c ≤ x → A.filter (· < c) = A1.filter (· < c):=by
   intro c hc; ext z; simp only [hA1, mem_filter]
   constructor
   · rintro ⟨hz, h⟩; exact ⟨⟨hz, by omega⟩, h⟩
   · rintro ⟨⟨hz, -⟩, h⟩; exact ⟨hz, h⟩
 have hA1eq:A1 = A.filter (· < 2 * t) ∪ {x}:=by
   ext z; simp only [hA1, mem_filter, mem_union, mem_singleton]
   constructor
   · rintro ⟨hz, hzx⟩
     by_cases h:z < 2 * t
     · exact Or.inl ⟨hz, h⟩
     · right; have:=hxmin z hz (by omega); omega
   · rintro (⟨hz, h⟩ | rfl)
     · exact ⟨hz, by omega⟩
     · exact ⟨hxA, le_rfl⟩
 have hA1card:A1.card = t + 1:=by
   rw [hA1eq, card_union_of_disjoint (by
     rw [disjoint_singleton_right]; simp only [mem_filter, not_and, not_lt]; intro _; omega),
     card_singleton]
   have:=hlt; unfold lowCount at this; rw [this]
 have hLD1:LocallyDense A1:=by
   intro i hi1 hi2
   rw [hA1card] at hi2
   rw [← hcut (2 * i) (by omega)]
   exact htmin i hi1 (by omega)
 have h1A1:1 ∈ A1:=mem_filter.2 ⟨h1A, by omega⟩
 have h0A1:0 ∈ A1:=mem_filter.2 ⟨h0, by omega⟩
 have hxA1:x ∈ A1:=mem_filter.2 ⟨hxA, le_rfl⟩
 have hleA1:∀ z ∈ A1, z ≤ x:=fun z hz => (mem_filter.1 hz).2
 have hNA1:Normal A1 x:=⟨h0A1, hxA1, hleA1, Nat.dvd_one.1 (gcd_dvd h1A1)⟩
 have hFA1:=hF A1 x (by omega) hNA1
   (LD_of_LocallyDense h0A1 hxA1 hleA1 hLD1 (by rw [hA1card]; omega))
 rw [hA1card] at hFA1
 have hbase:=card_R_erase_zero_add_two h0 h12'
 have hmemA:∀ z, z ≤ x → (z ∈ A ↔ z ∈ A1) :=
   fun z hz => ⟨fun h => mem_filter.2 ⟨h, hz⟩, fun h => (mem_filter.1 h).1⟩
 by_cases heq:(R A1).card = 3 * (t + 1) - 7
 ·
   have hsh:=hFA1.2 heq
   have hfacts:2 ∉ A1 ∧ 5 ∉ A1 ∧ 3 ∈ A1 ∧ 4 ∈ A1 ∧ (6 ∈ A1 ∨ A1 = {0, 1, 3, 4, 7, 10}):=by
     rcases hsh with ⟨hmod, hA⟩ | ⟨hmod, hA⟩
     · by_cases ht8:8 ≤ t
       · refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> rw [hA] <;>
           simp only [mem_union, mem_filter, mem_range, mem_Icc, and_true, Nat.reduceMod] <;> omega
       · have ht5':t = 5:=by omega
         rw [hA, ht5']; decide
     · refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> rw [hA] <;>
         simp only [mem_union, mem_filter, mem_range, mem_Icc, and_true, Nat.reduceMod] <;> omega
   obtain ⟨h2n, h5n, h3m, h4m, h6⟩:=hfacts
   have h2nA:2 ∉ A:=fun h => h2n ((hmemA 2 (by omega)).1 h)
   have h5nA:5 ∉ A:=fun h => h5n ((hmemA 5 (by omega)).1 h)
   have ha2v:a₂ = 3:=by
     have:a₂ ≠ 2:=fun h => h2nA (h ▸ ha2)
     omega
   rcases h6 with h6 | hA1v
   · exfalso
     have h6A:6 ∈ A:=(hmemA 6 (by omega)).2 h6
     obtain ⟨u, hu, v, hv, huv, hs⟩:=mem_R.1 (hgen 6 h6A (by omega) (by omega) (by omega))
     have hu':=mem_of_mem_erase hu; have hv':=mem_of_mem_erase hv
     have hu0:=ne_of_mem_erase hu; have hv0:=ne_of_mem_erase hv
     have hu2:u ≠ 2:=fun h => h2nA (h ▸ hu')
     have hv2:v ≠ 2:=fun h => h2nA (h ▸ hv')
     have hu5:u ≠ 5:=fun h => h5nA (h ▸ hu')
     have hv5:v ≠ 5:=fun h => h5nA (h ▸ hv')
     omega
   · subst ha2v
     have h3A:3 ∈ A:=ha2
     have h4A:4 ∈ A:=(hmemA 4 (by omega)).2 (by rw [hA1v]; decide)
     have h7A:7 ∈ A:=(hmemA 7 (by omega)).2 (by rw [hA1v]; decide)
     have hr4:(A.filter (· < 4)).card = 3:=by rw [hcut 4 (by omega), hA1v]; decide
     have hr7:(A.filter (· < 7)).card = 4:=by rw [hcut 7 (by omega), hA1v]; decide
     rcases hP630 A l 1 3 4 7 (by omega) ⟨h0, hl, hle, hgcd⟩ h12' h4A hr4 h7A hr7
         (Or.inr ⟨rfl, le_rfl⟩) rfl hgen with hdone | h4
     · exact hdone
     · have hS1:∀ z ∈ A.erase 0, 1 ≤ z:=fun z hz => by
         have:=ne_of_mem_erase hz; omega
       set E:=(A.erase 0).erase 1 with hE
       have hEA:∀ z ∈ E, z ∈ A:=fun z hz => mem_of_mem_erase (mem_of_mem_erase hz)
       have hE3:∀ z ∈ E, 3 ≤ z:=by
         intro z hz
         exact hpos z (hEA z hz) (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)
       set B:=(A.erase 0).image (· - 1) with hB
       set B0:=E.image (· - 1) with hB0
       set C:=E.image (· - 3) with hC
       have hRB:(R B).card = (R (A.erase 0)).card:=card_R_sub_const _ 1 hS1
       have hRB0:(R B0).card = (R E).card :=
         card_R_sub_const _ 1 (fun z hz => by have:=hE3 z hz; omega)
       have hRC:(R C).card = (R E).card:=card_R_sub_const _ 3 hE3
       have hB0B:R B0 ⊆ R B:=R_mono (image_subset_image (erase_subset 1 _))
       have hsd:=card_sdiff_add_card_eq_card hB0B
       have hEcard:E.card = k - 2:=by
         rw [hE, card_erase_of_mem (mem_erase.2 ⟨by omega, h1A⟩), card_erase_of_mem h0]; omega
       have hCcard:C.card = k - 2:=by
         rw [hC, card_image_of_injOn (fun a ha b hb h => by
           have:=hE3 a ha; have:=hE3 b hb; omega), hEcard]
       have hlE:l ∈ E:=mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hl⟩⟩
       have h3E:3 ∈ E:=mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, h3A⟩⟩
       have hl0C:l - 3 ∈ C:=mem_image.2 ⟨l, hlE, rfl⟩
       by_cases hgC:C.gcd id = 1
       · have hNC:Normal C (l - 3):=⟨mem_image.2 ⟨3, h3E, rfl⟩, hl0C, fun c hc => by
           obtain ⟨z, hz, rfl⟩:=mem_image.1 hc; have:=hle z (hEA z hz); omega, hgC⟩
         have:=hBF C (l - 3) (by omega) (by omega) (by omega) hNC (by omega)
         omega
       · have hgC0:C.gcd id ≠ 0:=by
           intro h
           have:=(Finset.gcd_eq_zero_iff.1 h) (l - 3) hl0C
           simp only [id] at this; omega
         have hmemB:∀ b, b ∈ B ↔ b + 1 ∈ A:=by
           intro b
           constructor
           · intro hb
             obtain ⟨z, hz, rfl⟩:=mem_image.1 hb
             rw [Nat.sub_add_cancel (hS1 z hz)]; exact mem_of_mem_erase hz
           · intro hb
             exact mem_image.2 ⟨b + 1, mem_erase.2 ⟨by omega, hb⟩, by simp⟩
         have hBC:(B.erase 0).image (· - 2) = C:=by
           ext z
           rw [hC]
           simp only [mem_image, mem_erase]
           constructor
           · rintro ⟨b, ⟨hb0, hb⟩, rfl⟩
             have hbA:=(hmemB b).1 hb
             refine ⟨b + 1, mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hbA⟩⟩, by omega⟩
           · rintro ⟨a, ha, rfl⟩
             have:=hE3 a ha
             have hA1':a - 1 + 1 ∈ A:=by rw [Nat.sub_add_cancel (by omega)]; exact hEA a ha
             refine ⟨a - 1, ⟨by omega, (hmemB _).2 hA1'⟩, by omega⟩
         have hBcard:B.card = k - 1:=by
           rw [hB, card_image_of_injOn (fun a ha b hb h => by
             have:=hS1 a ha; have:=hS1 b hb; omega), card_erase_of_mem h0]
         have hA12B:A12 B 2 3:=by
           refine ⟨by omega, by omega, (hmemB 2).2 h3A, (hmemB 3).2 h4A, ?_, ?_⟩
           · intro b hb hb0
             have:=hpos (b + 1) ((hmemB b).1 hb) (by omega) (by omega); omega
           · intro b hb hb0 hb2
             have hbA:=(hmemB b).1 hb
             by_contra hlt
             rcases hbelow3 (b + 1) hbA (by omega) with h | h | h <;> omega
         have hNB:Normal B (l - 1):=⟨(hmemB 0).2 (by simpa using h1A),
           (hmemB _).2 (by rw [Nat.sub_add_cancel (by omega)]; exact hl),
           fun b hb => by have:=hle _ ((hmemB b).1 hb); omega, hgB⟩
         have:=(hP12 hG B (l - 1) 2 3 (by omega) hNB hA12B).2 (Or.inl (by rw [hBC]; omega))
         omega
 · have hR1:3 * (t + 1) - 6 ≤ (R A1).card:=by have:=hFA1.1; omega
   have hglue:∀ y n:ℕ, y ∈ A → y ≤ x →
       (A.filter (fun z => y ≤ z ∧ z ≤ x)).card ≤ n →
       3 ≤ (A.filter (y ≤ ·)).card → (A.filter (y ≤ ·)).card < k →
       (A.filter (y ≤ ·)).card ≠ 7 → 2 * (A.filter (y ≤ ·)).card ≤ l - y + 2 →
       (R A1).card + (3 * (A.filter (y ≤ ·)).card - 7) ≤ (R A).card + n.choose 2:=by
     intro y n hyA hyx hMn h3 hlt' h7 h2
     set A2:=A.filter (y ≤ ·) with hA2
     have hA2y:∀ z ∈ A2, y ≤ z:=fun z hz => (mem_filter.1 hz).2
     set D:=A2.image (· - y) with hD
     have hDcard:D.card = A2.card:=card_image_of_injOn (fun a ha b hb h => by
       have:=hA2y a ha; have:=hA2y b hb; omega)
     have hRD:(R D).card = (R A2).card:=card_R_sub_const A2 y hA2y
     have hgD:D.gcd id = 1:=gcd_suffix_of_HMax h0 hl hle hgcd hmax hyA h3
     have hlA2:l ∈ A2:=mem_filter.2 ⟨hl, hle y hyA⟩
     have hNorm:Normal D (l - y):=⟨mem_image.2 ⟨y, mem_filter.2 ⟨hyA, le_rfl⟩, by simp⟩,
       mem_image.2 ⟨l, hlA2, rfl⟩, fun d hd => by
         obtain ⟨z, hz, rfl⟩:=mem_image.1 hd; have:=hle z (mem_filter.1 hz).1; omega, hgD⟩
     have hBFD:=hBF D (l - y) (by omega) (by omega) (by omega) hNorm (by omega)
     have hglue0:=card_R_glue A x y
     rw [← hA1, ← hA2] at hglue0
     have hRM:=card_R_le_choose (A.filter (fun z => y ≤ z ∧ z ≤ x))
     have hch:=Nat.choose_le_choose 2 hMn
     rw [hDcard, hRD] at hBFD
     omega
   set L0:=A.filter (· < 2 * t) with hL0
   have hL0card:L0.card = t:=by have:=hlt; unfold lowCount at this; exact this
   have hL0ne:L0.Nonempty:=card_pos.1 (by omega)
   obtain ⟨p1, hp1L, hp1max⟩:∃ p ∈ L0, ∀ z ∈ L0, z ≤ p :=
     ⟨_, max'_mem _ hL0ne, fun z hz => le_max' _ z hz⟩
   have hL1ne:(L0.erase p1).Nonempty:=card_pos.1 (by rw [card_erase_of_mem hp1L]; omega)
   obtain ⟨p2, hp2L, hp2max⟩:∃ p ∈ L0.erase p1, ∀ z ∈ L0.erase p1, z ≤ p :=
     ⟨_, max'_mem _ hL1ne, fun z hz => le_max' _ z hz⟩
   have hL2ne:((L0.erase p1).erase p2).Nonempty :=
     card_pos.1 (by rw [card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega)
   obtain ⟨p3, hp3L, hp3max⟩:∃ p ∈ (L0.erase p1).erase p2, ∀ z ∈ (L0.erase p1).erase p2, z ≤ p :=
     ⟨_, max'_mem _ hL2ne, fun z hz => le_max' _ z hz⟩
   have hp1:=mem_filter.1 hp1L
   have hp2:=mem_filter.1 (mem_of_mem_erase hp2L)
   have hp3:=mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hp3L))
   have hp21:p2 < p1 :=
     lt_of_le_of_ne (hp1max p2 (mem_of_mem_erase hp2L)) (ne_of_mem_erase hp2L)
   have hp32:p3 < p2 :=
     lt_of_le_of_ne (hp2max p3 (mem_of_mem_erase hp3L)) (ne_of_mem_erase hp3L)
   have hb2:∀ z ∈ A, z < 2 * t → z ≠ p1 → z ≠ p2 → z < p2:=by
     intro z hz h2t h1 h2
     have:=hp2max z (mem_erase.2 ⟨h1, mem_filter.2 ⟨hz, h2t⟩⟩); omega
   have hb3:∀ z ∈ A, z < 2 * t → z ≠ p1 → z ≠ p2 → z ≠ p3 → z < p3:=by
     intro z hz h2t h1 h2 h3
     have:=hp3max z (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_filter.2 ⟨hz, h2t⟩⟩⟩); omega
   have hcnt2:(A.filter (· < p2)).card = t - 2:=by
     have:A.filter (· < p2) = (L0.erase p1).erase p2:=by
       ext z; simp only [hL0, mem_filter, mem_erase]
       constructor
       · rintro ⟨hz, h⟩; exact ⟨by omega, by omega, hz, by omega⟩
       · rintro ⟨h2, h1, hz, h⟩; exact ⟨hz, hb2 z hz h h1 h2⟩
     rw [this, card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega
   have hcnt3:(A.filter (· < p3)).card = t - 3:=by
     have:A.filter (· < p3) = ((L0.erase p1).erase p2).erase p3:=by
       ext z; simp only [hL0, mem_filter, mem_erase]
       constructor
       · rintro ⟨hz, h⟩; exact ⟨by omega, by omega, by omega, hz, by omega⟩
       · rintro ⟨h3, h2, h1, hz, h⟩; exact ⟨hz, hb3 z hz h h1 h2 h3⟩
     rw [this, card_erase_of_mem hp3L, card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega
   have hsuf:∀ y, (A.filter (y ≤ ·)).card + (A.filter (· < y)).card = k:=by
     intro y
     have h:=card_filter_add_card_filter_not (s:=A) (p:=(· < y))
     have he:A.filter (fun z => ¬ z < y) = A.filter (y ≤ ·):=by
       ext z; simp only [mem_filter, not_lt]
     rw [he] at h; omega
   have hp2b:p2 < 2 * (t - 2):=by
     by_contra h
     have hg:=htmin (t - 2) (by omega) (by omega)
     unfold lowCount at hg
     have:=card_le_card (show A.filter (· < 2 * (t - 2)) ⊆ A.filter (· < p2) by
       intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
     omega
   have hp3b:p3 < 2 * (t - 3):=by
     by_contra h
     have hg:=htmin (t - 3) (by omega) (by omega)
     unfold lowCount at hg
     have:=card_le_card (show A.filter (· < 2 * (t - 3)) ⊆ A.filter (· < p3) by
       intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
     omega
   have hover:∀ z ∈ A, p3 ≤ z → z ≤ x → z = p3 ∨ z = p2 ∨ z = p1 ∨ z = x:=by
     intro z hz h1 h2
     by_cases h:z < 2 * t
     · by_contra hc; push Not at hc
       have:=hb3 z hz h hc.2.2.1 hc.2.1 hc.1; omega
     · have:=hxmin z hz (by omega); right; right; right; omega
   by_cases htk5:t + 5 = k
   ·
     have hM:(A.filter (fun z => p3 ≤ z ∧ z ≤ x)).card ≤ 4:=by
       calc _ ≤ ({p3, p2, p1, x}:Finset ℕ).card:=card_le_card (by
             intro z hz; obtain ⟨hz, h1, h2⟩:=by simpa only [mem_filter] using hz
             simp only [mem_insert, mem_singleton]; exact hover z hz h1 h2)
         _ ≤ 4:=card_le_four
     have h8:=hsuf p3
     have:=hglue p3 4 hp3.1 (by omega) hM (by omega) (by omega) (by omega) (by omega)
     have hc:(4:ℕ).choose 2 = 6:=by decide
     omega
   ·
     have hM:(A.filter (fun z => p2 ≤ z ∧ z ≤ x)).card ≤ 3:=by
       calc _ ≤ ({p2, p1, x}:Finset ℕ).card:=card_le_card (by
             intro z hz; obtain ⟨hz, h1, h2⟩:=by simpa only [mem_filter] using hz
             simp only [mem_insert, mem_singleton]
             rcases hover z hz (by omega) h2 with h | h | h | h
             · omega
             · exact Or.inl h
             · exact Or.inr (Or.inl h)
             · exact Or.inr (Or.inr h))
         _ ≤ 3:=card_le_three
     have h8:=hsuf p2
     have:=hglue p2 3 hp2.1 (by omega) hM (by omega) (by omega) (by omega) (by omega)
     have hc:(3:ℕ).choose 2 = 3:=by decide
     omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def exists_A12 {A:Finset ℕ} (h0:0 ∈ A) (h3:3 ≤ A.card):∃ a₁ a₂, A12 A a₁ a₂:=by
 classical
 have hne1:(A.erase 0).Nonempty:=card_pos.1 (by rw [card_erase_of_mem h0]; omega)
 set a₁:=(A.erase 0).min' hne1
 have ha1:=min'_mem _ hne1
 have hne2:((A.erase 0).erase a₁).Nonempty :=
   card_pos.1 (by rw [card_erase_of_mem ha1, card_erase_of_mem h0]; omega)
 set a₂:=((A.erase 0).erase a₁).min' hne2
 have ha2:=min'_mem _ hne2
 refine ⟨a₁, a₂, Nat.pos_of_ne_zero (ne_of_mem_erase ha1), ?_, mem_of_mem_erase ha1,
   mem_of_mem_erase (mem_of_mem_erase ha2), ?_, ?_⟩
 · exact lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase ha2)) (ne_of_mem_erase ha2).symm
 · intro a ha ha0; exact min'_le _ a (mem_erase.2 ⟨ha0, ha⟩)
 · intro a ha ha0 ha1'; exact min'_le _ a (mem_erase.2 ⟨ha1', mem_erase.2 ⟨ha0, ha⟩⟩)
def gcd_ne_zero_of_mem {S:Finset ℕ} {x:ℕ} (hx:x ∈ S) (hx0:x ≠ 0):S.gcd id ≠ 0:=by
 intro h; exact hx0 ((Finset.gcd_eq_zero_iff.1 h) x hx)
def engine_setup (hG:G) (hP12:P12) :
   ∀ (A:Finset ℕ) (l:ℕ), 10 ≤ A.card → Normal A l → 2 * A.card ≤ l + 2 →
     (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) → BF A.card →
     3 * A.card - 7 ≤ (R A).card ∨
       ∃ a₁ a₂, EngineCtx A l a₁ a₂ ∧ 2 * A.card + a₁ ≤ l + 4 ∧
         ((A.erase 0).image (· - a₁)).gcd id = 1 ∧ (A.erase l).gcd id = 1:=by
 classical
 intro A l hk hN hlarge hsec hBF
 obtain ⟨h0, hl, hle, hgcd⟩:=hN
 set k:=A.card with hk'
 obtain ⟨a₁, a₂, h12⟩:=exists_A12 h0 (by omega)
 have h12':=h12
 obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩:=h12
 have hP:=hP12 hG A l a₁ a₂ (by omega) ⟨h0, hl, hle, hgcd⟩ h12'
 by_cases hi:l + 4 < 2 * k + a₁
 · exact Or.inl (hP.1 hlarge hi)
 have hSa:∀ x ∈ A.erase 0, a₁ ≤ x :=
   fun x hx => hmin1 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
 have hl0:l ≠ 0:=by omega
 have hgB0:((A.erase 0).image (· - a₁)).gcd id ≠ 0 :=
   gcd_ne_zero_of_mem (mem_image.2 ⟨l, mem_erase.2 ⟨hl0, hl⟩, rfl⟩)
     (by have:=hle a₂ ha2; omega)
 have hgP0:(A.erase l).gcd id ≠ 0 :=
   gcd_ne_zero_of_mem (mem_erase.2 ⟨by have:=hle a₂ ha2; omega, ha1⟩) (by omega)
 by_cases hgB:((A.erase 0).image (· - a₁)).gcd id = 1
 swap
 · exact Or.inl (by have:=hP.2 (Or.inl (by omega)); omega)
 by_cases hgP:(A.erase l).gcd id = 1
 swap
 · exact Or.inl (by have:=hP.2 (Or.inr (by omega)); omega)
 obtain ⟨s, hs, hsl, hs4⟩:=hsec
 set P:=A.erase l with hPdef
 have hPcard:P.card = k - 1:=card_erase_of_mem hl
 have hsl':s < l:=lt_of_le_of_ne (hle s hs) hsl
 obtain ⟨m, hmP, hmmax⟩:∃ m ∈ P, ∀ z ∈ P, z ≤ m :=
   ⟨_, max'_mem P ⟨s, mem_erase.2 ⟨hsl, hs⟩⟩, fun z hz => le_max' P z hz⟩
 have hsm:=hmmax s (mem_erase.2 ⟨hsl, hs⟩)
 have hml:m < l:=lt_of_le_of_ne (hle m (mem_of_mem_erase hmP)) (ne_of_mem_erase hmP)
 have hBFP:=hBF P m (by omega) (by omega) (by omega)
   ⟨mem_erase.2 ⟨hl0.symm, h0⟩, hmP, hmmax, hgP⟩ (by omega)
 rw [hPcard] at hBFP
 obtain ⟨m₂, hm2P, hm2max⟩:∃ m₂ ∈ P.erase m, ∀ z ∈ P.erase m, z ≤ m₂ :=
   ⟨_, max'_mem _ (card_pos.1 (by rw [card_erase_of_mem hmP]; omega)),
     fun z hz => le_max' _ z hz⟩
 have hm21:m₂ < m:=lt_of_le_of_ne (hmmax m₂ (mem_of_mem_erase hm2P)) (ne_of_mem_erase hm2P)
 have hRPmax:∀ v ∈ R P, v ≤ m + m₂:=by
   intro v hv
   obtain ⟨u, hu, w, hw, huw, rfl⟩:=mem_R.1 hv
   have:=hmmax u hu; have:=hmmax w hw
   by_cases hum:u = m
   · have:=hm2max w (mem_erase.2 ⟨by omega, hw⟩); omega
   · have:=hm2max u (mem_erase.2 ⟨hum, hu⟩); omega
 have hm2A:m₂ ∈ A:=mem_of_mem_erase (mem_of_mem_erase hm2P)
 have hmA:m ∈ A:=mem_of_mem_erase hmP
 have hHMax:HMax A l ∨ 3 * k - 7 ≤ (R A).card:=by
   by_cases hall:HMax A l
   · exact Or.inl hall
   · right
     unfold HMax at hall
     push Not at hall
     obtain ⟨u, hu, h3, hnot⟩:=hall
     have hum:u < m₂:=by
       by_contra h
       have hsub:A.filter (u < ·) ⊆ {m, l}:=by
         intro z hz
         simp only [mem_filter] at hz
         simp only [mem_insert, mem_singleton]
         by_cases hzl:z = l
         · exact Or.inr hzl
         · have:=hmmax z (mem_erase.2 ⟨hzl, hz.1⟩)
           by_cases hzm:z = m
           · exact Or.inl hzm
           · have:=hm2max z (mem_erase.2 ⟨hzm, mem_erase.2 ⟨hzl, hz.1⟩⟩); omega
       have:=card_le_card hsub
       have:=card_le_two (a:=m) (b:=l); omega
     have hsub:R P ∪ {l + u, l + m₂, l + m} ⊆ R A:=by
       intro v hv
       rcases mem_union.1 hv with h | h
       · exact R_mono (erase_subset l A) h
       · simp only [mem_insert, mem_singleton] at h
         rcases h with rfl | rfl | rfl
         · exact mem_R.2 ⟨l, hl, u, hu, by omega, rfl⟩
         · exact mem_R.2 ⟨l, hl, m₂, hm2A, by omega, rfl⟩
         · exact mem_R.2 ⟨l, hl, m, hmA, by omega, rfl⟩
     have hdisj:Disjoint (R P) {l + u, l + m₂, l + m}:=by
       rw [disjoint_right]
       intro v hv hvP
       simp only [mem_insert, mem_singleton] at hv
       rcases hv with rfl | rfl | rfl
       · exact hnot hvP
       · have:=hRPmax _ hvP; omega
       · have:=hRPmax _ hvP; omega
     have:=card_le_card hsub
     rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp; omega),
       card_pair (by omega)] at this
     omega
 rcases hHMax with hHMax | hdone
 swap
 · exact Or.inl hdone
 set B:=(A.erase 0).image (· - a₁) with hB
 have hBcard:B.card = k - 1:=by
   rw [hB, card_image_of_injOn (fun x hx y hy h => by
     have:=hSa x hx; have:=hSa y hy; omega), card_erase_of_mem h0]
 have hRB:(R B).card = (R (A.erase 0)).card:=card_R_sub_const _ a₁ hSa
 have hla1:a₁ ≤ l:=hle a₁ ha1
 have hBF2:=hBF B (l - a₁) (by omega) (by omega) (by omega)
   ⟨mem_image.2 ⟨a₁, mem_erase.2 ⟨by omega, ha1⟩, by simp⟩,
    mem_image.2 ⟨l, mem_erase.2 ⟨hl0, hl⟩, rfl⟩,
    fun b hb => by obtain ⟨z, hz, rfl⟩:=mem_image.1 hb; have:=hle z (mem_of_mem_erase hz); omega,
    hgB⟩ (by omega)
 rw [hBcard, hRB] at hBF2
 by_cases hgen:GenI A a₁ a₂
 · exact Or.inr ⟨a₁, a₂, ⟨hk, ⟨h0, hl, hle, hgcd⟩, hlarge, ⟨s, hs, hsl, hs4⟩, h12', hgen, hHMax⟩,
     by omega, hgB, hgP⟩
 · left
   unfold GenI at hgen
   push Not at hgen
   obtain ⟨u, hu, hu0, hu1, hu2, hnot⟩:=hgen
   have hlow:∀ v ∈ R (A.erase 0), a₁ + a₂ ≤ v:=by
     intro v hv
     obtain ⟨x, hx, y, hy, hxy, rfl⟩:=mem_R.1 hv
     have hx0:=ne_of_mem_erase hx; have hy0:=ne_of_mem_erase hy
     have h1x:=hmin1 x (mem_of_mem_erase hx) hx0; have h1y:=hmin1 y (mem_of_mem_erase hy) hy0
     by_cases hxa:x = a₁
     · have:=hmin2 y (mem_of_mem_erase hy) hy0 (by omega); omega
     · have:=hmin2 x (mem_of_mem_erase hx) hx0 hxa; omega
   have hsub:R (A.erase 0) ∪ {a₁, a₂, u} ⊆ R A:=by
     intro v hv
     rcases mem_union.1 hv with h | h
     · exact R_mono (erase_subset 0 A) h
     · simp only [mem_insert, mem_singleton] at h
       rcases h with h | h | h <;> rw [h]
       · exact mem_R.2 ⟨0, h0, a₁, ha1, by omega, by omega⟩
       · exact mem_R.2 ⟨0, h0, a₂, ha2, by omega, by omega⟩
       · exact mem_R.2 ⟨0, h0, u, hu, by omega, by omega⟩
   have hdisj:Disjoint (R (A.erase 0)) {a₁, a₂, u}:=by
     rw [disjoint_right]
     intro v hv hvR
     simp only [mem_insert, mem_singleton] at hv
     rcases hv with h | h | h <;> rw [h] at hvR
     · have:=hlow _ hvR; omega
     · have:=hlow _ hvR; omega
     · exact hnot hvR
   have hu2':=hmin2 u hu hu0 hu1
   have:=card_le_card hsub
   rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp; omega),
     card_pair (by omega)] at this
   omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL OMA.S_arxiv_2402_01471
def case_setup (hG:G) (hP12:P12) {A:Finset ℕ} {l:ℕ} (hk:10 ≤ A.card) (hN:Normal A l)
   (hlarge:2 * A.card ≤ l + 2) (hsec:∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) (hBF:BF A.card) :
   3 * A.card - 7 ≤ (R A).card ∨
     ∃ a₁ a₂, EngineCtx A l a₁ a₂ ∧ 2 * A.card + a₁ ≤ l + 4 ∧
       ((A.erase 0).image (· - a₁)).gcd id = 1 ∧ (A.erase l).gcd id = 1 :=
 engine_setup hG hP12 A l hk hN hlarge hsec hBF
def case_ctx6 (hG:G) (hP12:P12) {A:Finset ℕ} {l:ℕ} (hk:10 ≤ A.card) (hN:Normal A l)
   (hlarge:2 * A.card ≤ l + 2) (hsec:∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) (hBF:BF A.card)
   (np1:¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a))
   (nq2:¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y)) :
   3 * A.card - 7 ≤ (R A).card ∨ ∃ a₁ a₂, Ctx6 A l a₁ a₂ (atRank A 3) (atRank A 4):=by
 rcases case_setup hG hP12 hk hN hlarge hsec hBF with hdone | ⟨a₁, a₂, hctx, hlow, hgB, hgP⟩
 · exact Or.inl hdone
 right
 obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩:=hctx.2.2.2.2.1
 push Not at np1 nq2
 obtain ⟨a, ha, b, hb, ha0, hbl, hab⟩:=np1
 obtain ⟨x, hx, y, hy, hx0, hxy, hyl⟩:=nq2
 have h1a:=hmin1 a ha ha0
 have hy2:a₂ ≤ y:=hmin2 y hy (by omega) (fun h => by have:=hmin1 x hx (by omega); omega)
 exact ⟨a₁, a₂, hctx, hBF, atRank_mem (by omega), atRank_rank (by omega), atRank_mem (by omega),
   atRank_rank (by omega), hlow, hgB, hgP, ⟨b, hb, hbl, by omega⟩, by omega⟩
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def P10Tail (A:Finset ℕ) (s:ℕ):Finset ℕ :=
 (A.filter (s ≤ ·)).image (·-s)
private def p10_card_image_sub (A:Finset ℕ) (s:ℕ) (hA:∀ x ∈ A, s ≤ x) :
   (A.image (·-s)).card=A.card:=by
 apply card_image_of_injOn
 intro x hx y hy he
 have:=hA x hx
 have:=hA y hy
 dsimp only at he
 omega
def p10_tail_mem {A:Finset ℕ} {s x:ℕ} :
   x ∈ P10Tail A s ↔ x+s ∈ A:=by
 simp only [P10Tail,mem_image,mem_filter]
 constructor
 · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
   simpa [Nat.sub_add_cancel hy'] using hy
 · intro hx
   exact ⟨_,⟨hx,by omega⟩,by omega⟩
def p10_tail_card {A:Finset ℕ} {s:ℕ} :
   (P10Tail A s).card=(A.filter (s ≤ ·)).card :=
 p10_card_image_sub _ _ (fun _ hx => (mem_filter.mp hx).2)
def p10_tail_Rcard {A:Finset ℕ} {s:ℕ} :
   (R (P10Tail A s)).card=(R (A.filter (s ≤ ·))).card :=
 card_R_sub_const _ _ (fun _ hx => (mem_filter.mp hx).2)
private def tail_filter_card_eq {A:Finset ℕ} {s x:ℕ} :
   ((P10Tail A s).filter (x ≤ ·)).card=(A.filter ((x+s) ≤ ·)).card:=by
 have he:(P10Tail A s).filter (x ≤ ·) = (P10Tail A (x+s)).image (·+x):=by
   ext y
   simp only [mem_filter,p10_tail_mem,mem_image]
   constructor
   · rintro ⟨hy,hy'⟩
     exact ⟨y-x,by rwa [show y-x+(x+s)=y+s by omega],by omega⟩
   · rintro ⟨z,hz,rfl⟩
     exact ⟨by rwa [show z+x+s=z+(x+s) by omega],by omega⟩
 rw [he,card_image_of_injective _ (fun a b h => by omega),p10_tail_card]
def p10_coverage_tail {A:Finset ℕ} {l s:ℕ} (hA:∀ x ∈ A,x≤l) (hs:s≤l)
   (hc:HMax A l):HMax (P10Tail A s) (l-s):=by
 intro x hx hcount
 have hxA:=p10_tail_mem.mp hx
 have hcount':((P10Tail A s).filter (x < ·)).card=(A.filter ((x+s) < ·)).card:=by
   have h:=tail_filter_card_eq (A:=A) (s:=s) (x:=x+1)
   simpa only [Nat.succ_le_iff,show x+1+s=x+s+1 by omega] using h
 obtain ⟨y,hy,z,hz,hne,he⟩:=mem_R.mp (hc (x+s) hxA (by omega))
 obtain ⟨hyl,hyA⟩:=mem_erase.mp hy
 obtain ⟨hzl,hzA⟩:=mem_erase.mp hz
 have hyB:=hA y hyA
 have hzB:=hA z hzA
 have hy':y-s ∈ (P10Tail A s).erase (l-s):=mem_erase.mpr
   ⟨by omega,p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel (by omega:s≤y)])⟩
 have hz':z-s ∈ (P10Tail A s).erase (l-s):=mem_erase.mpr
   ⟨by omega,p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel (by omega:s≤z)])⟩
 exact mem_R.mpr ⟨y-s,hy',z-s,hz',by omega,by omega⟩
def p10_subset_and_new {A B E:Finset ℕ} (hB:B⊆A) (hE:E⊆ R A)
   (hDisj:∀ x ∈ E,x∉ R B):(R B).card+E.card≤(R A).card:=by
 have hd:Disjoint (R B) E:=by
   rw [disjoint_left]
   intro x hx hxE
   exact hDisj x hxE hx
 have hh:=card_le_card (union_subset (R_mono hB) hE)
 rwa [card_union_of_disjoint hd] at hh
def p10_prefix_gen {A:Finset ℕ} {a1 a2 α b:ℕ} (hgen:GenA3 A a1 a2 α) :
   GenA3 (A.filter (·≤b)) a1 a2 α:=by
 intro x hx h0 h1 h2
 obtain ⟨hxA,hxb⟩:=mem_filter.mp hx
 obtain ⟨hα,hR⟩:=hgen x hxA h0 h1 h2
 obtain ⟨y,hy,z,hz,hne,he⟩:=mem_R.mp hR
 exact ⟨hα,mem_R.mpr ⟨y,mem_filter.mpr ⟨hy,by omega⟩,
   z,mem_filter.mpr ⟨hz,by omega⟩,hne,he⟩⟩
def p10_prefix_a12 {A:Finset ℕ} {a1 a2 b:ℕ} (h12:A12 A a1 a2)
   (hcard:3 ≤ (A.filter (·≤b)).card):A12 (A.filter (·≤b)) a1 a2:=by
 obtain ⟨ha1,ha2,hm1,hm2,hmin1,hmin2⟩:=h12
 have hb:a2≤b:=by
   by_contra! hh
   have hsub:A.filter (·≤b) ⊆ {0,a1}:=by
     intro x hx
     obtain ⟨hA,hxb⟩:=mem_filter.mp hx
     by_cases h0:x=0
     · simp [h0]
     by_cases h1:x=a1
     · simp [h1]
     have:=hmin2 x hA h0 h1
     omega
   have:=(card_le_card hsub).trans card_le_two
   omega
 exact ⟨ha1,ha2,mem_filter.mpr ⟨hm1,by omega⟩,mem_filter.mpr ⟨hm2,hb⟩,
   fun x hx => hmin1 x (mem_filter.mp hx).1,
   fun x hx => hmin2 x (mem_filter.mp hx).1⟩
def p10_origin_gain {A:Finset ℕ} {a1 a2 a3 a4:ℕ}
   (h12:A12 A a1 a2) (h0:0∈ A) (h3:a3∈ A) (h4:a4∈ A)
   (h23:a2<a3) (h34:a3<a4)
   (hbelow:∀ x∈ A,x<a4 → x∈({0,a1,a2,a3}:Finset ℕ))
   (hneq:a4+a1≠a2+a3) :
   (R (P10Tail A a2)).card+5 ≤ (R A).card:=by
 obtain ⟨ha1,ha12,hm1,hm2,hmin1,hmin2⟩:=h12
 let S:=A.filter (a2≤·)
 let P:=A.erase 0
 have hS:S⊆P:=by
   intro x hx
   obtain ⟨hx,hax⟩:=mem_filter.mp hx
   exact mem_erase.mpr ⟨by omega,hx⟩
 have hg3:(R S).card+3 ≤ (R P).card:=by
   let E:Finset ℕ:={a1+a2,a1+a3,a1+a4}
   have hE:E.card=3:=by
     dsimp [E]
     rw [card_insert_of_notMem,card_pair (by omega)]
     simp only [mem_insert,mem_singleton,not_or]
     constructor <;> omega
   have hsub:E⊆ R P:=by
     intro x hx
     simp only [E,mem_insert,mem_singleton] at hx
     have haP:a1∈ P:=mem_erase.mpr ⟨by omega,hm1⟩
     rcases hx with rfl | rfl | rfl
     · exact mem_R.mpr ⟨a1,haP,a2,mem_erase.mpr ⟨by omega,hm2⟩,by omega,rfl⟩
     · exact mem_R.mpr ⟨a1,haP,a3,mem_erase.mpr ⟨by omega,h3⟩,by omega,rfl⟩
     · exact mem_R.mpr ⟨a1,haP,a4,mem_erase.mpr ⟨by omega,h4⟩,by omega,rfl⟩
   have hn (x:ℕ) (hx:x∈ E):x∉ R S:=by
     intro hf
     obtain ⟨y,hy,z,hz,hyz,he⟩:=mem_R.mp hf
     obtain ⟨hyA,hy2⟩:=mem_filter.mp hy
     obtain ⟨hzA,hz2⟩:=mem_filter.mp hz
     simp only [E,mem_insert,mem_singleton] at hx
     have hy4:y<a4:=by omega
     have hz4:z<a4:=by omega
     have hyt:=hbelow y hyA hy4
     have hzt:=hbelow z hzA hz4
     simp only [mem_insert,mem_singleton] at hyt hzt
     omega
   have h:=p10_subset_and_new hS hsub hn
   rwa [hE] at h
 have hg2:(R P).card+2 ≤ (R A).card:=by
   have h:=p10_subset_and_new (erase_subset 0 A) (E:={a1,a2})
     (by
       intro x hx
       simp only [mem_insert,mem_singleton] at hx
       rcases hx with rfl | rfl
       · exact mem_R.mpr ⟨0,h0,x,hm1,by omega,by omega⟩
       · exact mem_R.mpr ⟨0,h0,x,hm2,by omega,by omega⟩)
     (by
       intro x hx hf
       obtain ⟨y,hy,z,hz,hyz,he⟩:=mem_R.mp hf
       obtain ⟨hy0,hyA⟩:=mem_erase.mp hy
       obtain ⟨hz0,hzA⟩:=mem_erase.mp hz
       have hy1:=hmin1 y hyA hy0
       have hz1:=hmin1 z hzA hz0
       have hz2:a2≤y ∨ a2≤z:=by
         by_cases h:y=a1
         · exact Or.inr (hmin2 z hzA hz0 (by omega))
         · exact Or.inl (hmin2 y hyA hy0 h)
       simp only [mem_insert,mem_singleton] at hx
       omega)
   rwa [card_pair (by omega)] at h
 rw [p10_tail_Rcard]
 change (R S).card+5 ≤ (R A).card
 omega
def p10_forbid_five {A C:Finset ℕ}
   (hC:C=P10Tail A 6) (h12:A12 A 1 6) (hI:GenI A 1 6)
   (h6:6∈ C) (hsmall:∀ x∈ C,x<6 → x∈({0,1,2}:Finset ℕ)):False:=by
 have h12A:12∈ A:=by
   rw [hC,p10_tail_mem] at h6
   exact h6
 obtain ⟨y,hy,z,hz,hyz,he⟩:=mem_R.mp (hI 12 h12A (by omega) (by omega) (by omega))
 have small (x:ℕ) (hx:x∈ A.erase 0) (hxL:x<12) :
     x∈({1,6,7,8}:Finset ℕ):=by
   obtain ⟨hx0,hxA⟩:=mem_erase.mp hx
   by_cases hx1:x=1
   · simp [hx1]
   have hge:=h12.2.2.2.2.2 x hxA hx0 hx1
   have hxC:x-6∈ C:=by rw [hC,p10_tail_mem,Nat.sub_add_cancel hge]; exact hxA
   have hh:=hsmall _ hxC (by omega)
   simp only [mem_insert,mem_singleton] at hh ⊢
   omega
 have hyS:=small y hy (by have:=(mem_erase.mp hz).1; omega)
 have hzS:=small z hz (by have:=(mem_erase.mp hy).1; omega)
 simp only [mem_insert,mem_singleton] at hyS hzS
 omega
def p10_forbid_three {A C:Finset ℕ}
   (hC:C=P10Tail A 5) (h12:A12 A 2 5) (hI:GenI A 2 5)
   (h5:5∈ C) (hsmall:∀ x∈ C,x<5 → x∈({0,2,4}:Finset ℕ)):False:=by
 have h10A:10∈ A:=by
   rw [hC,p10_tail_mem] at h5
   exact h5
 obtain ⟨y,hy,z,hz,hyz,he⟩:=mem_R.mp (hI 10 h10A (by omega) (by omega) (by omega))
 have small (x:ℕ) (hx:x∈ A.erase 0) (hxL:x<10) :
     x∈({2,5,7,9}:Finset ℕ):=by
   obtain ⟨hx0,hxA⟩:=mem_erase.mp hx
   by_cases hx1:x=2
   · simp [hx1]
   have hge:=h12.2.2.2.2.2 x hxA hx0 hx1
   have hxC:x-5∈ C:=by rw [hC,p10_tail_mem,Nat.sub_add_cancel hge]; exact hxA
   have hh:=hsmall _ hxC (by omega)
   simp only [mem_insert,mem_singleton] at hh ⊢
   omega
 have hyS:=small y hy (by have:=(mem_erase.mp hz).1; omega)
 have hzS:=small z hz (by have:=(mem_erase.mp hy).1; omega)
 simp only [mem_insert,mem_singleton] at hyS hzS
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def claim2_count_diff {A B:Finset ℕ} (h:B ⊆ A) :
   (R B).card + (R A \ R B).card = (R A).card:=by
 have hc:=card_sdiff_add_card_eq_card (R_mono h)
 omega
def claim2_two_new {A:Finset ℕ} {a b:ℕ}
   (h0:0 ∈ A) (h:A12 A a b) :
   (R (A.erase 0)).card + 2 ≤ (R A).card:=by
 obtain ⟨ha,hb,haA,hbA,hmin,hnext⟩:=h
 have ht:∀ x ∈ R (A.erase 0), b < x:=by
   intro x hx
   obtain ⟨y,hy,z,hz,hyz,rfl⟩:=mem_R.mp hx
   obtain ⟨hy0,hyA⟩:=mem_erase.mp hy
   obtain ⟨hz0,hzA⟩:=mem_erase.mp hz
   have hya:=hmin y hyA hy0
   have hza:=hmin z hzA hz0
   by_cases he:y = a
   · have:=hnext z hzA hz0 (by omega)
     omega
   · have:=hnext y hyA hy0 he
     omega
 have hE:({a,b}:Finset ℕ) ⊆ R A:=by
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl
   · exact mem_R.mpr ⟨0,h0,_ ,haA,by omega,by omega⟩
   · exact mem_R.mpr ⟨0,h0,_ ,hbA,by omega,by omega⟩
 have H:=p10_subset_and_new (erase_subset 0 A) hE (by
   intro x hx hR
   have:=ht x hR
   simp only [mem_insert,mem_singleton] at hx
   omega)
 simpa [ne_of_lt hb] using H
def claim2_gcd {A:Finset ℕ} {a b:ℕ}
   (hA:A.gcd id = 1) (hI:GenI A a b):a.gcd b = 1:=by
 apply Nat.dvd_one.mp
 rw [← hA]
 apply Finset.dvd_gcd
 intro x hx
 change a.gcd b ∣ x
 induction x using Nat.strong_induction_on with
 | h x ih =>
   by_cases h0:x = 0
   · simp [h0]
   by_cases ha:x = a
   · simpa [ha] using Nat.gcd_dvd_left a b
   by_cases hb:x = b
   · simpa [hb] using Nat.gcd_dvd_right a b
   obtain ⟨u,hu,v,hv,_,he⟩:=mem_R.mp (hI x hx h0 ha hb)
   obtain ⟨hu0,huA⟩:=mem_erase.mp hu
   obtain ⟨hv0,hvA⟩:=mem_erase.mp hv
   rw [← he]
   exact Nat.dvd_add (ih u (by omega) huA) (ih v (by omega) hvA)
private def claim2_rank_lt {A:Finset ℕ} {x y:ℕ}
   (h:(A.filter (· < x)).card < (A.filter (· < y)).card):x < y:=by
 by_contra! hxy
 have hle:=card_le_card (show A.filter (· < y) ⊆ A.filter (· < x) from
   fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans_le hxy⟩)
 omega
def claim2_first_values {A:Finset ℕ} {a b c d:ℕ}
   (h0:0 ∈ A) (h:A12 A a b) (hI:GenI A a b)
   (hc:c ∈ A) (hrc:(A.filter (· < c)).card = 3)
   (hd:d ∈ A) (hrd:(A.filter (· < d)).card = 4) :
   c = a+b ∧ (d = a+c ∨ d = b+c) ∧ A.filter (· < d) = {0,a,b,c}:=by
 obtain ⟨ha,hb,haA,hbA,hmin,hnext⟩:=h
 have hbc:b < c:=by
   by_contra! hcb
   have hsub:A.filter (· < c) ⊆ {0,a}:=by
     intro x hx
     obtain ⟨hxA,hxc⟩:=mem_filter.mp hx
     by_contra hn
     simp only [mem_insert,mem_singleton,not_or] at hn
     have:=hnext x hxA hn.1 hn.2
     omega
   have:=(card_le_card hsub).trans card_le_two
   omega
 have hcd:c < d:=claim2_rank_lt (by omega:(A.filter (· < c)).card < _)
 have hcset:A.filter (· < c) = {0,a,b}:=by
   symm
   apply eq_of_subset_of_card_le
   · intro x hx
     simp only [mem_insert,mem_singleton] at hx
     rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
   · rw [hrc]
     simp [show a ≠ b by omega,show 0 ≠ a by omega,show 0 ≠ b by omega]
 have hdset:A.filter (· < d) = {0,a,b,c}:=by
   symm
   apply eq_of_subset_of_card_le
   · intro x hx
     simp only [mem_insert,mem_singleton] at hx
     rcases hx with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
   · rw [hrd]
     simp [show b ≠ c by omega,show a ≠ b by omega,show a ≠ c by omega,
       show 0 ≠ a by omega,show 0 ≠ b by omega,show 0 ≠ c by omega]
 have hval:c=a+b:=by
   obtain ⟨u,hu,v,hv,hn,he⟩:=mem_R.mp (hI c hc (by omega) (by omega) (by omega))
   obtain ⟨hu0,huA⟩:=mem_erase.mp hu
   obtain ⟨hv0,hvA⟩:=mem_erase.mp hv
   have huc:u ∈ A.filter (· < c):=mem_filter.mpr ⟨huA,show u<c by omega⟩
   have hvc:v ∈ A.filter (· < c):=mem_filter.mpr ⟨hvA,show v<c by omega⟩
   rw [hcset] at huc hvc
   simp only [mem_insert,mem_singleton] at huc hvc
   omega
 refine ⟨hval,?_,hdset⟩
 obtain ⟨u,hu,v,hv,hn,he⟩:=mem_R.mp (hI d hd (by omega) (by omega) (by omega))
 obtain ⟨hu0,huA⟩:=mem_erase.mp hu
 obtain ⟨hv0,hvA⟩:=mem_erase.mp hv
 have hud:u ∈ A.filter (· < d):=mem_filter.mpr ⟨huA,show u<d by omega⟩
 have hvd:v ∈ A.filter (· < d):=mem_filter.mpr ⟨hvA,show v<d by omega⟩
 rw [hdset] at hud hvd
 simp only [mem_insert,mem_singleton] at hud hvd
 omega
def claim2_split_tails {A:Finset ℕ} {a b:ℕ} (h:A12 A a b) :
   P10Tail A a = (A.erase 0).image (·-a) ∧
   (P10Tail A a).erase 0 = ((A.erase 0).erase a).image (·-a) ∧
   (P10Tail A a).erase 0 = (P10Tail A b).image (·+(b-a)):=by
 obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩:=h
 refine ⟨?_,?_,?_⟩
 · unfold P10Tail
   congr 1
   ext x
   simp only [mem_erase,mem_filter]
   exact ⟨fun ⟨hx,hxa⟩ => ⟨by omega,hx⟩,fun ⟨hx0,hx⟩ => ⟨hx,hmin x hx hx0⟩⟩
 · ext x
   simp only [mem_erase,p10_tail_mem,mem_image]
   constructor
   · rintro ⟨hx0,hx⟩
     exact ⟨x+a,⟨by omega,by omega,hx⟩,by omega⟩
   · rintro ⟨y,⟨hya,hy0,hy⟩,rfl⟩
     have:=hmin y hy hy0
     exact ⟨by omega,by rwa [show y-a+a=y by omega]⟩
 · ext x
   simp only [mem_erase,p10_tail_mem,mem_image]
   constructor
   · rintro ⟨hx0,hx⟩
     have:=hnext (x+a) hx (by omega) (by omega)
     exact ⟨x+a-b,by rwa [show x+a-b+b=x+a by omega],by omega⟩
   · rintro ⟨y,hy,rfl⟩
     exact ⟨by omega,by rwa [show y+(b-a)+a=y+b by omega]⟩
private def claim2_a12_shift {A:Finset ℕ} {a b c d:ℕ}
   (h:A12 A a b) (hc:c ∈ A) (hv:c = a+b)
   (_hd:d ∈ A) (_hbd:b<d) (hcd:c<d)
   (hpre:A.filter (·<d) = {0,a,b,c}) :
   A12 (P10Tail A a) (b-a) b:=by
 obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩:=h
 refine ⟨by omega,by omega,p10_tail_mem.mpr (by rwa [show b-a+a=b by omega]),
   p10_tail_mem.mpr (by rwa [show b+a=c by omega]),?_,?_⟩
 · intro x hx hx0
   have:=hnext (x+a) (p10_tail_mem.mp hx) (by omega) (by omega)
   omega
 · intro x hx hx0 hx1
   by_contra! hxb
   have hxpre:x+a ∈ A.filter (·<d):=mem_filter.mpr ⟨p10_tail_mem.mp hx,by omega⟩
   rw [hpre] at hxpre
   simp only [mem_insert,mem_singleton] at hxpre
   omega
private def claim2_new_third {A:Finset ℕ} {a b c d:ℕ}
   (h:A12 A a b) (hc:c ∈ A) (hd:d ∈ A) (hbd:b<d) (hcd:c<d)
   (hval:c=a+b) (hdval:d=a+c) (hne:a+c+a ≠ c+b)
   (hpre:A.filter (·<d) = {0,a,b,c}) :
   ({b-a,b,d-a}:Finset ℕ) ⊆ R (P10Tail A a) \ R ((P10Tail A a).erase 0):=by
 have h12:=claim2_a12_shift h hc hval hd hbd hcd hpre
 obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩:=h
 have hpos:0 ∈ P10Tail A a:=p10_tail_mem.mpr (by simpa using haA)
 intro x hx
 simp only [mem_insert,mem_singleton] at hx
 have hxm:x ∈ P10Tail A a:=by
   rcases hx with rfl | rfl | rfl
   · exact h12.2.2.1
   · exact h12.2.2.2.1
   · apply p10_tail_mem.mpr
     rwa [show d-a+a=d by omega]
 refine mem_sdiff.mpr ⟨mem_R.mpr ⟨0,hpos,x,hxm,by omega,by omega⟩,?_⟩
 intro hR
 obtain ⟨u,hu,v,hv,huv,he⟩:=mem_R.mp hR
 obtain ⟨hu0,hu⟩:=mem_erase.mp hu
 obtain ⟨hv0,hv⟩:=mem_erase.mp hv
 have hU:u+a ∈ A.filter (·<d):=mem_filter.mpr ⟨p10_tail_mem.mp hu,by omega⟩
 have hV:v+a ∈ A.filter (·<d):=mem_filter.mpr ⟨p10_tail_mem.mp hv,by omega⟩
 rw [hpre] at hU hV
 simp only [mem_insert,mem_singleton] at hU hV
 omega
private def claim2_fourth_or_gen {A:Finset ℕ} {a b c d:ℕ}
   (h:A12 A a b) (hc:c ∈ A) (hd:d ∈ A) (hbd:b<d) (hcd:c<d)
   (hval:c=a+b) (hdval:d=a+c) (hne:a+c+a ≠ c+b)
   (hpre:A.filter (·<d) = {0,a,b,c}) (hrd:(A.filter (·<d)).card = 4) :
   4 ≤ (R (P10Tail A a) \ R ((P10Tail A a).erase 0)).card ∨
     (∀ x ∈ A, 5 ≤ (A.filter (·<x)).card →
       ∃ u∈A, ∃ v∈A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v):=by
 have hthree:=claim2_new_third h hc hd hbd hcd hval hdval hne hpre
 obtain ⟨ha,hab,haA,_,_,_⟩:=h
 have hpos:0 ∈ P10Tail A a:=p10_tail_mem.mpr (by simpa using haA)
 by_cases H:∀ x ∈ A, 5 ≤ (A.filter (·<x)).card → x-a ∈ R ((P10Tail A a).erase 0)
 · right
   intro x hx hr
   have hdx:d<x:=claim2_rank_lt (by omega:(A.filter (·<d)).card < _)
   obtain ⟨u,hu,v,hv,huv,he⟩:=mem_R.mp (H x hx hr)
   obtain ⟨hu0,hu⟩:=mem_erase.mp hu
   obtain ⟨hv0,hv⟩:=mem_erase.mp hv
   have huA:=p10_tail_mem.mp hu
   have hvA:=p10_tail_mem.mp hv
   by_cases huv':u<v
   · exact ⟨_,huA,_,hvA,by omega,by omega,by omega,by omega⟩
   · exact ⟨_,hvA,_,huA,by omega,by omega,by omega,by omega⟩
 · left
   push Not at H
   obtain ⟨x,hx,hr,hn⟩:=H
   have hdx:d<x:=claim2_rank_lt (by omega:(A.filter (·<d)).card < _)
   have hxB:x-a ∈ P10Tail A a:=p10_tail_mem.mpr (by rwa [show x-a+a=x by omega])
   have hm:x-a ∈ R (P10Tail A a) \ R ((P10Tail A a).erase 0) :=
     mem_sdiff.mpr ⟨mem_R.mpr ⟨0,hpos,_,hxB,by omega,by omega⟩,hn⟩
   have hl:=card_le_card (insert_subset hm hthree)
   simpa [show x-a ≠ b-a by omega,show x-a ≠ b by omega,show x-a ≠ d-a by omega,
     show b-a ≠ b by omega,show b-a ≠ d-a by omega,show b ≠ d-a by omega] using hl
private def claim2_core (hG:G) (hP12:P12) (hAFact:FactA) (h630:P6_30) (h10:P10)
   {A:Finset ℕ} {l a b c d:ℕ} (H:EngineCtx A l a b) (hBF:BF A.card)
   (hBgcd:((A.erase 0).image (·-a)).gcd id = 1)
   (hPgcd:(A.erase l).gcd id = 1)
   (hc:c∈A) (hrc:(A.filter (·<c)).card=3)
   (hd:d∈A) (hrd:(A.filter (·<d)).card=4)
   (hLa:2*A.card+a≤l+4)
   (hMa:∃ x∈A, x≠l ∧ 2*A.card+a≤x+6)
   (hLb:2*A.card+b≤l+6) :
   3*A.card-7 ≤ (R A).card ∨
     (P10Tail A b).gcd id = 1 ∧ (R (P10Tail A b)).card = 3*A.card-13 ∧
     d=a+c ∧ a+c+a≠c+b ∧ (∃ x∈A, x≠l ∧ 2*A.card+b≤x+8) ∧
     (∀ x∈A, 5≤(A.filter (·<x)).card →
       ∃ u∈A, ∃ v∈A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v):=by
 have Hcopy:=H
 obtain ⟨hk,hN,_,_,h12,hI,_⟩:=Hcopy
 have h12copy:=h12
 obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩:=h12copy
 have hNcopy:=hN
 obtain ⟨h0,hl,hlmax,hgcd⟩:=hNcopy
 have hbl:=hlmax b hbA
 have hal:=hlmax a haA
 obtain ⟨hval,hdcase,hpre⟩:=claim2_first_values h0 h12 hI hc hrc hd hrd
 have hcd:c<d:=claim2_rank_lt (by omega:(A.filter (·<c)).card < _)
 obtain ⟨hBa,hB0,hBC⟩:=claim2_split_tails h12
 let B:=P10Tail A a
 let C:=P10Tail A b
 have hBa:B = (A.erase 0).image (·-a):=hBa
 have hB0:B.erase 0 = ((A.erase 0).erase a).image (·-a):=hB0
 have hBC:B.erase 0 = C.image (·+(b-a)):=hBC
 have hBd:(A.filter (a≤·)) = A.erase 0:=by
   ext x
   simp only [mem_filter,mem_erase]
   exact ⟨fun ⟨hx,hxa⟩ => ⟨by omega,hx⟩,fun ⟨hx0,hx⟩ => ⟨hx,hmin x hx hx0⟩⟩
 have hBc:B.card=A.card-1:=by
   rw [show B.card=(A.filter (a≤·)).card from p10_tail_card,hBd,card_erase_of_mem h0]
 have hBzero:0∈B:=p10_tail_mem.mpr (by simpa using haA)
 have hCzero:0∈C:=p10_tail_mem.mpr (by simpa using hbA)
 have hCc:C.card=A.card-2:=by
   have he:(B.erase 0).card=C.card:=by
     rw [hBC,card_image_of_injective _ (fun x y h => by omega)]
   rw [card_erase_of_mem hBzero,hBc] at he
   omega
 have hBR:(R B).card=(R (A.erase 0)).card:=by
   rw [show (R B).card=(R (A.filter (a≤·))).card from p10_tail_Rcard,hBd]
 have hCR:(R (B.erase 0)).card=(R C).card:=by
   rw [hBC,R_add_const,card_image_of_injective _ (fun x y h => by omega)]
 have hBg:B.gcd id=1:=by rwa [hBa]
 have hBtop:l-a∈B:=p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hal])
 have hCtop:l-b∈C:=p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hbl])
 have hBT (x:ℕ) (hx:x∈B):x≤l-a:=by
   have:=hlmax (x+a) (p10_tail_mem.mp hx)
   omega
 have hCT (x:ℕ) (hx:x∈C):x≤l-b:=by
   have:=hlmax (x+b) (p10_tail_mem.mp hx)
   omega
 have h2new:=claim2_two_new h0 h12
 rw [← hBR] at h2new
 have hdiff:=claim2_count_diff (erase_subset 0 B)
 rw [hCR] at hdiff
 have hsmall (ha1:a=1) (hb4:b<4):3*A.card-7 ≤ (R A).card:=by
   subst a
   exact hAFact A l b H hBF hLa hBgcd hPgcd hb4
 by_cases hcG:C.gcd id=1
 · have hCbound:=hBF C (l-b) (by omega) (by omega) (by omega)
     ⟨hCzero,hCtop,hCT,hcG⟩ (by omega)
   by_cases hDone:3*A.card-7 ≤ (R A).card
   · exact Or.inl hDone
   · right
     have hdv:d=a+c:=by
       rcases hdcase with hdv | hdv
       · exact hdv
       · by_cases ha1:a=1
         · by_cases hb4:b<4
           · exact (hDone (hsmall ha1 hb4)).elim
           · have he:=h630 A l a b c d (by omega) hN h12 hc hrc hd hrd
               (Or.inr ⟨ha1,by omega⟩) hdv hI
             rw [← hBa,← hB0] at he
             omega
         · have he:=h630 A l a b c d (by omega) hN h12 hc hrc hd hrd
             (Or.inl (by omega)) hdv hI
           rw [← hBa,← hB0] at he
           omega
     have hne:a+c+a≠c+b:=by
       intro he
       have hb2:b=2*a:=by omega
       have hg:=claim2_gcd hgcd hI
       have hdiv:a ∣ a.gcd b:=Nat.dvd_gcd (dvd_refl a) (by rw [hb2]; exact dvd_mul_left a 2)
       rw [hg] at hdiv
       have ha1:=Nat.dvd_one.mp hdiv
       exact hDone (hsmall ha1 (by omega))
     have h3:=card_le_card (claim2_new_third h12 hc hd (by omega) hcd hval hdv hne hpre)
     have hthree:3 ≤ (R B \ R (B.erase 0)).card:=by
       simpa [B,show b-a≠b by omega,show b-a≠d-a by omega,show b≠d-a by omega] using h3
     have heq:(R C).card = 3*A.card-13:=by omega
     have hgen:=claim2_fourth_or_gen h12 hc hd (by omega) hcd hval hdv hne hpre hrd
     rcases hgen with hfour | hg
     · change 4 ≤ (R B \ R (B.erase 0)).card at hfour
       omega
     · refine ⟨hcG,heq,hdv,hne,?_,hg⟩
       by_contra hn
       push Not at hn
       exact hDone (h10 A l a b c d H hBF hc hrc hd hrd hLa hMa hLb
         (fun x hx hxl => hn x hx hxl) hdv hne hg)
 · left
   have he:((B.erase 0).image (·-(b-a)))=C:=by
     rw [hBC,image_image]
     simp only [Function.comp_def, Nat.add_sub_cancel]
     exact image_id'
   have hcG0:C.gcd id ≠ 0:=by
     intro hz
     have hw:a ∈ C:=p10_tail_mem.mpr (by rwa [← hval])
     have hzero:=Finset.gcd_eq_zero_iff.mp hz a hw
     exact (Nat.ne_of_gt ha) hzero
   have hb12:=claim2_a12_shift h12 hc hval hd (by omega) hcd hpre
   have h:=(hP12 hG B (l-a) (b-a) b (by omega) ⟨hBzero,hBtop,hBT,hBg⟩ hb12).2
     (Or.inl (by rw [he]; omega))
   omega
def claim2 (hG:G) (hP12:P12) (hAFact:FactA) (h630:P6_30) (h10:P10):Claim2:=by
 intro A l a b c d hctx
 obtain ⟨H,hBF,hc,hrc,hd,hrd,hLa,hBgcd,hPgcd,hMa,hLb⟩:=hctx
 have h12:=H.2.2.2.2.1
 obtain ⟨_,_,_,_,ha,hb⟩:=h12
 have he:P10Tail A b = ((A.erase 0).erase a).image (·-b):=by
   unfold P10Tail
   congr 1
   ext x
   simp only [mem_filter,mem_erase]
   have hpos:=H.2.2.2.2.1.1
   have hab:=H.2.2.2.2.1.2.1
   exact ⟨fun ⟨hx,hxb⟩ => ⟨by omega,by omega,hx⟩,
     fun ⟨hxa,hx0,hx⟩ => ⟨hx,hb x hx hx0 hxa⟩⟩
 simpa only [NF,he] using claim2_core hG hP12 hAFact h630 h10 H hBF hBgcd hPgcd
   hc hrc hd hrd hLa hMa hLb
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
structure P10Origin (A C:Finset ℕ) (a α:ℕ):Prop where
 shift:C = P10Tail A (a+α)
 orig_small:A12 A a (a+α)
 orig_gen:GenI A a (a+α)
 pos:0<α
 neq:2*a≠a+α
 small:A12 C a (2*a)
 gen:GenA3 C a (2*a) α
private def p10_low_exact {A:Finset ℕ} {a1 a2 a3 a4:ℕ}
   (h0:0∈ A) (h12:A12 A a1 a2) (h3:a3∈ A) (h4:a4∈ A)
   (hc3:(A.filter (·<a3)).card=3) (hc4:(A.filter (·<a4)).card=4) :
   a2<a3 ∧ a3<a4 ∧ A.filter (·<a3)={0,a1,a2} ∧ A.filter (·<a4)={0,a1,a2,a3}:=by
 obtain ⟨ha1,ha12,hm1,hm2,hmn1,hmn2⟩:=h12
 have h23:a2<a3:=by
   by_contra! h
   have hsub:A.filter (·<a3) ⊆ {0,a1}:=by
     intro x hx
     obtain ⟨hxA,hx3⟩:=mem_filter.mp hx
     by_cases h0:x=0
     · simp [h0]
     by_cases h1:x=a1
     · simp [h1]
     have:=hmn2 x hxA h0 h1
     omega
   have hh:=(card_le_card hsub).trans card_le_two
   omega
 have h34:a3<a4:=by
   by_contra! h
   have hh:=card_le_card (show A.filter (·<a4) ⊆ A.filter (·<a3) from
     fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,by have:=(mem_filter.mp hx).2; omega⟩)
   omega
 have hm3:({0,a1,a2}:Finset ℕ).card=3:=by
   rw [card_insert_of_notMem,card_pair (by omega)]
   simp only [mem_insert,mem_singleton,not_or]; constructor <;> omega
 have hm4:({0,a1,a2,a3}:Finset ℕ).card=4:=by
   rw [card_insert_of_notMem,card_insert_of_notMem,card_pair (by omega)]
   · simp only [mem_insert,mem_singleton,not_or]; constructor <;> omega
   · simp only [mem_insert,mem_singleton,not_or]; exact ⟨by omega,by omega,by omega⟩
 refine ⟨h23,h34,?_,?_⟩
 · symm
   apply eq_of_subset_of_card_le _ (by omega)
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with h | h | h <;> rw [h] <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
 · symm
   apply eq_of_subset_of_card_le _ (by omega)
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with h | h | h | h <;> rw [h] <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
def p10_origin {A:Finset ℕ} {a1 a2 a3 a4:ℕ}
   (h0:0∈ A) (h12:A12 A a1 a2) (hI:GenI A a1 a2)
   (h3:a3∈ A) (h4:a4∈ A)
   (hc3:(A.filter (·<a3)).card=3) (hc4:(A.filter (·<a4)).card=4)
   (ha4:a4=a1+a3) (hne:a1+a3+a1≠a3+a2)
   (hg:∀ x∈ A,5≤(A.filter (·<x)).card →
     ∃ u∈ A,∃ v∈ A,a1<u ∧ u<v ∧ v<x ∧ x+a1=u+v) :
   P10Origin A (P10Tail A a2) a1 (a2-a1) ∧
     (R (P10Tail A a2)).card+5 ≤ (R A).card:=by
 let C:=P10Tail A a2
 let α:=a2-a1
 obtain ⟨h23,h34,he3,he4⟩:=p10_low_exact h0 h12 h3 h4 hc3 hc4
 have hbelow (x:ℕ) (hx:x∈ A) (hx4:x<a4):x∈({0,a1,a2,a3}:Finset ℕ):=by
   rw [← he4]; exact mem_filter.mpr ⟨hx,hx4⟩
 have h12':=h12
 obtain ⟨ha1,ha12,hm1,hm2,hmn1,hmn2⟩:=h12
 have ha3:a3=a1+a2:=by
   obtain ⟨u,hu,v,hv,huv,hs⟩:=mem_R.mp (hI a3 h3 (by omega) (by omega) (by omega))
   obtain ⟨hu0,huA⟩:=mem_erase.mp hu
   obtain ⟨hv0,hvA⟩:=mem_erase.mp hv
   have hum:u∈({0,a1,a2}:Finset ℕ):=he3 ▸ mem_filter.mpr ⟨huA,by omega⟩
   have hvm:v∈({0,a1,a2}:Finset ℕ):=he3 ▸ mem_filter.mpr ⟨hvA,by omega⟩
   simp only [mem_insert,mem_singleton] at hum hvm
   omega
 have halpha:a1+α=a2:=by omega
 have hCsmall (x:ℕ) (hx:x∈ C) (h:x<2*a1):x=0 ∨ x=a1:=by
   have hxA:x+a2∈ A:=p10_tail_mem.mp hx
   have hx':=hbelow _ hxA (by omega)
   simp only [mem_insert,mem_singleton] at hx'
   omega
 have hC1:a1∈ C:=p10_tail_mem.mpr (by rwa [← ha3])
 have hC2:2*a1∈ C:=p10_tail_mem.mpr (by rwa [show 2*a1+a2=a4 by omega])
 refine ⟨⟨by rw [halpha],by change A12 A a1 (a1+α); rwa [halpha],by change GenI A a1 (a1+α); rwa [halpha],by omega,
   by omega,⟨ha1,by omega,hC1,hC2,?_,?_⟩,?_⟩,
   p10_origin_gain h12' h0 h3 h4 h23 h34 hbelow (by omega)⟩
 · intro x hx hx0
   by_contra! hh
   have:=hCsmall x hx (by omega)
   omega
 · intro x hx hx0 hx1
   by_contra! hh
   have:=hCsmall x hx hh
   omega
 · intro x hx hx0 hx1 hx2
   have hxA:x+a2∈ A:=p10_tail_mem.mp hx
   have hxl:a4<x+a2:=by
     by_contra! hh
     have hxlt:x<2*a1:=by omega
     have:=hCsmall x hx hxlt
     omega
   have hrank:5≤(A.filter (·<x+a2)).card:=by
     have hsub:insert a4 (A.filter (·<a4)) ⊆ A.filter (·<x+a2):=by
       intro u hu
       rcases mem_insert.mp hu with rfl | h
       · exact mem_filter.mpr ⟨h4,hxl⟩
       · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hxl⟩
     have hh:=card_le_card hsub
     rw [card_insert_of_notMem (by simp),hc4] at hh
     omega
   obtain ⟨u,hu,v,hv,hu1,huv,hvx,hs⟩:=hg _ hxA hrank
   have hu2:=hmn2 u hu (by omega) (by omega)
   have hv2:=hmn2 v hv (by omega) (by omega)
   have huC:u-a2∈ C:=p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hu2])
   have hvC:v-a2∈ C:=p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hv2])
   refine ⟨by omega,mem_R.mpr ⟨u-a2,huC,v-a2,hvC,by omega,by omega⟩⟩
def p10_origin_card {A C:Finset ℕ} {a α:ℕ} (H:P10Origin A C a α) (h0:0∈ A) :
   C.card=A.card-2:=by
 have h12:=H.orig_small
 have hfilter:A.filter (a+α≤·) = A \ ({0,a}:Finset ℕ):=by
   ext x
   simp only [mem_filter, mem_sdiff,mem_insert,mem_singleton,not_or]
   exact ⟨fun ⟨hx,h⟩ => ⟨hx,by have:=H.pos; omega,by have:=H.pos; omega⟩,
     fun ⟨hx,hx0,hx1⟩ => ⟨hx,h12.2.2.2.2.2 x hx hx0 hx1⟩⟩
 have hs:({0,a}:Finset ℕ) ⊆ A:=by
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl
   · exact h0
   · exact h12.2.2.1
 rw [H.shift,p10_tail_card,hfilter,card_sdiff_of_subset hs,card_pair (by
   have h:=h12.1
   omega)]
def p10_origin_gcd {A C:Finset ℕ} {a α:ℕ} (H:P10Origin A C a α)
   (hA:A.gcd id=1) (hc:4≤C.card):C.gcd id=1:=by
 have hsmall:({0,a,2*a}:Finset ℕ).card ≤ 3:=by
   have h:=card_insert_le 0 ({a,2*a}:Finset ℕ)
   have hh:({a,2*a}:Finset ℕ).card≤2:=card_le_two
   omega
 obtain ⟨x,hx,hxout⟩:=exists_mem_notMem_of_card_lt_card
   (s:={0,a,2*a}) (t:=C) (by omega)
 simp only [mem_insert,mem_singleton,not_or] at hxout
 obtain ⟨hα,hR⟩:=H.gen x hx hxout.1 hxout.2.1 hxout.2.2
 obtain ⟨u,hu,v,hv,_,hs⟩:=mem_R.mp hR
 let g:=C.gcd id
 have hd (y:ℕ) (hy:y∈ C):g∣y:=gcd_dvd (f:=id) hy
 have hgα:g∣α:=by
   have hs':g∣x-α:=hs ▸ Nat.dvd_add (hd u hu) (hd v hv)
   have he:=Nat.dvd_sub (hd x hx) hs'
   rwa [show x-(x-α)=α by omega] at he
 have hga:=hd a H.small.2.2.1
 have hgab:g∣a+α:=Nat.dvd_add hga hgα
 have hh:g∣A.gcd id:=dvd_gcd (by
   intro y hy
   change g∣y
   by_cases hy0:y=0
   · simp [hy0]
   by_cases hy1:y=a
   · simpa [hy1] using hga
   have hy2:=H.orig_small.2.2.2.2.2 y hy hy0 hy1
   have hyC:y-(a+α)∈ C:=by rw [H.shift,p10_tail_mem,Nat.sub_add_cancel hy2]; exact hy
   have h:=Nat.dvd_add (hd _ hyC) hgab
   rwa [Nat.sub_add_cancel hy2] at h)
 rw [hA] at hh
 exact Nat.dvd_one.mp hh
def p10_origin_forbid5 {A C P:Finset ℕ} {a α:ℕ} (H:P10Origin A C a α)
   (hα:α=5) (hP:P⊆ C) (hlow:∀ x∈ C,x<6 → x∈ P)
   (hprof:1∈ P ∧ 6∈ P ∧ ∀ x∈ P,x<6 → x∈({0,1,2}:Finset ℕ)):False:=by
 have ha:a=1:=by
   have hp:=H.small.1
   have hm:=H.small.2.2.2.2.1 1 (hP hprof.1) (by decide)
   omega
 have hc:C=P10Tail A 6:=by simpa [ha,hα] using H.shift
 have h12:A12 A 1 6:=by simpa [ha,hα] using H.orig_small
 have hI:GenI A 1 6:=by simpa [ha,hα] using H.orig_gen
 exact p10_forbid_five hc h12 hI (hP hprof.2.1) (fun x hx ht => hprof.2.2 x (hlow x hx ht) ht)
def p10_origin_forbid3 {A C P:Finset ℕ} {a α:ℕ} (H:P10Origin A C a α)
   (hα:α=3) (hP:P⊆ C) (hlow:∀ x∈ C,x<5 → x∈ P)
   (hprof:2∈ P ∧ 5∈ P ∧ ∀ x∈ P,x<5 → x∈({0,2,4}:Finset ℕ)):False:=by
 have ha:a=2:=by
   have hpos:=H.small.1
   have hm:=H.small.2.2.2.2.1 2 (hP hprof.1) (by decide)
   by_contra hne
   have hma:=H.small.2.2.1
   have hh:=hprof.2.2 a (hlow a hma (by omega)) (by omega)
   simp only [mem_insert,mem_singleton] at hh
   omega
 have hc:C=P10Tail A 5:=by simpa [ha,hα] using H.shift
 have h12:A12 A 2 5:=by simpa [ha,hα] using H.orig_small
 have hI:GenI A 2 5:=by simpa [ha,hα] using H.orig_gen
 exact p10_forbid_three hc h12 hI (hP hprof.2.1) (fun x hx ht => hprof.2.2 x (hlow x hx ht) ht)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def P10ExtendSeven:Prop :=
 ∀ (A:Finset ℕ) (a n:ℕ), A12 A a (2*a) → A.card=7 → 0∈ A → 10∈ A → 11∈ A →
   (∀ x∈ A,x≤11) → 14≤n → 18≤(R (insert n A)).card
def p10_last (h2:P2_1) (h6:P6) (h7:P10ExtendSeven)
   {A C:Finset ℕ} {a α l:ℕ} (H:P10Origin A C a α)
   (hk:8≤C.card) (h0:0∈ C) (hTop:l∈ C) (hlarge:2*C.card≤l+2)
   (hT:Top2 (C.erase l)) :
   3*C.card-6≤(R C).card:=by
 let P:=C.erase l
 have hpC:P⊆C:=erase_subset _ _
 have hp:P.card+1=C.card:=by dsimp [P]; rw [card_erase_of_mem hTop]; omega
 have hC:insert l P=C:=insert_erase hTop
 have hn:2*P.card≤l:=by omega
 have hT':Top2 P:=hT
 have hP0:0∈ P:=mem_erase.mpr ⟨by omega,h0⟩
 have h12:A12 P a (2*a):=by
   have hP:P=C.filter (·≤2*P.card-3):=by
     ext x
     simp only [P,mem_erase,mem_filter]
     exact ⟨fun ⟨hx,hm⟩ => ⟨hm,hT'.2.2 x (mem_erase.mpr ⟨hx,hm⟩)⟩,
       fun ⟨hm,hx⟩ => ⟨by change x≤2*P.card-3 at hx; omega,hm⟩⟩
   rw [hP]
   exact p10_prefix_a12 H.small (by rw [← hP]; omega)
 by_cases he:P.card=7
 · obtain ⟨h10,h11,hB⟩:=hT'
   rw [he] at h10 h11 hB
   have h:=h7 P a l h12 he hP0 h10 h11 hB (by omega)
   rw [hC] at h
   omega
 have hGen:GenA3 P a (2*a) α:=by
   intro x hx h0' h1' h2'
   obtain ⟨hα,hr⟩:=H.gen x (hpC hx) h0' h1' h2'
   obtain ⟨y,hy,z,hz,hn',hh⟩:=mem_R.mp hr
   have hPbound:=hT'.2.2 x hx
   exact ⟨hα,mem_R.mpr ⟨y,mem_erase.mpr ⟨by omega,hy⟩,
     z,mem_erase.mpr ⟨by omega,hz⟩,hn',hh⟩⟩
 obtain ⟨hbound,hex⟩:=h2 P a (2*a) α (by omega) hP0 hT' h12 rfl H.pos H.neq hGen
 by_cases heq:(R P).card=3*P.card-7
 · obtain ⟨hP,hα⟩:=hex heq
   exact False.elim (p10_origin_forbid5 H hα hpC
     (fun x hx ht => mem_erase.mpr ⟨by omega,hx⟩)
     (by
       rw [hP]
       refine ⟨by decide,by decide,?_⟩
       intro x hx hx'
       simp only [mem_insert,mem_singleton] at hx ⊢
       omega))
 by_cases heq':(R P).card=3*P.card-6
 · have h:=h6 P a (2*a) l (by omega) hP0 hT' heq' hn h12 rfl
   rw [hC] at h
   omega
 have h:=card_R_insert_max P l (fun x hx => by have:=hT'.2.2 x hx; omega) (by omega)
 rw [hC] at h
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def pairSums:List ℕ → List ℕ
 | [] => []
 | a :: as => ((as.filter (· != a)).map (a + ·)) ++ pairSums as
private def mem_pairSums {xs:List ℕ} {t:ℕ} :
   t ∈ pairSums xs ↔ ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ x + y = t:=by
 induction xs with
 | nil => simp [pairSums]
 | cons a xs ih =>
   rw [pairSums, List.mem_append, ih, List.mem_map]
   constructor
   · rintro (⟨y,hy,rfl⟩ | ⟨x,hx,y,hy,hne,rfl⟩)
     · have hy':=List.mem_filter.mp hy
       exact ⟨a,by simp,y,List.mem_cons_of_mem _ hy'.1,by
         intro h; subst a; simpa using hy'.2, rfl⟩
     · exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,hne,rfl⟩
   · rintro ⟨x,hx,y,hy,hne,he⟩
     rcases List.mem_cons.mp hx with rfl | hx
     · have hy':=(List.mem_cons.mp hy).resolve_left (Ne.symm hne)
       exact Or.inl ⟨y, List.mem_filter.mpr ⟨hy', by simpa using hne.symm⟩, he⟩
     · rcases List.mem_cons.mp hy with rfl | hy
       · exact Or.inl ⟨x,List.mem_filter.mpr ⟨(List.mem_cons.mp hx).resolve_left hne,by simpa using hne⟩,by rwa [add_comm]⟩
       · exact Or.inr ⟨x,hx,y,hy,hne,he⟩
private def pack:List ℕ → ℕ
 | [] => 0
 | a :: as => (1 <<< a) ||| pack as
private def testBit_pack {l:List ℕ} {t:ℕ}:(pack l).testBit t ↔ t ∈ l:=by
 induction l with
 | nil => simp [pack]
 | cons a as ih =>
   rw [pack, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
   simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
     decide_eq_true_eq]
   constructor
   · rintro (⟨hle, hsub⟩ | hm)
     · exact Or.inl (by omega)
     · exact Or.inr hm
   · rintro (hEq | hm)
     · subst t
       exact Or.inl ⟨le_rfl, Nat.sub_self _⟩
     · exact Or.inr hm
def T3_fast_card (cap:ℕ) (A:Finset ℕ):ℕ :=
 let mask:=pack (pairSums ((List.range cap).filter (fun s ↦ decide (s ∈ A))))
 ((range cap).filter (fun s ↦ mask.testBit s)).card
def T3_fast_card_eq (cap:ℕ) (A:Finset ℕ) (hA:∀ s ∈ A, s < cap) (hcap:∀ s ∈ R A, s < cap) :
   T3_fast_card cap A = (R A).card:=by
 unfold T3_fast_card
 dsimp only
 congr 1
 ext s
 have hmem (x:ℕ):x ∈ (List.range cap).filter (fun s ↦ decide (s ∈ A)) ↔ x ∈ A:=by
   simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
   exact ⟨And.right, fun h ↦ ⟨hA x h, h⟩⟩
 simp only [mem_filter, mem_range, testBit_pack, mem_pairSums, hmem, mem_R]
 exact ⟨And.right, fun h ↦ ⟨hcap s (mem_R.mpr h),h⟩⟩
def T3_fast_card_eq_of_bound {cap b:ℕ} {A:Finset ℕ}
   (hb:∀ a ∈ A, a ≤ b) (hcb:2*b < cap) :
   T3_fast_card cap A = (R A).card:=by
 apply T3_fast_card_eq
 · intro s hs
   have:=hb s hs
   omega
 intro s hs
 obtain ⟨x,hx,y,hy,_,rfl⟩:=mem_R.mp hs
 have:=hb x hx
 have:=hb y hy
 omega
end OMA.FL.S2
namespace OMA.FL
open Finset
def T3_append_fresh_card {A:Finset ℕ} {l n:ℕ} (hAn:∀ x ∈ A, x ≤ l)
   (hn:2 * l ≤ n) (hl:0 < l) :
   (R A).card + A.card ≤ (R (insert n A)).card:=by
 let E:=A.image (n + ·)
 have hcard:E.card = A.card:=Finset.card_image_of_injective A (fun x y h ↦
   Nat.add_left_cancel h)
 have hdisj:Disjoint (R A) E:=by
   rw [Finset.disjoint_left]
   intro z hz hzE
   obtain ⟨x, hx, y, hy, hxy, hs⟩:=mem_R.mp hz
   obtain ⟨w, _, rfl⟩:=Finset.mem_image.mp hzE
   have hxl:=hAn x hx
   have hyl:=hAn y hy
   omega
 have hsub:R A ∪ E ⊆ R (insert n A):=by
   intro z hz
   rcases Finset.mem_union.mp hz with h | h
   · exact R_mono (Finset.subset_insert _ _) h
   · obtain ⟨x, hx, rfl⟩:=Finset.mem_image.mp h
     exact mem_R.mpr ⟨n, Finset.mem_insert_self .., x, Finset.mem_insert_of_mem hx,
       by have:=hAn x hx; omega, rfl⟩
 have h:=Finset.card_le_card hsub
 simpa [Finset.card_union_of_disjoint hdisj, hcard] using h
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
def p10_case1_size10 {A:Finset ℕ} {n m:ℕ}
   (hcard:A.card = 7) (h0:0 ∈ A) (h10:10 ∈ A) (h11:11 ∈ A)
   (hbound:∀ x ∈ A, x ≤ 11) (hm0:0 < m) (hm:m ∈ A) (hm2:2 * m ∈ A)
   (hsmallest:∀ x ∈ A, x = 0 ∨ x = m ∨ 2 * m ≤ x)
   (hn:14 ≤ n) :
   18 ≤ (R (insert n A)).card:=by
 by_cases hn':n ≤ 21
 · let I:=((A.erase 11).erase 10).erase 0
   have h10':10 ∈ A.erase 11:=Finset.mem_erase.mpr ⟨by decide, h10⟩
   have h0':0 ∈ (A.erase 11).erase 10 :=
     Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h0⟩⟩
   have hIcard:I.card = 4:=by
     dsimp [I]
     rw [Finset.card_erase_of_mem h0', Finset.card_erase_of_mem h10',
       Finset.card_erase_of_mem h11, hcard]
   have hI:I ⊆ Finset.Icc 1 9:=by
     intro x hx
     obtain ⟨hx0, hx⟩:=Finset.mem_erase.mp hx
     obtain ⟨hx10, hx⟩:=Finset.mem_erase.mp hx
     obtain ⟨hx11, hx⟩:=Finset.mem_erase.mp hx
     have hxle:=hbound x hx
     exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
   have hA:insert 11 (insert 10 (insert 0 I)) = A:=by
     dsimp [I]
     rw [Finset.insert_erase h0', Finset.insert_erase h10', Finset.insert_erase h11]
   have table:∀ B ∈ (Finset.Icc 1 9).powersetCard 4,
       let C:=insert 11 (insert 10 (insert 0 B))
       ∀ x ∈ Finset.Icc 1 5, x ∈ C → 2 * x ∈ C →
         (∀ y ∈ C, y = 0 ∨ y = x ∨ 2 * x ≤ y) →
         ∀ j ∈ Finset.Icc 14 21, 18 ≤ T3_fast_card 43 (insert j C):=by decide +kernel
   have hmb:=hbound _ hm2
   have hc:=table I (Finset.mem_powersetCard.mpr ⟨hI, hIcard⟩)
   simp only [hA] at hc
   have hh:=hc m (Finset.mem_Icc.mpr ⟨hm0, by omega⟩) hm hm2 hsmallest n
     (Finset.mem_Icc.mpr ⟨hn, hn'⟩)
   have hB:∀ x ∈ insert n A, x≤21:=by
     intro x hx
     rcases mem_insert.mp hx with rfl | h
     · exact hn'
     · have:=hbound x h
       omega
   rwa [T3_fast_card_eq_of_bound hB (by decide)] at hh
 · have h:=T3_append_fresh_card (l:=11) (n:=n) hbound (by omega) (by decide)
   have hR:=card_R_ge A (by omega)
   omega
def p10_extend_seven:P10ExtendSeven:=by
 intro A a n h12 hc h0 h10 h11 hbound hn
 refine p10_case1_size10 hc h0 h10 h11 hbound h12.1 h12.2.2.1 h12.2.2.2.1 ?_ hn
 intro x hx
 by_cases h0:x=0
 · exact Or.inl h0
 by_cases h1:x=a
 · exact Or.inr (Or.inl h1)
 exact Or.inr (Or.inr (h12.2.2.2.2.2 x hx h0 h1))
end OMA.FL.S2
namespace OMA.FL
open Finset
def overlap_bounded {P S O:Finset ℕ} {u w:ℕ}
   (hP:∀ p ∈ P, p ≤ w) (hS:∀ s ∈ S, u ≤ s)
   (hPoutside:∀ p ∈ P, p ∉ O → p < u)
   (hSoutside:∀ s ∈ S, s ∉ O → w < s) :
   R P ∩ R S ⊆ R O:=by
 intro n hn
 by_contra hnO
 obtain ⟨⟨p,hp,q,hq,hpq,heP⟩, ⟨s,hs,t,ht,hst,heS⟩⟩ :=
   (mem_inter.mp hn).imp mem_R.mp mem_R.mp
 have hPsmall:n < u + w:=by
   by_cases ho:p ∈ O
   · have hqo:q ∉ O:=fun hqo => hnO (mem_R.mpr ⟨p,ho,q,hqo,hpq,heP⟩)
     have:=hP p hp
     have:=hPoutside q hq hqo
     omega
   · have:=hP q hq
     have:=hPoutside p hp ho
     omega
 by_cases ho:s ∈ O
 · have hto:t ∉ O:=fun hto => hnO (mem_R.mpr ⟨s,ho,t,hto,hst,heS⟩)
   have:=hS s hs
   have:=hSoutside t ht hto
   omega
 · have:=hS t ht
   have:=hSoutside s hs ho
   omega
def overlap_three_sums (u v w:ℕ) :
   (R {u,v,w}).card ≤ 3:=by
 have hs:R {u,v,w} ⊆ {u+v,u+w,v+w}:=by
   intro n hn
   obtain ⟨a,ha,b,hb,hab,rfl⟩:=mem_R.mp hn
   simp only [mem_insert, mem_singleton] at ha hb ⊢
   rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
     simp_all [Nat.add_comm]
 exact (card_le_card hs).trans (card_insert_le _ _ |>.trans (by
   have h:=card_insert_le (u+w) ({v+w}:Finset ℕ)
   simp only [card_singleton] at h
   omega))
def union_sum_count {A P S:Finset ℕ}
   (hP:P ⊆ A) (hS:S ⊆ A) (hmax:(R P ∩ R S).card ≤ 3) :
   (R P).card + (R S).card ≤ (R A).card + 3:=by
 have h:=card_union_add_card_inter (R P) (R S)
 have hsub:=card_le_card (union_subset (R_mono hP) (R_mono hS))
 omega
end OMA.FL
namespace OMA.FL
open Finset
def T1_prefix_window {A:Finset ℕ} {t w:ℕ}
   (ht:lowCount A t = t) (hu:2*t ∈ A) (hv:2*t+1 ∈ A) (hw:w ∈ A)
   (hwcase:w = 2*t+2 ∨ w = 2*t+3 ∧ 2*t+2 ∉ A) :
   (A.filter (· ≤ w)).card = t+3 ∧
   ∀ p ∈ A, 2*t ≤ p → p ≤ w → p ∈ ({2*t,2*t+1,w}:Finset ℕ):=by
 have hwlo:2*t+2 ≤ w:=by omega
 have hclass:∀ p ∈ A, 2*t ≤ p → p ≤ w → p ∈ ({2*t,2*t+1,w}:Finset ℕ):=by
   intro p hp hlo hhi
   simp only [mem_insert, mem_singleton]
   rcases hwcase with h | ⟨h,hn⟩
   · omega
   · have hne:p ≠ 2*t+2:=fun e => hn (e ▸ hp)
     omega
 refine ⟨?_,hclass⟩
 have heq:A.filter (· ≤ w) = A.filter (· < 2*t) ∪ {2*t,2*t+1,w}:=by
   ext p
   simp only [mem_filter,mem_union]
   constructor
   · rintro ⟨hp,hp'⟩
     by_cases h:p < 2*t
     · exact Or.inl ⟨hp,h⟩
     · exact Or.inr (hclass p hp (by omega) hp')
   · rintro (⟨hp,hp'⟩ | hp)
     · exact ⟨hp,by omega⟩
     · simp only [mem_insert,mem_singleton] at hp
       rcases hp with rfl | rfl | rfl
       · exact ⟨hu,by omega⟩
       · exact ⟨hv,by omega⟩
       · exact ⟨hw,by omega⟩
 have hdis:Disjoint (A.filter (· < 2*t)) ({2*t,2*t+1,w}:Finset ℕ):=by
   apply disjoint_left.mpr
   intro x hx hy
   have hxl:=(mem_filter.mp hx).2
   simp only [mem_insert,mem_singleton] at hy
   omega
 have hcard:({2*t,2*t+1,w}:Finset ℕ).card = 3:=by
   rw [card_insert_of_notMem, card_pair (by omega)]
   simp only [mem_insert,mem_singleton,not_or]
   omega
 rw [heq, card_union_of_disjoint hdis, hcard]
 exact congrArg (· + 3) ht
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
def p10_ld_of_count {A:Finset ℕ} {l:ℕ}
   (h0:0 ∈ A) (hl:l ∈ A) (hb:∀ x ∈ A,x ≤ l)
   (hd:LocallyDense A) (hsize:2*A.card ≤ l+2):LD A l:=by
 refine ⟨?_,hsize⟩
 intro x hx hx0 hxl
 let C:=A.filter (·<x)
 have hC:1 ≤ C.card:=card_pos.mpr ⟨0,mem_filter.mpr ⟨h0,by omega⟩⟩
 have hxl':=hb x hx
 have hsub:C⊆(A.erase x).erase l:=by
   intro z hz
   obtain ⟨hzA,hzx⟩:=mem_filter.mp hz
   exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hzA⟩⟩
 have hc2:=card_le_card hsub
 rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hxl,hl⟩),card_erase_of_mem hx] at hc2
 have hs:=hd C.card hC (by omega)
 by_contra! h
 have hlt:=card_le_card (show A.filter (·<2*C.card) ⊆ C from fun z hz =>
   mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans_le h⟩)
 omega
private def p10_small_extra {A C P:Finset ℕ} {a t w:ℕ}
   (H:P10Origin A C a 1) (ht:t=2) (hw:w=7)
   (hP:P=C.filter (· ≤ w)) (he:P={0,2,4,5,7})
   (hd:LocallyDense (P10Tail C (2*t))) (hcs:3*(C.card-t)-6 ≤ (R (C.filter (2*t ≤ ·))).card)
   (hk:8 ≤ C.card):3*C.card-6 ≤ (R C).card:=by
 have hsmall (x:ℕ):x ∈ C → x ≤ 7 → x ∈ ({0,2,4,5,7}:Finset ℕ):=by
   intro hx hxl
   rw [← he,hP]
   exact mem_filter.mpr ⟨hx,by omega⟩
 have hmem (x:ℕ) (hx:x ∈ ({0,2,4,5,7}:Finset ℕ)):x ∈ C:=by
   rw [← he,hP] at hx
   exact (mem_filter.mp hx).1
 have ha:a=2:=by
   have ha0:=H.small.1
   have ha2:=H.small.2.2.2.2.1 2 (hmem 2 (by decide)) (by decide)
   have hh:=hsmall a H.small.2.2.1 (by omega)
   simp only [mem_insert,mem_singleton] at hh
   omega
 have h8:8 ∈ C:=by
   by_contra h8
   have h9:9 ∈ C:=by
     by_contra h9
     have hD:=hd 3 (by omega) (by
       rw [p10_tail_card]
       have hc:=card_le_card (show ({4,5,7}:Finset ℕ) ⊆ C.filter (2*t ≤ ·) from by
         intro x hx
         simp only [mem_insert,mem_singleton] at hx
         rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨hmem _ (by decide),by omega⟩)
       have hbelow:(C.filter (·<2*t)).card ≤ 2:=by
         have hs:C.filter (·<2*t) ⊆ {0,2}:=by
           intro x hx
           have hh:=hsmall x (mem_filter.mp hx).1 (by have:=(mem_filter.mp hx).2; omega)
           simp only [mem_insert,mem_singleton] at hh ⊢
           have:=(mem_filter.mp hx).2
           omega
         exact (card_le_card hs).trans card_le_two
       have hsum:(C.filter (·<2*t)).card+(C.filter (2*t ≤ ·)).card=C.card:=by
         rw [← card_union_of_disjoint]
         · congr 1
           ext x
           simp only [mem_filter,mem_union]
           by_cases h:x ∈ C <;> simp [h] <;> omega
         · rw [disjoint_left]
           intro x hx hy
           have:=(mem_filter.mp hx).2
           have:=(mem_filter.mp hy).2
           omega
       omega)
     change 4 ≤ ((P10Tail C (2*t)).filter (· < 6)).card at hD
     have hsub:(P10Tail C (2*t)).filter (·<6) ⊆ {0,1,3}:=by
       intro x hx
       obtain ⟨hxT,hx6⟩:=mem_filter.mp hx
       have hxC:=p10_tail_mem.mp hxT
       have hxl:x+2*t ≤ 7:=by
         by_contra! h
         have hh:x+2*t=8 ∨ x+2*t=9:=by omega
         rcases hh with h | h
         · exact h8 (h ▸ hxC)
         · exact h9 (h ▸ hxC)
       have hh:=hsmall _ hxC hxl
       simp only [mem_insert,mem_singleton] at hh ⊢
       omega
     have hh:=card_le_card hsub
     have hcard:({0,1,3}:Finset ℕ).card=3:=by decide
     rw [hcard] at hh
     omega
   obtain ⟨_,hR⟩:=H.gen 9 h9 (by omega) (by omega) (by omega)
   obtain ⟨x,hx,y,hy,hxy,hs⟩:=mem_R.mp hR
   have hxl:x ≤ 7:=by
     by_contra! h
     exact h8 (show x=8 by omega ▸ hx)
   have hyl:y ≤ 7:=by
     by_contra! h
     exact h8 (show y=8 by omega ▸ hy)
   have hx':=hsmall x hx hxl
   have hy':=hsmall y hy hyl
   simp only [mem_insert,mem_singleton] at hx' hy'
   omega
 let E:Finset ℕ:={2,4,5,6,7,8}
 have hE:E⊆R C:=by
   intro x hx
   simp only [E,mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
   · exact mem_R.mpr ⟨0,hmem _ (by decide),2,hmem _ (by decide),by decide,by decide⟩
   · exact mem_R.mpr ⟨0,hmem _ (by decide),4,hmem _ (by decide),by decide,by decide⟩
   · exact mem_R.mpr ⟨0,hmem _ (by decide),5,hmem _ (by decide),by decide,by decide⟩
   · exact mem_R.mpr ⟨2,hmem _ (by decide),4,hmem _ (by decide),by decide,by decide⟩
   · exact mem_R.mpr ⟨0,hmem _ (by decide),7,hmem _ (by decide),by decide,by decide⟩
   · exact mem_R.mpr ⟨0,hmem _ (by decide),8,h8,by decide,by decide⟩
 have hn:∀ x ∈ E,x ∉ R (C.filter (2*t ≤ ·)):=by
   intro x hx hr
   obtain ⟨y,hy,z,hz,hyz,h⟩:=mem_R.mp hr
   have hy':=(mem_filter.mp hy).2
   have hz':=(mem_filter.mp hz).2
   simp only [E,mem_insert,mem_singleton] at hx
   omega
 have h:=p10_subset_and_new (filter_subset (2*t ≤ ·) C) hE hn
 have hEc:E.card=6:=by decide
 omega
def p10_interior (h7:P7)
   {A C:Finset ℕ} {a α t w:ℕ} (H:P10Origin A C a α)
   (hk:8 ≤ C.card) (h0:0 ∈ C) (h0t:1 ≤ t) (ht:t+3<C.card)
   (hlow:lowCount C t=t) (hu:2*t ∈ C) (hv:2*t+1 ∈ C) (hw:w ∈ C)
   (hwcase:w=2*t+2 ∨ w=2*t+3 ∧ 2*t+2 ∉ C)
   (hs:(C.filter (2*t ≤ ·)).card=C.card-t)
   (hd:LocallyDense (P10Tail C (2*t)))
   (hcs:3*(C.card-t)-6 ≤ (R (C.filter (2*t ≤ ·))).card) :
   3*C.card-6 ≤ (R C).card:=by
 let P:=C.filter (· ≤ w)
 obtain ⟨hc,hov⟩:=T1_prefix_window hlow hu hv hw hwcase
 change P.card=t+3 at hc
 have htW:2*t+2 ≤ w ∧ w ≤ 2*t+3:=by rcases hwcase with h | h <;> omega
 have hp:Top7 P w:=by
   refine ⟨?_,?_,mem_filter.mpr ⟨hw,le_rfl⟩,?_,fun x hx => (mem_filter.mp hx).2,?_⟩
   · rw [hc,show 2*(t+3)-6=2*t by omega]
     exact mem_filter.mpr ⟨hu,by omega⟩
   · rw [hc,show 2*(t+3)-5=2*t+1 by omega]
     exact mem_filter.mpr ⟨hv,by omega⟩
   · omega
   · intro x hx hx'
     obtain ⟨hxC,hxw⟩:=mem_filter.mp hx
     have hm:=hov x hxC (by omega) hxw
     simp only [mem_insert,mem_singleton] at hm
     omega
 have hP0:0 ∈ P:=mem_filter.mpr ⟨h0,by omega⟩
 have hA12:A12 P a (2*a):=p10_prefix_a12 (b:=w) H.small (show 3 ≤ P.card by omega)
 have hGen:GenA3 P a (2*a) α:=p10_prefix_gen H.gen
 obtain ⟨hPr,hEx⟩:=h7 P w a (2*a) α (by omega) hP0 hp hA12 rfl H.pos H.neq hGen
 by_cases heq:(R P).card=3*P.card-7
 · rcases hEx heq with ⟨he,hα|hα⟩ | ⟨he,hα⟩
   · have hcard:P.card=5:=by rw [he]; decide
     have h7mem:7 ∈ P:=by rw [he]; decide
     have hw7:w=7:=by
       have hwl:=(mem_filter.mp h7mem).2
       have hwP:w ∈ P:=mem_filter.mpr ⟨hw,le_rfl⟩
       rw [he] at hwP
       simp only [mem_insert,mem_singleton] at hwP
       omega
     rw [hα] at H
     exact p10_small_extra H (by omega) hw7 rfl he hd hcs hk
   · exact False.elim (p10_origin_forbid3 (P:=P) H hα (filter_subset _ _)
       (fun x hx ht => mem_filter.mpr ⟨hx,by
         have h7':7 ∈ P:=by rw [he]; decide
         have:=(mem_filter.mp h7').2
         omega⟩)
       (by
         rw [he]
         refine ⟨by decide,by decide,?_⟩
         intro x hx hx'
         simp only [mem_insert,mem_singleton] at hx ⊢
         omega))
   · exact False.elim (p10_origin_forbid5 (P:=P) H hα (filter_subset _ _)
       (fun x hx ht => mem_filter.mpr ⟨hx,by
         have h8:8 ∈ P:=by rw [he]; decide
         have:=(mem_filter.mp h8).2
         omega⟩)
       (by
         rw [he]
         refine ⟨by decide,by decide,?_⟩
         intro x hx hx'
         simp only [mem_insert,mem_singleton] at hx ⊢
         omega))
 have hOvl:(R P ∩ R (C.filter (2*t ≤ ·))).card ≤ 3:=by
   apply (card_le_card (overlap_bounded (O:={2*t,2*t+1,w}) (u:=2*t) (w:=w)
     (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2)
     ?_ ?_)).trans (overlap_three_sums ..)
   · intro x hx hno
     obtain ⟨hxC,hxw⟩:=mem_filter.mp hx
     by_contra! hh
     exact hno (hov x hxC hh hxw)
   · intro x hx hno
     obtain ⟨hxC,hxt⟩:=mem_filter.mp hx
     by_contra! hh
     exact hno (hov x hxC hxt hh)
 have hpSub:P⊆C:=filter_subset _ _
 have hSum:=union_sum_count hpSub (filter_subset (2*t ≤ ·) C) hOvl
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def p10_last_top {C:Finset ℕ} {t l:ℕ}
   (hk:t+3=C.card) (hLarge:2*C.card≤l+2)
   (hTop:l∈ C) (hu:2*t∈ C) (hv:2*t+1∈ C)
   (hs:(C.filter (2*t≤·)).card=C.card-t):Top2 (C.erase l):=by
 let S:=C.filter (2*t≤·)
 have h3:({2*t,2*t+1,l}:Finset ℕ).card=3:=by
   rw [card_insert_of_notMem,card_pair (by omega)]
   simp only [mem_insert,mem_singleton,not_or]
   exact ⟨by omega,by omega⟩
 have hSc:S.card=C.card-t:=hs
 have he:({2*t,2*t+1,l}:Finset ℕ)=S:=by
   apply eq_of_subset_of_card_le _ (by omega)
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl | rfl
   · exact mem_filter.mpr ⟨hu,by omega⟩
   · exact mem_filter.mpr ⟨hv,by omega⟩
   · exact mem_filter.mpr ⟨hTop,by omega⟩
 have hC:(C.erase l).card=C.card-1:=card_erase_of_mem hTop
 have hu':2*t=2*(C.erase l).card-4:=by omega
 have hv':2*t+1=2*(C.erase l).card-3:=by omega
 refine ⟨hu' ▸ mem_erase.mpr ⟨by omega,hu⟩,hv' ▸ mem_erase.mpr ⟨by omega,hv⟩,?_⟩
 intro x hx
 obtain ⟨hn,hxC⟩:=mem_erase.mp hx
 by_contra! h
 have hS:x∈ S:=mem_filter.mpr ⟨hxC,by omega⟩
 rw [← he] at hS
 simp only [mem_insert,mem_singleton] at hS
 omega
def p10_of_seven (hP4:P4) (hP2:P2_1) (hP7:P7) (hP6:P6) (hSeven:P10ExtendSeven):P10:=by
 intro A l a1 a2 a3 a4 H _ h3 hc3 h4 hc4 _ _ hlarge hsec hsum hne hgen
 obtain ⟨hk,⟨h0,hTop,hbound,hgcd⟩,_,_,h12,hI,hM⟩:=H
 let C:=P10Tail A a2
 let L:=l-a2
 obtain ⟨Ho,hgain⟩:=p10_origin h0 h12 hI h3 h4 hc3 hc4 hsum hne hgen
 have hcard:C.card=A.card-2:=p10_origin_card Ho h0
 have h8:8≤C.card:=by omega
 have ha2l:=hbound a2 h12.2.2.2.1
 have hL:L∈ C:=p10_tail_mem.mpr (by dsimp [L]; rwa [Nat.sub_add_cancel ha2l])
 have hC0:0∈ C:=p10_tail_mem.mpr (by simpa using h12.2.2.2.1)
 have hCb:∀ x∈ C,x≤L:=by
   intro x hx
   have hh:=hbound _ (p10_tail_mem.mp hx)
   dsimp [L]
   omega
 have hCL:2*C.card≤L+2:=by dsimp [L]; omega
 have hCs:SecondMaxLt C L (2*C.card-4):=by
   intro x hx hn
   have hh:=hsec (x+a2) (p10_tail_mem.mp hx) (by dsimp [L] at hn; omega)
   omega
 have hCN:Normal C L:=⟨hC0,hL,hCb,p10_origin_gcd Ho hgcd (by omega)⟩
 have hCM:HMax C L:=p10_coverage_tail hbound ha2l hM
 have hC:3*C.card-6≤(R C).card:=by
   by_cases hd:LocallyDense C
   · exact hP4 C L (by omega) hCN (p10_ld_of_count hC0 hL hCb hd hCL) hCM
   obtain ⟨t,ht1,ht,hu,hv,hlo,hx,hs,hDense⟩:=descent C L hL hCb (by omega) hCs hd
   by_cases hlast:t+3=C.card
   · exact p10_last hP2 hP6 hSeven Ho h8 hC0 hL hCL (p10_last_top hlast hCL hL hu hv hs)
   have ht':t+3<C.card:=by omega
   let S:=P10Tail C (2*t)
   have hSc:S.card=C.card-t:=(p10_tail_card (A:=C) (s:=2*t)).trans hs
   have huL:=hCb _ hu
   have hS0:0∈ S:=p10_tail_mem.mpr (by simpa using hu)
   have hS1:1∈ S:=p10_tail_mem.mpr (by simpa [Nat.add_comm] using hv)
   have hSTop:L-2*t∈ S:=p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel huL])
   have hSb:∀ x∈ S,x≤L-2*t:=by
     intro x hx
     have hh:=hCb _ (p10_tail_mem.mp hx)
     omega
   have hSN:Normal S (L-2*t):=⟨hS0,hSTop,hSb,Nat.dvd_one.mp (gcd_dvd (f:=id) hS1)⟩
   have hSL:2*S.card≤L-2*t+2:=by omega
   have hSM:HMax S (L-2*t):=p10_coverage_tail hCb huL hCM
   have hS:=hP4 S (L-2*t) (by omega) hSN (p10_ld_of_count hS0 hSTop hSb hDense hSL) hSM
   rw [show (R S).card=(R (C.filter (2*t≤·))).card from p10_tail_Rcard,hSc] at hS
   by_cases hmem:2*t+2∈ C
   · exact p10_interior hP7 Ho h8 hC0 ht1 ht' hlo hu hv hmem (Or.inl rfl) hs hDense hS
   · exact p10_interior hP7 Ho h8 hC0 ht1 ht' hlo hu hv ((hx ht').resolve_left hmem)
       (Or.inr ⟨rfl,hmem⟩) hs hDense hS
 change (R C).card+5≤(R A).card at hgain
 omega
def p10 (hP4:P4) (hP2:P2_1) (hP7:P7) (hP6:P6):P10 :=
 p10_of_seven hP4 hP2 hP7 hP6 p10_extend_seven
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
private def thin_top_forbidden {A:Finset ℕ} {L w r:ℕ}
   (hmax:∀ x ∈ A, x ≤ L) (hL:L ∈ A) (hHM:HMax A L)
   (hw:w ∈ A) (hlarge:w+6 < L)
   (hT:L-3 ∈ A) (hT':L-6 ∈ A)
   (_hr:r=0 ∨ r=1) (hwR:w%3=r) (hLR:L%3=1-r)
   (hclass:∀ x ∈ A, (x%3=r ∧ x ≤ w) ∨ x%3=1-r):False:=by
 have hsub:{L,L-3,L-6}⊆A.filter (w < ·):=by
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl | rfl
   · exact mem_filter.mpr ⟨hL,by omega⟩
   · exact mem_filter.mpr ⟨hT,by omega⟩
   · exact mem_filter.mpr ⟨hT',by omega⟩
 have hc:=card_le_card hsub
 rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
   card_pair (by omega)] at hc
 obtain ⟨a,ha,b,hb,_,hs⟩:=mem_R.mp (hHM w hw hc)
 obtain ⟨han,ha⟩:=mem_erase.mp ha
 obtain ⟨hbn,hb⟩:=mem_erase.mp hb
 have haL:=hmax _ ha
 have hbL:=hmax _ hb
 rcases hclass _ ha with ⟨hra,hra'⟩ | hra <;>
   rcases hclass _ hb with ⟨hrb,hrb'⟩ | hrb <;> omega
def p4 (hF:F):P4:=by
 intro A l hk hN hD hHM
 obtain ⟨hbound,he⟩:=hF A l hk hN hD
 by_contra! hn
 have hReq:(R A).card=3*A.card-7:=by omega
 let k:=A.card
 let w:=k-3
 have hLarge:2*k ≤ l+2:=hD.2
 rcases he hReq with ⟨hmod,hshape⟩ | ⟨hmod,hshape⟩
 · change k%3=0 at hmod
   change A=(range (k-2)).filter (·%3=0)∪(Icc 1 (2*k-2)).filter (·%3=1) at hshape
   have hkk:6 ≤ k:=by
     by_contra! h
     have h3:k=3:=by change 3 ≤ k at hk; omega
     have hA:A={0,1,4}:=by rw [hshape,h3]; decide
     have hR:(R A).card=3:=by rw [hA]; decide
     change (R A).card=3*k-7 at hReq
     omega
   have hl:l=2*k-2:=by
     have hm:=hN.2.1
     rw [hshape] at hm
     simp only [mem_union,mem_filter,mem_range,mem_Icc] at hm
     omega
   have hW:w ∈ A:=by
     rw [hshape]
     exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by dsimp [w]; omega),by dsimp [w]; omega⟩)
   have hEq (x:ℕ) (hx:x ∈ A):(x%3=0 ∧ x ≤ w) ∨ x%3=1:=by
     rw [hshape] at hx
     simp only [mem_union,mem_filter,mem_range,mem_Icc] at hx
     dsimp [w]
     omega
   have thick (i:ℕ) (hi:i=3 ∨ i=6):l-i ∈ A:=by
     rw [hshape]
     exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)
   exact thin_top_forbidden hN.2.2.1 hN.2.1 hHM hW (by dsimp [w]; omega)
     (thick 3 (Or.inl rfl)) (thick 6 (Or.inr rfl)) (r:=0) (Or.inl rfl)
     (by dsimp [w]; omega) (by omega) hEq
 · change k%3=1 at hmod
   change A=(range (2*k-1)).filter (·%3=0)∪(Icc 1 (k-3)).filter (·%3=1) at hshape
   have hkk:7 ≤ k:=by
     by_contra! h
     have h4:k=4:=by change 3 ≤ k at hk; omega
     have hA:A={0,1,3,6}:=by rw [hshape,h4]; decide
     have hR:(R A).card=6:=by rw [hA]; decide
     change (R A).card=3*k-7 at hReq
     omega
   have hl:l=2*k-2:=by
     have hm:=hN.2.1
     rw [hshape] at hm
     simp only [mem_union,mem_filter,mem_range,mem_Icc] at hm
     omega
   have hW:w ∈ A:=by
     rw [hshape]
     exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [w]; omega,le_rfl⟩,by dsimp [w]; omega⟩)
   have hEq (x:ℕ) (hx:x ∈ A):(x%3=1 ∧ x ≤ w) ∨ x%3=0:=by
     rw [hshape] at hx
     simp only [mem_union,mem_filter,mem_range,mem_Icc] at hx
     dsimp [w]
     omega
   have thick (i:ℕ) (hi:i=3 ∨ i=6):l-i ∈ A:=by
     rw [hshape]
     exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)
   exact thin_top_forbidden hN.2.2.1 hN.2.1 hHM hW (by dsimp [w]; omega)
     (thick 3 (Or.inl rfl)) (thick 6 (Or.inr rfl)) (r:=1) (Or.inr rfl)
     (by dsimp [w]; omega) (by omega) hEq
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def CritS:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
   (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (R A).card
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit:Fact CritS]
def gcd_one_of_consec {A:Finset ℕ} {x:ℕ} (hx:x ∈ A) (hx1:x + 1 ∈ A):A.gcd id = 1:=by
 have h1:A.gcd id ∣ x:=Finset.gcd_dvd hx
 have h2:A.gcd id ∣ x + 1:=Finset.gcd_dvd hx1
 exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)
def top2_bound {A:Finset ℕ} (hk:8 ≤ A.card) (h0:0 ∈ A) (ht:Top2 A) :
   3 * A.card - 7 ≤ (R A).card:=by
 obtain ⟨h4, h3, hle⟩:=ht
 exact hcrit.out A (2 * A.card - 3) (by omega) h0 h3 hle
   (gcd_one_of_consec h4 (by rwa [show 2 * A.card - 4 + 1 = 2 * A.card - 3 by omega])) (Or.inr (by omega))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
def S2_no_alpha2:∀ A ∈ S2, ∀ a₁ ∈ A, ∀ α ∈ range 18, 0 < α → 0 < a₁ →
   (∀ y ∈ A, y ≠ 0 → a₁ ≤ y) →
   ¬ (∀ a ∈ A, a ≠ 0 → a ≠ a₁ → α ≤ a ∧ a - α ∈ R A):=by
 decide
def S2_card_le:∀ A ∈ S2, A.card ≤ 10:=by decide
def mem_R_of_char {A:Finset ℕ} {p:ℕ → Prop} (hA:∀ x, x ∈ A ↔ p x) {s:ℕ}
   (hs:s ∈ R A):∃ x y, p x ∧ p y ∧ x ≠ y ∧ x + y = s:=by
 obtain ⟨x, hx, y, hy, hxy, rfl⟩:=mem_R.mp hs
 exact ⟨x, y, (hA x).mp hx, (hA y).mp hy, hxy, rfl⟩
def p2 (hinv:InvT2):P2:=by
 intro A a₁ a₂ α hk h0 ht h12 hα hgen
 have hb:=top2_bound hk h0 ht
 by_contra hlt
 push Not at hlt
 have heq:(R A).card = 3 * A.card - 7:=by omega
 obtain ⟨ha1pos, -, ha1, -, hmin1, -⟩:=h12
 have hcase:=hinv A hk h0 ht heq
 set k:=A.card with hkdef
 have hmax:2 * k - 3 ∈ A:=ht.2.1
 rcases hcase with ⟨m, hm1, hm3, hA⟩ | ⟨hmod, hA⟩ | ⟨hmod, hA⟩ | ⟨hmod, hA⟩ | hS
 ·
   have memA:∀ x, x ∈ A ↔ (x ≤ m ∨ (m + k - 1 ≤ x ∧ x ≤ 2 * k - 3)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_Icc]; omega
   have ha11:a₁ = 1:=by
     have:=hmin1 1 ((memA 1).mpr (Or.inl hm1)) (by omega)
     omega
   rcases Nat.lt_or_ge m 2 with hm | hm
   ·
     obtain ⟨hαk, hRk⟩:=hgen k ((memA k).mpr (Or.inr ⟨by omega, by omega⟩)) (by omega) (by omega)
     obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hRk
     have hαv:α = k - 1:=by omega
     obtain ⟨-, hRk1⟩:=hgen (k + 1) ((memA _).mpr (Or.inr ⟨by omega, by omega⟩)) (by omega) (by omega)
     obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hRk1
     omega
   · obtain ⟨hα2, hR2⟩:=hgen 2 ((memA 2).mpr (Or.inl hm)) (by omega) (by omega)
     obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR2
     have hα1:α = 1:=by omega
     obtain ⟨-, hRθ⟩:=hgen (m + k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega⟩)) (by omega) (by omega)
     obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hRθ
     omega
 ·
   have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 3 ∧ x % 3 = 0) ∨
       (k - 1 ≤ x ∧ x ≤ 2 * k - 3 ∧ x % 3 = (k - 1) % 3)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
   have ha13:a₁ = 3:=by
     have h3:=hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
     have:=(memA a₁).mp ha1
     omega
   obtain ⟨hα6, hR6⟩:=hgen 6 ((memA 6).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega)
   obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR6
   have hα3:α = 3:=by omega
   obtain ⟨-, hRr⟩:=hgen (k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩)) (by omega) (by omega)
   obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hRr
   omega
 ·
   have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 3 ∧ x % 4 = 0) ∨ (x < 2 * k - 2 ∧ x % 4 = 1)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter]
   have ha11:a₁ = 1:=by
     have h1:=hmin1 1 ((memA 1).mpr (Or.inr ⟨by omega, by norm_num⟩)) (by omega)
     omega
   obtain ⟨hα4, hR4⟩:=hgen 4 ((memA 4).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega)
   obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR4
   have hα3:α = 3:=by omega
   obtain ⟨-, hR5⟩:=hgen 5 ((memA 5).mpr (Or.inr ⟨by omega, by norm_num⟩)) (by omega) (by omega)
   obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hR5
   omega
 ·
   have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 2 ∧ x % 3 = 0) ∨
       (k - 1 ≤ x ∧ x ≤ 2 * k - 4 ∧ x % 3 = (k - 1) % 3)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
   have ha13:a₁ = 3:=by
     have h3:=hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
     have:=(memA a₁).mp ha1
     omega
   obtain ⟨hα6, hR6⟩:=hgen 6 ((memA 6).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega)
   obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR6
   have hα3:α = 3:=by omega
   obtain ⟨-, hRr⟩:=hgen (k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩)) (by omega) (by omega)
   obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hRr
   omega
 ·
   have hk10:=S2_card_le A hS
   have hne:2 * k - 3 ≠ a₁:=by
     intro h
     have h4:=hmin1 (2 * k - 4) ht.1 (by omega)
     omega
   obtain ⟨hαle, -⟩:=hgen (2 * k - 3) hmax (by omega) hne
   exact S2_no_alpha2 A hS a₁ ha1 α (mem_range.mpr (by omega)) hα ha1pos hmin1 hgen
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit:Fact CritS]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
def S2_p2_1:∀ A ∈ S2, ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ α ∈ range 18, 0 < α → 0 < a₁ → a₁ < a₂ →
   (∀ y ∈ A, y ≠ 0 → a₁ ≤ y) → (∀ y ∈ A, y ≠ 0 → y ≠ a₁ → a₂ ≤ y) → a₂ = 2 * a₁ →
   a₂ ≠ a₁ + α →
   (∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → α ≤ a ∧ a - α ∈ R A) →
   A = {0, 1, 2, 6, 7, 8, 12, 13} ∧ α = 5:=by
 decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
def p2_1 (hinv:InvT2):P2_1:=by
 intro A a₁ a₂ α hk h0 ht h12 h2a hα hne hgen
 have hb:=top2_bound hk h0 ht
 refine ⟨hb, fun heq => ?_⟩
 obtain ⟨ha1pos, h12lt, ha1, ha2, hmin1, hmin2⟩:=h12
 have hcase:=hinv A hk h0 ht heq
 set k:=A.card with hkdef
 rcases hcase with ⟨m, hm1, hm3, hA⟩ | ⟨hmod, hA⟩ | ⟨hmod, hA⟩ | ⟨hmod, hA⟩ | hS
 · have memA:∀ x, x ∈ A ↔ (x ≤ m ∨ (m + k - 1 ≤ x ∧ x ≤ 2 * k - 3)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_Icc]; omega
   have ha11:a₁ = 1:=by
     have:=hmin1 1 ((memA 1).mpr (Or.inl hm1)) (by omega); omega
   have ha2m:=(memA a₂).mp ha2
   rcases Nat.lt_or_ge m 2 with hm | hm
   · exfalso; omega
   have ha22:a₂ = 2:=by
     have:=hmin2 2 ((memA 2).mpr (Or.inl hm)) (by omega) (by omega); omega
   rcases Nat.lt_or_ge m 3 with hm' | hm'
   ·
     exfalso
     obtain ⟨hαk, hRk⟩:=hgen (k + 1) ((memA _).mpr (Or.inr ⟨by omega, by omega⟩))
       (by omega) (by omega) (by omega)
     obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hRk
     obtain ⟨-, hR4⟩:=hgen (α + 4) ((memA _).mpr (Or.inr ⟨by omega, by omega⟩))
       (by omega) (by omega) (by omega)
     obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hR4
     omega
   · exfalso
     obtain ⟨hα3, hR3⟩:=hgen 3 ((memA 3).mpr (Or.inl hm')) (by omega) (by omega) (by omega)
     obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR3
     have hα2:α = 2:=by omega
     obtain ⟨-, hRθ⟩:=hgen (m + k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega⟩))
       (by omega) (by omega) (by omega)
     obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hRθ
     omega
 · exfalso
   have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 3 ∧ x % 3 = 0) ∨
       (k - 1 ≤ x ∧ x ≤ 2 * k - 3 ∧ x % 3 = (k - 1) % 3)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
   have ha13:a₁ = 3:=by
     have h3:=hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
     have:=(memA a₁).mp ha1; omega
   have ha26:a₂ = 6:=by omega
   obtain ⟨-, hR9⟩:=hgen 9 ((memA 9).mpr (Or.inl ⟨by omega, by norm_num⟩))
     (by omega) (by omega) (by omega)
   obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR9
   obtain ⟨-, hRr⟩:=hgen (k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩))
     (by omega) (by omega) (by omega)
   obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hRr
   omega
 · exfalso
   have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 3 ∧ x % 4 = 0) ∨ (x < 2 * k - 2 ∧ x % 4 = 1)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter]
   have ha11:a₁ = 1:=by
     have h1:=hmin1 1 ((memA 1).mpr (Or.inr ⟨by omega, by norm_num⟩)) (by omega); omega
   have h4:=hmin2 4 ((memA 4).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega)
   have:=(memA a₂).mp ha2
   omega
 · exfalso
   have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 2 ∧ x % 3 = 0) ∨
       (k - 1 ≤ x ∧ x ≤ 2 * k - 4 ∧ x % 3 = (k - 1) % 3)):=by
     intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
   have ha13:a₁ = 3:=by
     have h3:=hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
     have:=(memA a₁).mp ha1; omega
   have ha26:a₂ = 6:=by omega
   obtain ⟨-, hR9⟩:=hgen 9 ((memA 9).mpr (Or.inl ⟨by omega, by norm_num⟩))
     (by omega) (by omega) (by omega)
   obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR9
   obtain ⟨-, hRr⟩:=hgen (k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩))
     (by omega) (by omega) (by omega)
   obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hRr
   omega
 · have hk10:=S2_card_le A hS
   have hmax:2 * k - 3 ∈ A:=ht.2.1
   have hle:=ht.2.2
   obtain ⟨hαle, -⟩:=hgen (2 * k - 3) hmax (by omega)
     (by intro h; have:=hmin2 (2 * k - 4) ht.1 (by omega) (by omega); omega)
     (by intro h; have:=hmin2 (2 * k - 4) ht.1 (by omega) (by omega); omega)
   exact S2_p2_1 A hS a₁ ha1 a₂ ha2 α (mem_range.mpr (by omega)) hα ha1pos h12lt hmin1 hmin2
     h2a hne hgen
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def smallSets (k l:ℕ):Finset (Finset ℕ) :=
 ((Icc 1 (2 * k - 7)).powersetCard (k - 4)).image
   (fun I => insert 0 (insert (2 * k - 6) (insert (2 * k - 5) (insert l I))))
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit:Fact CritS]
def top7_bound {A:Finset ℕ} {l:ℕ} (hk:8 ≤ A.card) (h0:0 ∈ A) (ht:Top7 A l) :
   3 * A.card - 7 ≤ (R A).card:=by
 obtain ⟨h6, h5, hl, hlk, hle, -⟩:=ht
 exact hcrit.out A l (by omega) h0 hl hle
   (gcd_one_of_consec h6 (by rwa [show 2 * A.card - 6 + 1 = 2 * A.card - 5 by omega])) hlk
def mem_smallSets {A:Finset ℕ} {l:ℕ} (h0:0 ∈ A) (ht:Top7 A l) (hk3:3 ≤ A.card) :
   A ∈ smallSets A.card l:=by
 obtain ⟨h6, h5, hl, hlk, hle, htop⟩:=ht
 set k:=A.card with hkdef
 set I:=A.filter (fun a => 1 ≤ a ∧ a ≤ 2 * k - 7) with hIdef
 have hI:I ⊆ Icc 1 (2 * k - 7):=by
   intro a ha; rw [hIdef, mem_filter] at ha; rw [mem_Icc]; exact ha.2
 have hA:A = insert 0 (insert (2 * k - 6) (insert (2 * k - 5) (insert l I))):=by
   ext a
   simp only [mem_insert, hIdef, mem_filter]
   constructor
   · intro ha
     have h1:=hle a ha
     have h2:=htop a ha
     by_cases hc:2 * k - 5 < a
     · exact Or.inr (Or.inr (Or.inr (Or.inl (h2 hc))))
     · rcases (show a = 0 ∨ a = 2 * k - 6 ∨ a = 2 * k - 5 ∨ (1 ≤ a ∧ a ≤ 2 * k - 7) by omega) with
         h | h | h | h
       · exact Or.inl h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr (Or.inl h))
       · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, h⟩)))
   · rintro (rfl | rfl | rfl | rfl | ⟨ha, -⟩) <;> assumption
 have hl0:l ∉ I:=by rw [hIdef, mem_filter]; omega
 have h50:2 * k - 5 ∉ insert l I:=by
   rw [mem_insert, hIdef, mem_filter]; omega
 have h60:2 * k - 6 ∉ insert (2 * k - 5) (insert l I):=by
   rw [mem_insert, mem_insert, hIdef, mem_filter]; omega
 have hin:(insert (2 * k - 6) (insert (2 * k - 5) (insert l I))).card = I.card + 3:=by
   rw [card_insert_of_notMem h60, card_insert_of_notMem h50, card_insert_of_notMem hl0]
 have hcard:I.card = k - 4:=by
   have hc:=congrArg Finset.card hA
   rw [← hkdef] at hc
   by_cases hk4:4 ≤ k
   · have h00:0 ∉ insert (2 * k - 6) (insert (2 * k - 5) (insert l I)):=by
       rw [mem_insert, mem_insert, mem_insert, hIdef, mem_filter]; omega
     rw [card_insert_of_notMem h00, hin] at hc; omega
   · have h00:0 ∈ insert (2 * k - 6) (insert (2 * k - 5) (insert l I)):=by
       rw [mem_insert]; left; omega
     rw [insert_eq_of_mem h00, hin] at hc; omega
 exact mem_image.mpr ⟨I, mem_powersetCard.mpr ⟨hI, hcard⟩, hA.symm⟩
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 20000000 in
def S7_no_alpha3:∀ A ∈ S7a ∪ S7b, ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ α ∈ range 18, 0 < α → 0 < a₁ →
   a₁ < a₂ → (∀ y ∈ A, y ≠ 0 → a₁ ≤ y) → (∀ y ∈ A, y ≠ 0 → y ≠ a₁ → a₂ ≤ y) →
   a₂ = 2 * a₁ → a₂ ≠ a₁ + α →
   ¬ (∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → α ≤ a ∧ a - α ∈ R A):=by
 decide
def S7_card_le:∀ A ∈ S7a ∪ S7b, A.card ≤ 10:=by decide
def l_mem_pair {k l:ℕ} (h:l + 4 = 2 * k ∨ l + 3 = 2 * k) :
   l ∈ ({2 * k - 4, 2 * k - 3}:Finset ℕ):=by
 rcases h with h | h <;> simp <;> omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
set_option maxRecDepth 200000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 100000000 in
def small_P7_a:∀ k ∈ Icc 3 6, ∀ l ∈ ({2 * k - 4, 2 * k - 3}:Finset ℕ), ∀ A ∈ smallSets k l,
   A.card = k → ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ α ∈ range 12, 0 < α → 0 < a₁ → a₁ < a₂ →
   (∀ y ∈ A, y ≠ 0 → a₁ ≤ y) → (∀ y ∈ A, y ≠ 0 → y ≠ a₁ → a₂ ≤ y) → a₂ = 2 * a₁ →
   a₂ ≠ a₁ + α → (∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → α ≤ a ∧ a - α ∈ R A) →
   3 * k - 7 ≤ (R A).card ∧ ((R A).card = 3 * k - 7 →
     (A = {0, 2, 4, 5, 7} ∧ (α = 1 ∨ α = 3)) ∨ (A = {0, 1, 2, 6, 7, 8} ∧ α = 5)):=by
 decide
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
set_option maxRecDepth 200000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 100000000 in
def small_P7_b:∀ k ∈ Icc 7 7, ∀ l ∈ ({2 * k - 4}:Finset ℕ), ∀ A ∈ smallSets k l,
   A.card = k → ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ α ∈ range 12, 0 < α → 0 < a₁ → a₁ < a₂ →
   (∀ y ∈ A, y ≠ 0 → a₁ ≤ y) → (∀ y ∈ A, y ≠ 0 → y ≠ a₁ → a₂ ≤ y) → a₂ = 2 * a₁ →
   a₂ ≠ a₁ + α → (∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → α ≤ a ∧ a - α ∈ R A) →
   3 * k - 7 ≤ (R A).card ∧ ((R A).card = 3 * k - 7 →
     (A = {0, 2, 4, 5, 7} ∧ (α = 1 ∨ α = 3)) ∨ (A = {0, 1, 2, 6, 7, 8} ∧ α = 5)):=by
 decide
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
set_option maxRecDepth 200000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 100000000 in
def small_P7_c:∀ k ∈ Icc 7 7, ∀ l ∈ ({2 * k - 3}:Finset ℕ), ∀ A ∈ smallSets k l,
   A.card = k → ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ α ∈ range 12, 0 < α → 0 < a₁ → a₁ < a₂ →
   (∀ y ∈ A, y ≠ 0 → a₁ ≤ y) → (∀ y ∈ A, y ≠ 0 → y ≠ a₁ → a₂ ≤ y) → a₂ = 2 * a₁ →
   a₂ ≠ a₁ + α → (∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → α ≤ a ∧ a - α ∈ R A) →
   3 * k - 7 ≤ (R A).card ∧ ((R A).card = 3 * k - 7 →
     (A = {0, 2, 4, 5, 7} ∧ (α = 1 ∨ α = 3)) ∨ (A = {0, 1, 2, 6, 7, 8} ∧ α = 5)):=by
 decide
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit:Fact CritS]
def p7 (h7a:InvT7a) (h7b:InvT7b):P7:=by
 intro A l a₁ a₂ α hk3 h0 ht h12 h2a hα hne hgen
 obtain ⟨ha1pos, h12lt, ha1, ha2, hmin1, hmin2⟩:=h12
 obtain ⟨h6, h5, hl, hlk, hle, htop⟩:=ht
 set k:=A.card with hkdef
 have hla1:l ≠ a₁:=by have:=hle a₂ ha2; omega
 by_cases hk3':k = 3
 ·
   have hsm:=mem_smallSets h0 ⟨h6, h5, hl, hlk, hle, htop⟩ hk3
   rw [← hkdef, hk3'] at hsm
   have hl23:l = 2 ∨ l = 3:=by rcases hlk with h | h <;> omega
   have hA3:A = {0, 1, l}:=by
     rcases hl23 with rfl | rfl
     · have:smallSets 3 2 = {{0, 1, 2}}:=by decide
       rw [this, mem_singleton] at hsm; exact hsm
     · have:smallSets 3 3 = {{0, 1, 3}}:=by decide
       rw [this, mem_singleton] at hsm; exact hsm
   have hc:(R A).card = 3:=by
     rcases hl23 with rfl | rfl <;> rw [hA3] <;> decide
   exact ⟨by omega, fun h => by omega⟩
 have hla2:l ≠ a₂:=by
   intro h
   have h1:=hmin1 (2 * k - 6) h6 (by omega)
   have:=hmin2 (2 * k - 5) h5 (by omega) (by omega)
   omega
 obtain ⟨hαl, -⟩:=hgen l hl (by omega) hla1 hla2
 by_cases hk7:k ≤ 7
 · have hsm:=mem_smallSets h0 ⟨h6, h5, hl, hlk, hle, htop⟩ hk3
   rcases Nat.lt_or_ge k 7 with hk6 | hk7'
   · exact small_P7_a k (mem_Icc.mpr ⟨hk3, by omega⟩) l (l_mem_pair hlk) A hsm rfl a₁ ha1 a₂ ha2 α
       (mem_range.mpr (by omega)) hα ha1pos h12lt hmin1 hmin2 h2a hne hgen
   · rcases hlk with hl4 | hl3
     · exact small_P7_b k (mem_Icc.mpr ⟨by omega, by omega⟩) l (by simp; omega) A hsm rfl a₁ ha1 a₂
         ha2 α (mem_range.mpr (by omega)) hα ha1pos h12lt hmin1 hmin2 h2a hne hgen
     · exact small_P7_c k (mem_Icc.mpr ⟨by omega, by omega⟩) l (by simp; omega) A hsm rfl a₁ ha1 a₂
         ha2 α (mem_range.mpr (by omega)) hα ha1pos h12lt hmin1 hmin2 h2a hne hgen
 have hk8:8 ≤ k:=by omega
 have hb:=top7_bound hk8 h0 ⟨h6, h5, hl, hlk, hle, htop⟩
 refine ⟨hb, fun heq => ?_⟩
 exfalso
 rcases hlk with hl4 | hl3
 · have ht2:Top7 A (2 * k - 4):=by
     rw [show 2 * k - 4 = l by omega]; exact ⟨h6, h5, hl, Or.inl hl4, hle, htop⟩
   rcases h7b A hk8 h0 ht2 heq with ⟨b, hb1, hb4, hA⟩ | hS
   · have memA:∀ x, x ∈ A ↔ (x ≤ b ∨ (b + k - 2 ≤ x ∧ x ≤ 2 * k - 4)):=by
       intro x; rw [hA]; simp only [mem_union, mem_range, mem_Icc]; omega
     have ha11:a₁ = 1:=by
       have:=hmin1 1 ((memA 1).mpr (Or.inl hb1)) (by omega); omega
     have ha2m:=(memA a₂).mp ha2
     rcases Nat.lt_or_ge b 2 with hb2 | hb2
     · omega
     have ha22:a₂ = 2:=by
       have:=hmin2 2 ((memA 2).mpr (Or.inl hb2)) (by omega) (by omega); omega
     rcases Nat.lt_or_ge b 3 with hb3 | hb3
     · obtain ⟨-, hR⟩:=hgen (b + k - 2) ((memA _).mpr (Or.inr ⟨le_rfl, by omega⟩))
         (by omega) (by omega) (by omega)
       obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR
       obtain ⟨-, hR'⟩:=hgen (α + 4) ((memA _).mpr (Or.inr ⟨by omega, by omega⟩))
         (by omega) (by omega) (by omega)
       obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hR'
       omega
     · obtain ⟨-, hR⟩:=hgen 3 ((memA 3).mpr (Or.inl hb3)) (by omega) (by omega) (by omega)
       obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR
       obtain ⟨-, hR'⟩:=hgen (b + k - 2) ((memA _).mpr (Or.inr ⟨le_rfl, by omega⟩))
         (by omega) (by omega) (by omega)
       obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hR'
       omega
   · have:=S7_card_le A (mem_union_right _ hS)
     exact S7_no_alpha3 A (mem_union_right _ hS) a₁ ha1 a₂ ha2 α (mem_range.mpr (by omega)) hα
       ha1pos h12lt hmin1 hmin2 h2a hne hgen
 · have ht3:Top7 A (2 * k - 3):=by
     rw [show 2 * k - 3 = l by omega]; exact ⟨h6, h5, hl, Or.inr hl3, hle, htop⟩
   rcases h7a A hk8 h0 ht3 heq with hA | ⟨hmod, hA⟩ | ⟨hmod, hA⟩ | hS
   · have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 5 ∧ x % 2 = 0) ∨ x = 2 * k - 5 ∨ x = 2 * k - 3):=by
       intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_insert, mem_singleton]; omega
     have ha12:a₁ = 2:=by
       have:=hmin1 2 ((memA 2).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
       have:=(memA a₁).mp ha1; omega
     have ha24:a₂ = 4:=by omega
     obtain ⟨-, hR⟩:=hgen 6 ((memA 6).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega) (by omega)
     obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR
     obtain ⟨-, hR'⟩:=hgen (2 * k - 5) ((memA _).mpr (Or.inr (Or.inl rfl))) (by omega) (by omega) (by omega)
     obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hR'
     omega
   · have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 4 ∧ x % 3 = 0) ∨
         (k - 2 ≤ x ∧ x ≤ 2 * k - 3 ∧ x % 3 = (k - 2) % 3)):=by
       intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
     have ha13:a₁ = 3:=by
       have:=hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
       have:=(memA a₁).mp ha1; omega
     have ha26:a₂ = 6:=by omega
     obtain ⟨-, hR⟩:=hgen 9 ((memA 9).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega) (by omega)
     obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR
     obtain ⟨-, hR'⟩:=hgen (k - 2) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩)) (by omega) (by omega) (by omega)
     obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hR'
     omega
   · have memA:∀ x, x ∈ A ↔ ((x < 2 * k - 2 ∧ x % 3 = 0) ∨
         (k - 2 ≤ x ∧ x ≤ 2 * k - 5 ∧ x % 3 = (k - 2) % 3)):=by
       intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
     have ha13:a₁ = 3:=by
       have:=hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
       have:=(memA a₁).mp ha1; omega
     have ha26:a₂ = 6:=by omega
     obtain ⟨-, hR⟩:=hgen 9 ((memA 9).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega) (by omega)
     obtain ⟨x, y, hx, hy, hxy, hs⟩:=mem_R_of_char memA hR
     obtain ⟨-, hR'⟩:=hgen (k - 2) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩)) (by omega) (by omega) (by omega)
     obtain ⟨x', y', hx', hy', hxy', hs'⟩:=mem_R_of_char memA hR'
     omega
   · have:=S7_card_le A (mem_union_left _ hS)
     exact S7_no_alpha3 A (mem_union_left _ hS) a₁ ha1 a₂ ha2 α (mem_range.mpr (by omega)) hα
       ha1pos h12lt hmin1 hmin2 h2a hne hgen
end OMA.FL.S2
namespace OMA.FL.B2
open Finset OMA.FL
def three_gaps_false {G:Type*} [AddCommGroup G] (P:Set G) {w₁ w₂ w₃:G}
   (h12:w₁ ≠ w₂) (h13:w₁ ≠ w₃) (h23:w₂ ≠ w₃)
   (AI₁:∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
   (AI₂:∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
   (AI₃:∀ x, x ∈ P → w₃ - x ∈ P → x + x = w₃)
   (CV₁:∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂:∀ x, x ∈ P ∨ w₂ - x ∈ P)
   (CV₃:∀ x, x ∈ P ∨ w₃ - x ∈ P)
   {c₁ c₂:G} (hc₁:c₁ + c₁ = w₁) (hc₂:c₂ + c₂ = w₂):False:=by
 have half_mem:∀ {c w:G}, c + c = w → (∀ x, x ∈ P ∨ w - x ∈ P) → c ∈ P:=by
   intro c w hc CV
   rcases CV c with h | h
   · exact h
   · rwa [show w - c = c by rw [← hc]; abel] at h
 have hc₁P:=half_mem hc₁ CV₁
 have n2:w₂ - c₁ ∉ P:=fun h => h12 (by rw [← hc₁, AI₂ c₁ hc₁P h])
 have n3:w₃ - c₁ ∉ P:=fun h => h13 (by rw [← hc₁, AI₃ c₁ hc₁P h])
 have y3:w₃ - (w₂ - c₁) ∈ P:=(CV₃ _).resolve_left n2
 have y2:w₂ - (w₃ - c₁) ∈ P:=(CV₂ _).resolve_left n3
 have e1:w₁ - (w₃ - (w₂ - c₁)) = w₂ - (w₃ - c₁):=by rw [← hc₁]; abel
 have h2:=AI₁ _ y3 (by rw [e1]; exact y2)
 have ht:(w₃ - w₂) + (w₃ - w₂) = 0:=by
   have:(w₃ - (w₂ - c₁)) + (w₃ - (w₂ - c₁)) - (c₁ + c₁) = (w₃ - w₂) + (w₃ - w₂):=by abel
   rw [← this, h2, hc₁, sub_self]
 have hc₂P:=half_mem hc₂ CV₂
 have hc₂t:c₂ + (w₃ - w₂) ∈ P:=by
   rcases CV₂ (c₂ + (w₃ - w₂)) with h | h
   · exact h
   · have:w₂ - (c₂ + (w₃ - w₂)) = c₂ + (w₃ - w₂):=by
       rw [← sub_eq_zero, show w₂ - (c₂ + (w₃ - w₂)) - (c₂ + (w₃ - w₂)) =
         (w₂ - (c₂ + c₂)) - ((w₃ - w₂) + (w₃ - w₂)) by abel, hc₂, ht]
       abel
     rwa [this] at h
 have e3:w₃ - c₂ = c₂ + (w₃ - w₂):=by rw [← sub_eq_zero, show w₃ - c₂ - (c₂ + (w₃ - w₂)) = w₂ - (c₂ + c₂) by abel, hc₂, sub_self]
 have:=AI₃ c₂ hc₂P (by rw [e3]; exact hc₂t)
 exact h23 (by rw [← hc₂, this])
def zmod_two_torsion {l:ℕ} [NeZero l] (z:ZMod l) (hz:z + z = 0) :
   z.val = 0 ∨ 2 * z.val = l:=by
 have hlt:=ZMod.val_lt z
 have h:=congrArg ZMod.val hz
 rw [ZMod.val_add, ZMod.val_zero] at h
 have hd:l ∣ z.val + z.val:=Nat.dvd_of_mod_eq_zero h
 obtain ⟨c, hc⟩:=hd
 have hc2:c < 2:=by
   by_contra hge
   push Not at hge
   have:l * 2 ≤ l * c:=Nat.mul_le_mul_left l hge
   omega
 interval_cases c <;> omega
def card_halves_le {l:ℕ} [NeZero l] (w:ZMod l) :
   (univ.filter (fun x:ZMod l => x + x = w)).card ≤ (if l % 2 = 0 then 2 else 1):=by
 set F:=univ.filter (fun x:ZMod l => x + x = w)
 rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
 · rw [hF]; split_ifs <;> simp
 · have hx₀':x₀ + x₀ = w:=(mem_filter.mp hx₀).2
   have hsub:F ⊆ (if l % 2 = 0 then ({x₀, x₀ + ((l / 2:ℕ):ZMod l)}:Finset (ZMod l))
       else {x₀}):=by
     intro y hy
     have hy':y + y = w:=(mem_filter.mp hy).2
     have htor:(y - x₀) + (y - x₀) = 0:=by
       rw [show (y - x₀) + (y - x₀) = (y + y) - (x₀ + x₀) by abel, hy', hx₀', sub_self]
     have hval:(y - x₀) = ((y - x₀).val:ZMod l):=(ZMod.natCast_zmod_val _).symm
     rcases zmod_two_torsion _ htor with h0 | h2
     · have:y - x₀ = 0:=by rw [hval, h0, Nat.cast_zero]
       have hy0:y = x₀:=sub_eq_zero.mp this
       split_ifs <;> simp [hy0]
     · have hev:l % 2 = 0:=by omega
       have hl2:(y - x₀).val = l / 2:=by omega
       have:y = x₀ + ((l / 2:ℕ):ZMod l):=by
         rw [← hl2, ZMod.natCast_zmod_val]; abel
       simp [hev, this]
   refine (card_le_card hsub).trans ?_
   split_ifs
   · exact card_le_two
   · simp
def Wset (A:Finset ℕ) (l:ℕ):Finset ℕ :=
 (range l).filter (fun w => w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)
def Pmod (A:Finset ℕ) (l:ℕ):Finset (ZMod l):=A.image (fun a:ℕ => (a:ZMod l))
section
variable {A:Finset ℕ} {l:ℕ}
def mem_Wset {w:ℕ}:w ∈ Wset A l ↔ w < l ∧ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A:=by
 simp [Wset]
def gap_AI [NeZero l] (hA:∀ a ∈ A, a ≤ l) {w:ℕ} (hw:w ∈ Wset A l) :
   ∀ x:ZMod l, x ∈ Pmod A l → (w:ZMod l) - x ∈ Pmod A l → x + x = w:=by
 obtain ⟨hwl, hwA, hwR, hwR'⟩:=mem_Wset.mp hw
 intro x hx hy
 simp only [Pmod, mem_image] at hx hy
 obtain ⟨a, ha, rfl⟩:=hx
 obtain ⟨b, hb, hbw⟩:=hy
 have hsum:((a + b:ℕ):ZMod l) = (w:ZMod l):=by push_cast; rw [hbw]; ring
 by_cases hab:a = b
 · subst hab; rw [← hsum]; push_cast; ring
 · exfalso
   rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hwl] at hsum
   have hal:=hA a ha; have hbl:=hA b hb
   have hlt:a + b < 2 * l:=by omega
   have hq:(a + b) / l < 2:=by
     rw [Nat.div_lt_iff_lt_mul (by have:=NeZero.ne l; omega)]; omega
   have hdm:=Nat.div_add_mod (a + b) l
   have hR:a + b ∈ R A:=mem_R.mpr ⟨a, ha, b, hb, hab, rfl⟩
   interval_cases hqv:(a + b) / l
   · apply hwR; rw [show w = a + b by rw [hsum] at hdm; omega]; exact hR
   · apply hwR'; rw [show w + l = a + b by rw [hsum] at hdm; omega]; exact hR
def card_Pmod_ge [NeZero l] (hA:∀ a ∈ A, a ≤ l):A.card - 1 ≤ (Pmod A l).card:=by
 have hsub:(A.erase l).image (fun a:ℕ => (a:ZMod l)) ⊆ Pmod A l :=
   image_subset_image (erase_subset _ _)
 have hinj:Set.InjOn (fun a:ℕ => (a:ZMod l)) ↑(A.erase l):=by
   intro a ha b hb h
   simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at ha hb
   have ha':a < l:=lt_of_le_of_ne (hA a ha.1) ha.2
   have hb':b < l:=lt_of_le_of_ne (hA b hb.1) hb.2
   simp only at h
   rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
   exact h
 have:=card_le_card hsub
 rw [card_image_of_injOn hinj] at this
 have:=card_erase_le (s:=A) (a:=l)
 have h2:(A.erase l).card ≥ A.card - 1:=by
   rw [card_erase_eq_ite]; split_ifs <;> omega
 omega
def gap_CV_half [NeZero l] (hA:∀ a ∈ A, a ≤ l) (hl:l + 3 ≤ 2 * A.card)
   {w:ℕ} (hw:w ∈ Wset A l) :
   (∀ x:ZMod l, x ∈ Pmod A l ∨ (w:ZMod l) - x ∈ Pmod A l) ∧
     ∃ c ∈ Pmod A l, c + c = (w:ZMod l):=by
 set P:=Pmod A l
 set Q:=P.image (fun x => (w:ZMod l) - x)
 set F:=univ.filter (fun x:ZMod l => x + x = (w:ZMod l))
 have hQ:Q.card = P.card:=card_image_of_injective _ (fun x y h => by simpa using h)
 have hPQ:P ∩ Q ⊆ F:=by
   intro x hx
   rw [mem_inter] at hx
   obtain ⟨y, hy, hyx⟩:=mem_image.mp hx.2
   rw [mem_filter]
   refine ⟨mem_univ _, gap_AI hA hw x hx.1 ?_⟩
   rw [← hyx, sub_sub_cancel]; exact hy
 have hU:(P ∪ Q).card ≤ l:=by
   have:=card_le_univ (P ∪ Q); rwa [ZMod.card] at this
 have hIE:=card_union_add_card_inter P Q
 have hF:F.card ≤ (if l % 2 = 0 then 2 else 1):=card_halves_le (w:ZMod l)
 have hPc:A.card - 1 ≤ P.card:=card_Pmod_ge hA
 have hFc:=card_le_card hPQ
 have hcov:(P ∪ Q).card = l:=by
   clear_value P Q F
   split_ifs at hF with hpar <;> omega
 refine ⟨?_, ?_⟩
 · intro x
   have hfull:P ∪ Q = univ:=by
     apply eq_univ_of_card; rw [hcov, ZMod.card]
   have hx:x ∈ P ∪ Q:=by rw [hfull]; exact mem_univ x
   rcases mem_union.mp hx with h | h
   · exact Or.inl h
   · right
     obtain ⟨y, hy, rfl⟩:=mem_image.mp h
     rwa [sub_sub_cancel]
 · have hne:(P ∩ Q).Nonempty:=by
     rw [← card_pos]; clear_value P Q F; split_ifs at hF <;> omega
   obtain ⟨x, hx⟩:=hne
   exact ⟨x, (mem_inter.mp hx).1, (mem_filter.mp (hPQ hx)).2⟩
def Wset_card_le_two (hA:∀ a ∈ A, a ≤ l) (hl0:0 < l) (hl:l + 3 ≤ 2 * A.card) :
   (Wset A l).card ≤ 2:=by
 have:NeZero l:=⟨by omega⟩
 by_contra hc
 push Not at hc
 obtain ⟨w₁, w₂, w₃, h1, h2, h3, h12, h13, h23⟩:=two_lt_card_iff.mp hc
 have cast_ne:∀ {u v:ℕ}, u ∈ Wset A l → v ∈ Wset A l → u ≠ v → (u:ZMod l) ≠ v:=by
   intro u v hu hv huv h
   rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp hu).1,
     Nat.mod_eq_of_lt (mem_Wset.mp hv).1] at h
   exact huv h
 obtain ⟨cv1, c1, -, hc1⟩:=gap_CV_half hA hl h1
 obtain ⟨cv2, c2, -, hc2⟩:=gap_CV_half hA hl h2
 obtain ⟨cv3, -⟩:=gap_CV_half hA hl h3
 exact three_gaps_false (↑(Pmod A l):Set (ZMod l)) (cast_ne h1 h2 h12) (cast_ne h1 h3 h13)
   (cast_ne h2 h3 h23) (gap_AI hA h1) (gap_AI hA h2) (gap_AI hA h3) cv1 cv2 cv3 hc1 hc2
end
end OMA.FL.B2
namespace OMA.FL.B2
open Finset OMA.FL
section
variable {A:Finset ℕ} {l:ℕ}
def card_R_ge_count (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A) (hl0:0 < l)
   (D:Finset ℕ) (hD:∀ x ∈ D, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A) :
   l + A.card + D.card ≤ (R A).card + 2 + (Wset A l).card:=by
 classical
 set B:=(range l) \ A with hB
 set W:=Wset A l
 let s:ℕ → ℕ:=fun x => if x ∈ R A then x else x + l
 set T1:=(A.erase 0).erase l
 set T2:=(A.erase l).image (· + l)
 set T3:=(B \ W).image s
 set T4:=D.image (· + l)
 have hT1:∀ x ∈ T1, x ∈ A ∧ 0 < x ∧ x < l:=by
   intro x hx
   simp only [T1, mem_erase] at hx
   exact ⟨hx.2.2, Nat.pos_of_ne_zero hx.2.1, lt_of_le_of_ne (hA x hx.2.2) hx.1⟩
 have hT2:∀ y ∈ T2, ∃ a ∈ A, a < l ∧ y = a + l:=by
   intro y hy
   obtain ⟨a, ha, rfl⟩:=mem_image.mp hy
   rw [mem_erase] at ha
   exact ⟨a, ha.2, lt_of_le_of_ne (hA a ha.2) ha.1, rfl⟩
 have hBW:∀ x ∈ B \ W, x < l ∧ x ∉ A ∧ (x ∈ R A ∨ x + l ∈ R A):=by
   intro x hx
   simp only [hB, W, mem_sdiff, mem_range, mem_Wset] at hx
   refine ⟨hx.1.1, hx.1.2, ?_⟩
   by_contra hc
   push Not at hc
   exact hx.2 ⟨hx.1.1, hx.1.2, hc.1, hc.2⟩
 have hs:∀ x, s x = x ∨ s x = x + l:=by
   intro x; by_cases h:x ∈ R A <;> simp [s, h]
 have sub1:T1 ⊆ R A:=fun x hx => mem_R.mpr ⟨0, h0, x, (hT1 x hx).1,
   by have:=(hT1 x hx).2.1; omega, by omega⟩
 have sub2:T2 ⊆ R A:=by
   intro y hy
   obtain ⟨a, ha, hal, rfl⟩:=hT2 y hy
   exact mem_R.mpr ⟨a, ha, l, hl, by omega, rfl⟩
 have sub3:T3 ⊆ R A:=by
   intro y hy
   obtain ⟨x, hx, rfl⟩:=mem_image.mp hy
   by_cases h:x ∈ R A
   · simp [s, h]
   · simp only [s, h, if_false]
     exact ((hBW x hx).2.2).resolve_left h
 have sub4:T4 ⊆ R A:=by
   intro y hy
   obtain ⟨x, hx, rfl⟩:=mem_image.mp hy
   exact (hD x hx).2.2.2
 have d12:Disjoint T1 T2:=by
   rw [disjoint_left]; intro x hx1 hx2
   obtain ⟨a, -, -, rfl⟩:=hT2 x hx2
   have:=(hT1 _ hx1).2.2; omega
 have d123:Disjoint (T1 ∪ T2) T3:=by
   rw [disjoint_left]; intro y hy hy3
   obtain ⟨x, hx, rfl⟩:=mem_image.mp hy3
   obtain ⟨hxl, hxA, -⟩:=hBW x hx
   rcases mem_union.mp hy with h1 | h2
   · rcases hs x with e | e
     · rw [e] at h1; exact hxA (hT1 _ h1).1
     · rw [e] at h1; have:=(hT1 _ h1).2.2; omega
   · obtain ⟨a, ha, hal, hae⟩:=hT2 _ h2
     rcases hs x with e | e
     · rw [e] at hae; omega
     · rw [e] at hae; exact hxA (by rw [show x = a by omega]; exact ha)
 have d1234:Disjoint (T1 ∪ T2 ∪ T3) T4:=by
   rw [disjoint_left]; intro y hy hy4
   obtain ⟨z, hz, rfl⟩:=mem_image.mp hy4
   obtain ⟨hzl, hzA, hzR, -⟩:=hD z hz
   rcases mem_union.mp hy with h | h3
   · rcases mem_union.mp h with h1 | h2
     · have:=(hT1 _ h1).2.2; omega
     · obtain ⟨a, ha, hal, hae⟩:=hT2 _ h2
       exact hzA (by rw [show z = a by omega]; exact ha)
   · obtain ⟨x, hx, hxe⟩:=mem_image.mp h3
     have hxl:=(hBW x hx).1
     rcases hs x with e | e
     · rw [e] at hxe; omega
     · rw [e] at hxe
       have hxz:x = z:=by omega
       subst hxz
       simp only [s, hzR, if_true] at e
       omega
 have c1:T1.card + 2 = A.card:=by
   have h0l:(0:ℕ) ≠ l:=by omega
   rw [card_erase_of_mem (mem_erase.mpr ⟨h0l.symm, hl⟩), card_erase_of_mem h0]
   have:2 ≤ A.card:=by
     have:({0, l}:Finset ℕ) ⊆ A:=by
       intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
     have:=card_le_card this; rw [card_pair h0l] at this; exact this
   omega
 have c2:T2.card + 1 = A.card:=by
   rw [card_image_of_injective _ (add_left_injective l), card_erase_of_mem hl]
   have:=card_pos.mpr ⟨l, hl⟩; omega
 have c3:T3.card = (B \ W).card:=by
   apply card_image_of_injOn
   intro x hx y hy h
   have hxl:=(hBW x hx).1; have hyl:=(hBW y hy).1
   rcases hs x with e1 | e1 <;> rcases hs y with e2 | e2 <;> rw [e1, e2] at h <;> omega
 have c4:T4.card = D.card:=card_image_of_injective _ (add_left_injective l)
 have cB:B.card + A.card = l + 1:=by
   have hsub:A.erase l ⊆ range l:=by
     intro x hx; rw [mem_erase] at hx; rw [mem_range]; exact lt_of_le_of_ne (hA x hx.2) hx.1
   have hBeq:B = range l \ A.erase l:=by
     ext x; simp only [hB, mem_sdiff, mem_range, mem_erase]
     constructor
     · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
     · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨by omega, h⟩⟩
   rw [hBeq, card_sdiff_of_subset hsub, card_range, card_erase_of_mem hl]
   have h1:=card_le_card hsub
   rw [card_range, card_erase_of_mem hl] at h1
   have h2:=card_pos.mpr ⟨l, hl⟩
   omega
 have cBW:(B \ W).card + W.card = B.card:=by
   have hWB:W ⊆ B:=by
     intro w hw; have:=mem_Wset.mp hw
     simp only [hB, mem_sdiff, mem_range]; exact ⟨this.1, this.2.1⟩
   rw [card_sdiff_of_subset hWB]; have:=card_le_card hWB; omega
 have hall:T1 ∪ T2 ∪ T3 ∪ T4 ⊆ R A :=
   union_subset (union_subset (union_subset sub1 sub2) sub3) sub4
 have hcard:=card_le_card hall
 rw [card_union_of_disjoint d1234, card_union_of_disjoint d123, card_union_of_disjoint d12]
   at hcard
 omega
end
end OMA.FL.B2
namespace OMA.FL.S2
open Finset OMA.FL.B2
def pair_hit_of_half_card {A:Finset ℕ} {b x:ℕ}
   (hb:b ∉ R A) (hcard:(A.filter (· ≤ b)).card = b / 2 + 1)
   (hx:x ≤ b):x ∈ A ∨ b - x ∈ A:=by
 have hsub:(A.filter (· ≤ b)).image (foldAt b) ⊆ range (b / 2 + 1):=by
   intro y hy
   obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
   exact mem_range.mpr (by have:=foldAt_le_half (mem_filter.mp hz).2; omega)
 have heq:(A.filter (· ≤ b)).image (foldAt b) = range (b / 2 + 1):=by
   apply eq_of_subset_of_card_le hsub
   rw [card_image_of_injOn (foldAt_injOn hb), card_range, hcard]
 have hm:foldAt b x ∈ range (b / 2 + 1) :=
   mem_range.mpr (by have:=foldAt_le_half hx; omega)
 rw [← heq] at hm
 obtain ⟨y,hy,hf⟩:=mem_image.mp hm
 have hy':=mem_filter.mp hy
 rcases foldAt_eq_or_sum hx hy'.2 hf.symm with rfl | hs
 · exact Or.inl hy'.1
 · right
   rw [show b-x=y by omega]; exact hy'.1
def odd_gap_saturation {A:Finset ℕ} {L w:ℕ}
   (hA:∀ a ∈ A, a ≤ L) (hL:L+3=2*A.card) (hw:w ∈ Wset A L) :
   (A.filter (w ≤ ·)).card=(L-w)/2+1 ∧
   (∀ x ≤ w, x ∈ A ∨ w-x ∈ A) ∧
   (∀ x, w ≤ x → x ≤ L → x ∈ A ∨ w+L-x ∈ A):=by
 obtain ⟨hwL,hwA,hwlo,hwhi⟩:=mem_Wset.mp hw
 let B:=A.image (L-·)
 have hB:L-w ∉ R B:=by
   intro h
   change L-w ∈ R (A.image (L-·)) at h
   rw [R_reflect A L hA] at h
   obtain ⟨y,hy,he⟩:=mem_image.mp h
   obtain ⟨a,ha,b,hb,_,rfl⟩:=mem_R.mp hy
   exact hwhi (mem_R.mpr ⟨a,ha,b,hb,by assumption,by
     have:=hA a ha
     have:=hA b hb
     omega⟩)
 have heq:B.filter (· ≤ L-w) = (A.filter (w ≤ ·)).image (L-·):=by
   ext x
   simp only [B,mem_filter,mem_image]
   constructor
   · rintro ⟨⟨a,ha,rfl⟩,hx⟩
     exact ⟨a,⟨ha,by have:=hA a ha; omega⟩,rfl⟩
   · rintro ⟨a,⟨ha,hw⟩,rfl⟩
     exact ⟨⟨a,ha,rfl⟩,by omega⟩
 have hcB:(B.filter (· ≤ L-w)).card = (A.filter (w ≤ ·)).card:=by
   rw [heq,card_image_of_injOn]
   intro x hx y hy h
   have hx':=hA x (mem_filter.mp hx).1
   have hy':=hA y (mem_filter.mp hy).1
   dsimp at h
   omega
 have hsplit:(A.filter (· ≤ w)).card + (A.filter (w ≤ ·)).card = A.card:=by
   have ht:=card_filter_add_card_filter_not (s:=A) (· ≤ w)
   have hfil:A.filter (fun x => ¬x ≤ w) = A.filter (w ≤ ·):=by
     ext x
     simp only [mem_filter]
     constructor
     · rintro ⟨hx,h⟩
       exact ⟨hx,by omega⟩
     · rintro ⟨hx,h⟩
       have hne:x ≠ w:=fun e => hwA (e ▸ hx)
       exact ⟨hx,by omega⟩
   rwa [hfil] at ht
 have hc₁:=card_le_half_of_missing hwlo
 have hc₂:=card_le_half_of_missing hB
 have hcap:w/2+1+((L-w)/2+1)=A.card:=by omega
 refine ⟨by omega, ?_, ?_⟩
 · intro x hx
   exact pair_hit_of_half_card hwlo (by omega) hx
 · intro x hxw hxL
   rcases pair_hit_of_half_card hB (by omega) (x:=L-x) (by omega) with h | h
   · obtain ⟨a,ha,he⟩:=mem_image.mp h
     left
     have:=hA a ha
     rwa [show x=a by omega]
   · obtain ⟨a,ha,he⟩:=mem_image.mp h
     right
     have:=hA a ha
     rwa [show w+L-x=a by omega]
def odd_gap_pairs {A:Finset ℕ} {L w:ℕ}
   (hA:∀ a ∈ A, a ≤ L) (hL:L+3=2*A.card) (hw:w ∈ Wset A L) :
   (∀ x ≤ w, x ∈ A ∨ w-x ∈ A) ∧
   (∀ x, w ≤ x → x ≤ L → x ∈ A ∨ w+L-x ∈ A) :=
 (odd_gap_saturation hA hL hw).2
def missing_pair_absent {A:Finset ℕ} {n x y:ℕ} (hn:n∉R A)
   (hx:x∈A) (hxy:x+y=n) (hne:x≠y):y∉A :=
 fun hy => hn (mem_R.mpr ⟨x,hx,y,hy,hne,hxy⟩)
def upper_pair_hit_of_half_card {A:Finset ℕ} {L w:ℕ}
   (hA:∀ a ∈ A, a ≤ L) (hw:w≤L) (hmiss:w+L∉R A)
   (hcard:(A.filter (w ≤ ·)).card=(L-w)/2+1) {x:ℕ} (hxw:w≤x) (hxL:x≤L) :
   x∈A ∨ w+L-x∈A:=by
 let B:=A.image (L-·)
 have hB:L-w ∉ R B:=by
   intro h
   change L-w ∈ R (A.image (L-·)) at h
   rw [R_reflect A L hA] at h
   obtain ⟨y,hy,he⟩:=mem_image.mp h
   obtain ⟨a,ha,b,hb,hn,rfl⟩:=mem_R.mp hy
   exact hmiss (mem_R.mpr ⟨a,ha,b,hb,hn,by
     have:=hA a ha
     have:=hA b hb
     omega⟩)
 have heq:B.filter (· ≤ L-w) = (A.filter (w ≤ ·)).image (L-·):=by
   ext x
   simp only [B,mem_filter,mem_image]
   constructor
   · rintro ⟨⟨a,ha,rfl⟩,hx⟩
     exact ⟨a,⟨ha,by have:=hA a ha; omega⟩,rfl⟩
   · rintro ⟨a,⟨ha,hw⟩,rfl⟩
     exact ⟨⟨a,ha,rfl⟩,by omega⟩
 have hc:(B.filter (· ≤ L-w)).card=(L-w)/2+1:=by
   rw [heq,card_image_of_injOn,hcard]
   intro x hx y hy h
   have hx':=hA x (mem_filter.mp hx).1
   have hy':=hA y (mem_filter.mp hy).1
   dsimp at h
   omega
 rcases pair_hit_of_half_card hB hc (x:=L-x) (by omega) with h | h
 · obtain ⟨a,ha,he⟩:=mem_image.mp h
   left
   have:=hA a ha
   rwa [show x=a by omega]
 · obtain ⟨a,ha,he⟩:=mem_image.mp h
   right
   have:=hA a ha
   rwa [show w+L-x=a by omega]
def odd_gap_exists_unique_double {A:Finset ℕ} {L:ℕ}
   (hA:∀ a ∈ A, a ≤ L) (h0:0 ∈ A) (hL:L ∈ A)
   (hLp:0<L) (hcard:L+3=2*A.card) (hR:(R A).card+6=3*A.card) :
   (Wset A L).Nonempty ∧
   ∀ x y, x < L → x ∉ A → x ∈ R A → x+L ∈ R A →
     y < L → y ∉ A → y ∈ R A → y+L ∈ R A → x=y:=by
 have hD₀:=card_R_ge_count hA h0 hL hLp ∅ (by simp)
 rw [card_empty] at hD₀
 have hw:=Wset_card_le_two hA hLp (by omega)
 refine ⟨card_pos.mp (by omega),?_⟩
 intro x y hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄
 by_contra hne
 have hc:=card_R_ge_count hA h0 hL hLp {x,y} (by
   intro z hz
   simp only [mem_insert,mem_singleton] at hz
   rcases hz with rfl | rfl
   · exact ⟨hx₁,hx₂,hx₃,hx₄⟩
   · exact ⟨hy₁,hy₂,hy₃,hy₄⟩)
 rw [card_pair hne] at hc
 omega
end OMA.FL.S2
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL.B2
private def next_gap_step {A:Finset ℕ} {w x:ℕ}
   (hlo:∀ y≤w, y∈A ∨ w-y∈A) (hn:w+1∉R A)
   (hx:x<w) (hne:2*x+1≠w) (ha:x+1∈A):x∈A :=
 (hlo x (by omega)).resolve_right (missing_pair_absent hn ha (by omega) (by omega))
private def prev_gap_step {A:Finset ℕ} {w x:ℕ}
   (hlo:∀ y≤w, y∈A ∨ w-y∈A) (hn:w-1∉R A)
   (hx:x<w) (hne:2*x+1≠w) (ha:x∈A):x+1∈A :=
 (hlo (x+1) (by omega)).resolve_right (missing_pair_absent hn ha (by omega) (by omega))
def next_gap_even_head {A:Finset ℕ} {w:ℕ}
   (hlo:∀ y≤w, y∈A ∨ w-y∈A) (hn:w+1∉R A) (he:w%2=0)
   (x:ℕ) (hx:x≤w/2):x∈A:=by
 have hm:=hlo (w/2) (by omega)
 rw [show w-w/2=w/2 by omega,or_self] at hm
 obtain ⟨d,hd⟩:∃ d, x+d=w/2:=⟨w/2-x,by omega⟩
 induction d generalizing x with
 | zero => rwa [show x=w/2 by omega]
 | succ d ih =>
   exact next_gap_step (x:=x) hlo hn (by omega) (by omega)
     (ih (x+1) (by omega) (by omega))
def prev_gap_odd_head {A:Finset ℕ} {w:ℕ}
   (hlo:∀ y≤w, y∈A ∨ w-y∈A) (hn:w-1∉R A) (h0:0∈A) (hw:w∉A) :
   w%2=1 ∧ (∀ x≤w/2, x∈A):=by
 have init (x:ℕ) (hx:x≤w) (hskip:∀ y<x, 2*y+1≠w):x∈A:=by
   induction x with
   | zero => exact h0
   | succ x ih =>
     exact prev_gap_step hlo hn (by omega) (hskip _ (by omega))
       (ih (by omega) (fun y hy => hskip y (by omega)))
 have ho:w%2=1:=by
   by_contra! he
   exact hw (init w (by omega) (by omega))
 exact ⟨ho,fun x hx => init x (by omega) (by omega)⟩
def next_gap_odd_no_one {A:Finset ℕ} {w:ℕ}
   (hlo:∀ y≤w, y∈A ∨ w-y∈A) (hn:w+1∉R A)
   (he:w%2=1) (h1:1∉A) :
   (∀ x, 1≤x → x≤w/2 → x∉A) ∧ (∀ x, w/2<x → x<w → x∈A):=by
 have hlow (x:ℕ) (hx:1≤x) (hxb:x≤w/2):x∉A:=by
   induction x with
   | zero => omega
   | succ x ih =>
     intro h
     by_cases heq:x=0
     · exact h1 (by simpa [heq] using h)
     · exact ih (by omega) (by omega) (next_gap_step hlo hn (by omega) (by omega) h)
 exact ⟨hlow,fun x hx hxl => (hlo x (by omega)).resolve_right (hlow _ (by omega) (by omega))⟩
def two_odd_gaps_of_double {A:Finset ℕ} {L d:ℕ}
   (hA:∀ a∈A,a≤L) (h0:0∈A) (hl:L∈A) (hlp:0<L)
   (hsize:L+3=2*A.card) (hR:(R A).card+6=3*A.card)
   (hdl:d<L) (hdA:d∉A) (hd:d∈R A) (hdU:d+L∈R A) :
   ∃ w₁ w₂, w₁<w₂ ∧ Wset A L={w₁,w₂}:=by
 have hg:=card_R_ge_count hA h0 hl hlp {d} (by
   intro x hx
   rw [mem_singleton.mp hx]
   exact ⟨hdl,hdA,hd,hdU⟩)
 rw [card_singleton] at hg
 have hw:=Wset_card_le_two hA hlp (by omega)
 obtain ⟨a,b,hab,he⟩:=card_eq_two.mp (show (Wset A L).card=2 by omega)
 rcases lt_or_gt_of_ne hab with h | h
 · exact ⟨a,b,h,he⟩
 · exact ⟨b,a,h,by rwa [pair_comm]⟩
end OMA.FL.S2
namespace OMA.FL
open Finset
def localEqualityShape (A:Finset ℕ):Prop :=
 6 ≤ A.card ∧
     ((A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (3 ∣ ·) ∪
         (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
      (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (3 ∣ ·) ∪
         (Icc 1 (A.card - 3)).filter (· % 3 = 1)))
instance (A:Finset ℕ):Decidable (localEqualityShape A):=by
 unfold localEqualityShape
 infer_instance
end OMA.FL
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL
open Finset
def interval_sums {A:Finset ℕ} {a b s:ℕ}
   (h:∀ x, a ≤ x → x ≤ b → x ∈ A) (hlo:2*a+1 ≤ s) (hhi:s+1 ≤ 2*b) :
   s ∈ R A:=by
 by_cases hs:s ≤ a+b
 · exact mem_R.mpr ⟨a,h a (by omega) (by omega),s-a,
     h (s-a) (by omega) (by omega),by omega,by omega⟩
 · exact mem_R.mpr ⟨s-b,h (s-b) (by omega) (by omega),b,
     h b (by omega) (by omega),by omega,by omega⟩
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL.B2
def L4_nonmem {A:Finset ℕ} {L c:ℕ}
   (hL:15≤L) (hsize:L+3=2*A.card)
   (h0:0∈A) (hc:c∈A) (hp:L-1∈A) (hl:L∈A)
   (hcl:c≤L-4) (hc2:2≤c)
   (htop:∀ a∈A, a≤c ∨ a=L-1 ∨ a=L)
   (hn₁:c-1∉A) (hn₂:c-2∉A)
   (hR:(R A).card+6=3*A.card):c-1∉R A:=by
 intro hd
 have hmax:∀ a∈A, a≤L:=fun a ha => by
   rcases htop a ha with h | h | h <;> omega
 have hdhi:c-1+L∈R A:=mem_R.mpr ⟨c,hc,L-1,hp,by omega,by omega⟩
 obtain ⟨w₁,w₂,h12,hw⟩:=two_odd_gaps_of_double hmax h0 hl (by omega) hsize hR
   (by omega) hn₁ hd hdhi
 have hw₁:w₁∈Wset A L:=by rw [hw]; simp
 have hw₂:w₂∈Wset A L:=by rw [hw]; simp
 obtain ⟨h₁L,h₁A,h₁lo,h₁hi⟩:=mem_Wset.mp hw₁
 obtain ⟨h₂L,h₂A,h₂lo,h₂hi⟩:=mem_Wset.mp hw₂
 obtain ⟨h₁card,h₁pair,h₁upper⟩:=odd_gap_saturation hmax hsize hw₁
 obtain ⟨h₂card,h₂pair,h₂upper⟩:=odd_gap_saturation hmax hsize hw₂
 have hu:=(odd_gap_exists_unique_double hmax h0 hl (by omega) hsize hR).2
 have hnear (w:ℕ) (hw:w∈Wset A L) (hwc:c<w):w=L-3 ∨ w=L-2:=by
   have ⟨hwL,hwA,_,_⟩:=mem_Wset.mp hw
   have hwP:w≤L-2:=by
     by_contra! h
     exact hwA (by rwa [show w=L-1 by omega])
   have hf:A.filter (w ≤ ·)={L-1,L}:=by
     ext x
     simp only [mem_filter,mem_insert,mem_singleton]
     constructor
     · rintro ⟨hx,he⟩
       rcases htop x hx with hh | hh | hh <;> omega
     · rintro (rfl | rfl)
       · exact ⟨hp,by omega⟩
       · exact ⟨hl,by omega⟩
   have hh:=(odd_gap_saturation hmax hsize hw).1
   rw [hf,card_pair (by omega)] at hh
   omega
 have hw₁c:w₁<c:=by
   by_contra! h
   have h₁:w₁=L-3:=by
     have hne:w₁≠c:=fun he => h₁A (he.symm ▸ hc)
     rcases hnear w₁ hw₁ (by omega) with h' | h'
     · exact h'
     · rcases hnear w₂ hw₂ (by omega) with h'' | h'' <;> omega
   have h₂:w₂=w₁+1:=by
     rcases hnear w₂ hw₂ (by omega) with h' | h' <;> omega
   have heven:w₁%2=0:=by omega
   have hpfx:=next_gap_even_head h₁pair (h₂ ▸ h₂lo) heven
   have hcw:c<w₁:=by
     have hne:w₁≠c:=fun he => h₁A (he.symm ▸ hc)
     omega
   have hcsub:c≤w₁/2:=by
     by_contra! hmid
     exact h₁lo (mem_R.mpr ⟨c,hc,w₁-c,hpfx _ (by omega),by omega,by omega⟩)
   exact hn₁ (hpfx _ (by omega))
 have hL₂:L-2∉A:=by
   intro h
   rcases htop _ h with h | h | h <;> omega
 have hL₃:L-3∉A:=by
   intro h
   rcases htop _ h with h | h | h <;> omega
 have below (w:ℕ) (hw:w∈Wset A L) (hwc:w<c) :
     w+3≤c ∧ w+1∉R A ∧ w+1∉A ∧ w+2∈A ∧
     ((2≤w ∧ ∀ x≤w/2, x∈A) ∨
       (w%2=1 ∧ 1∉A ∧ (∀ x,1≤x → x≤w/2 → x∉A) ∧
         ∀ x, w/2<x → x<w → x∈A)) ∧
     (1∈A → w%2=1 → (w-1)+L∈R A):=by
   obtain ⟨hwL,hwA,hwlo,hwhi⟩:=mem_Wset.mp hw
   obtain ⟨hcard,hlo,hhi⟩:=odd_gap_saturation hmax hsize hw
   have hwp:0<w:=by
     have hne:w≠0:=fun he => hwA (he.symm ▸ h0)
     omega
   have hwne:w≠c-1:=fun he => hwlo (he.symm ▸ hd)
   have hwgap:w+3≤c:=by
     by_contra! he
     have heq:w=c-2:=by omega
     have hf:A.filter (w ≤ ·)={c,L-1,L}:=by
       ext x
       simp only [mem_filter,mem_insert,mem_singleton]
       constructor
       · rintro ⟨hx,hxw⟩
         rcases htop x hx with ha | ha | ha
         · have hne:x≠c-1:=fun e => hn₁ (e ▸ hx)
           have hne':x≠w:=fun e => hwA (e ▸ hx)
           exact Or.inl (by omega)
         · exact Or.inr (Or.inl ha)
         · exact Or.inr (Or.inr ha)
       · rintro (rfl | rfl | rfl)
         · exact ⟨hc,by omega⟩
         · exact ⟨hp,by omega⟩
         · exact ⟨hl,by omega⟩
     have hfc:(A.filter (w ≤ ·)).card=3:=by
       rw [hf,card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
         card_pair (by omega)]
     omega
   have hnup:w+1∉A:=missing_pair_absent hwhi hp (by omega) (by omega)
   have hw₂':w+2∈A:=(hhi (w+2) (by omega) (by omega)).resolve_right
     (by simpa only [show w+L-(w+2)=L-2 by omega] using hL₂)
   have hv:(w+1)+L∈R A:=mem_R.mpr ⟨w+2,hw₂',L-1,hp,by omega,by omega⟩
   have hnnext:w+1∉R A:=fun hr => by
     have hh:=hu (c-1) (w+1) (by omega) hn₁ hd hdhi (by omega) hnup hr hv
     omega
   have prev_hi (ha:1∈A) (ho:w%2=1):(w-1)+L∈R A:=by
     have hnlo:=missing_pair_absent hwlo ha (y:=w-1) (by omega) (by omega)
     by_contra hm
     have hc':(A.filter (w-1 ≤ ·)).card=(L-(w-1))/2+1:=by
       have heq:A.filter (w-1 ≤ ·)=A.filter (w ≤ ·):=by
         ext x
         simp only [mem_filter]
         constructor
         · rintro ⟨hx,hxw⟩
           have hne:x≠w-1:=fun e => hnlo (e ▸ hx)
           exact ⟨hx,by omega⟩
         · rintro ⟨hx,hxw⟩
           exact ⟨hx,by omega⟩
       rw [heq,hcard]
       omega
     have hh:=upper_pair_hit_of_half_card hmax (by omega) hm hc' (x:=w+1) (by omega) (by omega)
     exact hL₂ (by
       have h:=hh.resolve_left hnup
       simpa only [show (w-1)+L-(w+1)=L-2 by omega] using h)
   refine ⟨hwgap,hnnext,hnup,hw₂',?_,prev_hi⟩
   by_cases he:w%2=0
   · exact Or.inl ⟨by omega,next_gap_even_head hlo hnnext he⟩
   have ho:w%2=1:=by omega
   by_cases h1:1∈A
   · have hhiR:=prev_hi h1 ho
     have hprevA:w-1∉A:=missing_pair_absent hwlo h1 (by omega) (by
       intro h
       have hw':w=2:=by omega
       omega)
     have hprevR:w-1∉R A:=fun hr => by
       have hh:=hu (c-1) (w-1) (by omega) hn₁ hd hdhi (by omega) hprevA hr hhiR
       omega
     exact Or.inl ⟨by
       have hnot:w≠1:=fun e => hwA (e.symm ▸ h1)
       omega,(prev_gap_odd_head hlo hprevR h0 hwA).2⟩
   · exact Or.inr ⟨ho,h1,next_gap_odd_no_one hlo hnnext ho h1⟩
 have hw₂c:c<w₂:=by
   by_contra! h
   have hne:w₂≠c:=fun he => h₂A (he.symm ▸ hc)
   obtain ⟨hgap,hnnext,hnup,hw₂p,hshape,hprev⟩:=below w₂ hw₂ (by omega)
   have h₁pos:0<w₁:=by
     have hne:w₁≠0:=fun he => h₁A (he.symm ▸ h0)
     omega
   rcases hshape with ⟨hwlarge,hinit⟩ | ⟨ho,hn1,hlow,hupper⟩
   · by_cases he:w₁+1=w₂ ∧ w₂%2=1
     · have h1:1∈A:=hinit _ (by omega)
       exact h₁hi (by simpa only [show w₂-1=w₁ by omega] using hprev h1 he.2)
     · exact h₁lo (interval_sums (a:=0) (b:=w₂/2) (s:=w₁)
         (fun x _ hx => hinit x hx) (by omega) (by omega))
   · have hle:w₁≤w₂/2:=by
       by_contra! hh
       exact h₁A (hupper _ hh h12)
     have he:w₁=1:=by
       by_contra hne
       have h1w:1≤w₁:=by omega
       have hh:=(h₁pair 1 h1w).resolve_left hn1
       exact hlow _ (by omega) (by omega) hh
     have ha₂:2∉A:=by
       apply missing_pair_absent h₁hi hp
       · omega
       · omega
     have ha₃:3∈A:=(h₁upper 3 (by omega) (by omega)).resolve_right
       (by simpa only [show w₁+L-3=L-2 by omega] using hL₂)
     have ha₄:4∈A:=(h₁upper 4 (by omega) (by omega)).resolve_right
       (by simpa only [show w₁+L-4=L-3 by omega] using hL₃)
     have hw₂five:w₂=5:=by
       have h₃hi:w₂/2<3:=by
         by_contra! hh
         exact hlow 3 (by omega) hh ha₃
       have h₂small:w₂≠3:=fun hh => h₂A (hh.symm ▸ ha₃)
       omega
     have no6:6∉A:=missing_pair_absent h₂hi hp (by omega) (by omega)
     have highc:L-4∈A:=by
       have h5:5∉A:=fun h => h₂A (by rwa [hw₂five])
       have hh:=(h₁upper 5 (by omega) (by omega)).resolve_left h5
       simpa only [show w₁+L-5=L-4 by omega] using hh
     have highp:L-5∈A:=by
       have hh:=(h₁upper 6 (by omega) (by omega)).resolve_left no6
       simpa only [show w₁+L-6=L-5 by omega] using hh
     have hcEq:c=L-4:=by
       rcases htop _ highc with h | h | h <;> omega
     exact hn₁ (by simpa only [show c-1=L-5 by omega] using highp)
 obtain ⟨hgap,hnnext,hnup,hw₁p,hshape,hprev⟩:=below w₁ hw₁ hw₁c
 have hw₁pos:0<w₁:=by
   have hne:w₁≠0:=fun he => h₁A (he.symm ▸ h0)
   omega
 have hw₂p:w₂≤L-2:=by
   rcases hnear w₂ hw₂ hw₂c <;> omega
 have reflect_member (i:ℕ) (hi:i≤w₂) (hn:i∉A):w₂-i∈A :=
   (h₂pair i hi).resolve_left hn
 have reflect_absent (i:ℕ) (hi:i≤w₂) (ha:i∈A) (hne:2*i≠w₂):w₂-i∉A :=
   missing_pair_absent h₂lo ha (by omega) (by omega)
 have le_c (x:ℕ) (hx:x∈A) (hxl:x<w₂):x≤c:=by
   rcases htop x hx with h | h | h <;> omega
 rcases hshape with ⟨hwlarge,hinit⟩ | ⟨ho,hn1,hlow,hupper⟩
 · let t:=w₁/2
   have hb (x:ℕ) (hx:t<x) (hxt:x≤w₁):x∉A:=by
     intro ha
     exact missing_pair_absent h₁lo (hinit (w₁-x) (by dsimp [t] at *; omega))
       (y:=x) (by omega) (by dsimp [t] at *; omega) ha
   have ht₁:t+1∉A:=hb _ (by omega) (by dsimp [t]; omega)
   have ht₂:t+2∉A:=by
     by_cases h:t+2≤w₁
     · exact hb _ (by omega) h
     · have he:t+2=w₁+1:=by dsimp [t] at *; omega
       rwa [he]
   have ha₁:=reflect_member (t+1) (by dsimp [t]; omega) ht₁
   have ha₂:=reflect_member (t+2) (by dsimp [t]; omega) ht₂
   have htop':c≤w₂-t-1:=by
     by_contra! hh
     have he:w₂-c≤t:=by omega
     exact reflect_absent (w₂-c) (by omega) (hinit _ he)
       (by dsimp [t] at *; omega) (by simpa only [show w₂-(w₂-c)=c by omega] using hc)
   have hc':=le_c _ ha₁ (by dsimp [t]; omega)
   exact hn₁ (by simpa only [show w₂-(t+2)=c-1 by omega] using ha₂)
 · have hlast:=reflect_member 1 (by omega) hn1
   have hcEq:c=w₂-1:=by
     have:=le_c _ hlast (by omega)
     omega
   by_cases he:w₁=3
   · exact hn₂ (by
       have hh:=reflect_member 3 (by omega) (by simpa only [he] using h₁A)
       simpa only [show w₂-3=c-2 by omega] using hh)
   have hn2:2∉A:=by
     by_cases he':w₁=1
     · exact missing_pair_absent h₁hi hp (by omega) (by omega)
     · exact hlow 2 (by omega) (by omega)
   exact hn₁ (by
     have hh:=reflect_member 2 (by omega) hn2
     simpa only [show w₂-2=c-1 by omega] using hh)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
private def k8_table :
   ∀ c ∈ Icc 7 9, ∀ B ∈ powersetCard 4 (Icc 1 (c-3)),
     (R (B∪{0,c,12,13})).card ≠ 18:=by decide +kernel
def k8_hard_endpoint_impossible {A:Finset ℕ} {c:ℕ}
   (hcard:A.card=8) (hc:c∈A) (h0:0∈A) (h12:12∈A) (h13:13∈A)
   (hcpos:0<c) (hcmax:c≤9)
   (htop:∀ x∈A, x≤c ∨ x=12 ∨ x=13)
   (hn₁:c-1∉A) (hn₂:c-2∉A) (hR:(R A).card=18):False:=by
 have hc3:3≤c:=by
   by_contra! h
   have he:c=1 ∨ c=2:=by omega
   rcases he with hc | hc
   · exact hn₁ (by simpa [hc] using h0)
   · exact hn₂ (by simpa [hc] using h0)
 let B:=(((A.erase 13).erase 12).erase c).erase 0
 have h32:(12:ℕ)∈A.erase 13:=mem_erase.mpr ⟨by decide,h12⟩
 have hcB:c∈(A.erase 13).erase 12 :=
   mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hc⟩⟩
 have h0B:0∈((A.erase 13).erase 12).erase c :=
   mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,h0⟩⟩⟩
 have hB:B.card=4:=by
   dsimp [B]
   rw [card_erase_of_mem h0B,card_erase_of_mem hcB,card_erase_of_mem h32,
     card_erase_of_mem h13,hcard]
 have hsub:B⊆Icc 1 (c-3):=by
   intro x hx
   simp only [B,mem_erase] at hx
   have h1:x≠c-1:=fun e => hn₁ (e ▸ hx.2.2.2.2)
   have h2:x≠c-2:=fun e => hn₂ (e ▸ hx.2.2.2.2)
   have:=htop x hx.2.2.2.2
   exact mem_Icc.mpr ⟨by omega,by omega⟩
 have hc7:7≤c:=by
   have ht:=card_le_card hsub
   rw [Nat.card_Icc,hB] at ht
   omega
 have hA:B∪{0,c,12,13}=A:=by
   ext x
   simp only [B,mem_union,mem_erase,mem_insert,mem_singleton]
   constructor
   · rintro (h | (rfl | rfl | rfl | rfl))
     · exact h.2.2.2.2
     · exact h0
     · exact hc
     · exact h12
     · exact h13
   · intro hx
     by_cases he0:x=0
     · exact Or.inr (Or.inl he0)
     by_cases hec:x=c
     · exact Or.inr (Or.inr (Or.inl hec))
     by_cases he12:x=12
     · exact Or.inr (Or.inr (Or.inr (Or.inl he12)))
     by_cases he13:x=13
     · exact Or.inr (Or.inr (Or.inr (Or.inr he13)))
     exact Or.inl ⟨he0,hec,he12,he13,hx⟩
 exact k8_table c (mem_Icc.mpr ⟨hc7,hcmax⟩) B (mem_powersetCard.mpr ⟨hsub,hB⟩)
   (by rwa [hA])
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def growth_three_of_lower {A:Finset ℕ} {L n x:ℕ}
   (hmax:∀ a∈A,a≤L) (hp:L-1∈A) (hl:L∈A) (hn:L<n)
   (hx:x∈A) (hxp:x<L-1) (hnew:n+x∉R A) :
   (R A).card+3≤(R (insert n A)).card:=by
 have hL:0<L:=by omega
 have hOld (s:ℕ) (hs:s∈R A):s≤2*L-1:=by
   obtain ⟨a,ha,b,hb,hab,he⟩:=mem_R.mp hs
   have:=hmax a ha
   have:=hmax b hb
   omega
 let F:Finset ℕ:={n+x,n+(L-1),n+L}
 have hF (a:ℕ) (ha:a∈A):n+a∈R (insert n A) :=
   mem_R.mpr ⟨n,mem_insert_self _ _,a,mem_insert_of_mem ha,by have:=hmax a ha; omega,rfl⟩
 have hdisj:Disjoint (R A) F:=by
   rw [disjoint_left]
   intro s hs hf
   simp only [F,mem_insert,mem_singleton] at hf
   rcases hf with rfl | rfl | rfl
   · exact hnew hs
   · have:=hOld _ hs
     omega
   · have:=hOld _ hs
     omega
 have hfcard:F.card=3:=by
   dsimp [F]
   rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),card_pair (by omega)]
 have hsub:R A ∪ F ⊆ R (insert n A):=by
   intro s hs
   rcases mem_union.mp hs with hs | hf
   · exact R_mono (subset_insert _ _) hs
   · simp only [F,mem_insert,mem_singleton] at hf
     rcases hf with rfl | rfl | rfl
     · exact hF _ hx
     · exact hF _ hp
     · exact hF _ hl
 have hh:=card_le_card hsub
 rwa [card_union_of_disjoint hdisj,hfcard] at hh
def one_max_growth_three {A:Finset ℕ} {L n:ℕ}
   (hk:8≤A.card) (hsize:L+3=2*A.card)
   (h0:0∈A) (hp:L-1∈A) (hl:L∈A)
   (hmax:∀ a∈A,a≤L) (hn:L+3≤n)
   (hR:(R A).card+6=3*A.card)
   (hard:∀ u∈A, u<L-4 →
     (∀ a∈A,a≤u ∨ a=L-4 ∨ a=L-1 ∨ a=L) →
     L-4∈A → L-5∉R A → u+L+3∉R A) :
   (R A).card+3≤(R (insert n A)).card:=by
 classical
 let B:=(A.erase L).erase (L-1)
 have hpB:L-1∈A.erase L:=mem_erase.mpr ⟨by omega,hp⟩
 have hB:B.card+2=A.card:=by
   dsimp [B]
   rw [card_erase_of_mem hpB,card_erase_of_mem hl]
   omega
 have hne:B.Nonempty:=card_pos.mp (by omega)
 let c:=B.max' hne
 have hcB:c∈B:=max'_mem _ _
 have hc:c∈A:=mem_of_mem_erase (mem_of_mem_erase hcB)
 have hcm:c<L-1:=by
   have hne':c≠L:=ne_of_mem_erase (mem_of_mem_erase hcB)
   have hnp:c≠L-1:=ne_of_mem_erase hcB
   have:=hmax c hc
   omega
 have le_c:∀ x∈B,x≤c:=fun x hx => le_max' _ x hx
 have htop (x:ℕ) (hx:x∈A):x≤c ∨ x=L-1 ∨ x=L:=by
   by_cases hL:x=L
   · exact Or.inr (Or.inr hL)
   by_cases hP:x=L-1
   · exact Or.inr (Or.inl hP)
   exact Or.inl (le_c x (mem_erase.mpr ⟨hP,mem_erase.mpr ⟨hL,hx⟩⟩))
 have hc2:2≤c:=by
   have hh:=card_le_card (show B⊆range (c+1) from fun x hx => mem_range.mpr (by have:=le_c x hx; omega))
   rw [card_range] at hh
   omega
 by_cases hncm:n+c∈R A
 swap
 · exact growth_three_of_lower hmax hp hl (by omega) hc hcm hncm
 have below (z:ℕ) (hz:z∈R A):z≤L+c ∨ z=2*L-1:=by
   obtain ⟨a,ha,b,hb,hne,hs⟩:=mem_R.mp hz
   have ha':=hmax _ ha
   have hb':=hmax _ hb
   rcases htop a ha with h₁ | h₁ | h₁ <;>
     rcases htop b hb with h₂ | h₂ | h₂ <;> omega
 have hnce:n+c=2*L-1:=by
   have:=below _ hncm
   omega
 have hcl:c≤L-4:=by omega
 have of_present {t:ℕ} (ht:t=1 ∨ t=2) (hm:c-t∈A) :
     (R A).card+3≤(R (insert n A)).card:=by
   apply growth_three_of_lower hmax hp hl (by omega) hm (by omega)
   intro hh
   have:=below _ hh
   omega
 by_cases h₁:c-1∈A
 · exact of_present (Or.inl rfl) h₁
 by_cases h₂:c-2∈A
 · exact of_present (Or.inr rfl) h₂
 have hcR:c-1∉R A:=by
   by_cases hL₁:15≤L
   · exact L4_nonmem hL₁ hsize h0 hc hp hl hcl hc2 htop h₁ h₂ hR
   have hk₈:A.card=8:=by omega
   have hL₁₃:L=13:=by omega
   exact (k8_hard_endpoint_impossible hk₈ hc h0 (by simpa [hL₁₃] using hp)
     (by simpa [hL₁₃] using hl) (by omega) (by omega) (by simpa [hL₁₃] using htop)
     h₁ h₂ (by omega)).elim
 let U:=B.erase c
 have hU:U.card+3=A.card:=by
   dsimp [U]
   rw [card_erase_of_mem hcB]
   omega
 have hsub:U⊆A.filter (·≤c-1):=by
   intro x hx
   obtain ⟨hxc,hxB⟩:=mem_erase.mp hx
   exact mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hxB),by have:=le_c x hxB; omega⟩
 have hh:=card_le_card hsub
 have hh':=card_le_half_of_missing hcR
 have hcEq:c=L-4:=by omega
 have hnEq:n=L+3:=by omega
 have hu:U.Nonempty:=card_pos.mp (by omega)
 let u:=U.max' hu
 have huU:u∈U:=max'_mem _ _
 have huA:u∈A:=(mem_filter.mp (hsub huU)).1
 have hul:u<L-4:=by
   have:=(mem_filter.mp (hsub huU)).2
   omega
 have htop' (a:ℕ) (ha:a∈A):a≤u ∨ a=L-4 ∨ a=L-1 ∨ a=L:=by
   by_cases he:a=c
   · exact Or.inr (Or.inl (he.trans hcEq))
   rcases htop a ha with hc' | hc' | hc'
   · have ha':a∈U:=mem_erase.mpr ⟨he,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,ha⟩⟩⟩
     exact Or.inl (le_max' _ _ ha')
   · exact Or.inr (Or.inr (Or.inl hc'))
   · exact Or.inr (Or.inr (Or.inr hc'))
 have hhard:=hard u huA hul htop' (hcEq ▸ hc) (by simpa only [show L-5=c-1 by omega] using hcR)
 exact growth_three_of_lower hmax hp hl (by omega) huA (by omega)
   (by simpa only [show n+u=u+L+3 by omega] using hhard)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL.B2
variable {A:Finset ℕ} {L u:ℕ}
private def low_sat (hsize:L+3 = 2*A.card) (hL:13≤L)
   (hu:u<L-4) (hc:L-4∈A) (hp:L-1∈A) (hl:L∈A)
   (htop:∀ a∈A, a≤u ∨ a=L-4 ∨ a=L-1 ∨ a=L) :
   (A.filter (· ≤ L-5)).card = (L-5)/2+1:=by
 have hset:A.filter (· ≤ L-5) = ((A.erase L).erase (L-1)).erase (L-4):=by
   ext a
   simp only [mem_filter,mem_erase]
   constructor
   · rintro ⟨ha,hab⟩
     exact ⟨by omega,by omega,by omega,ha⟩
   · rintro ⟨hnc,hnp,hnl,ha⟩
     rcases htop a ha with h | h | h | h <;> exact ⟨ha,by omega⟩
 have hc':L-4 ∈ (A.erase L).erase (L-1) :=
   mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hc⟩⟩
 have hp':L-1 ∈ A.erase L:=mem_erase.mpr ⟨by omega,hp⟩
 rw [hset,card_erase_of_mem hc',card_erase_of_mem hp',card_erase_of_mem hl]
 omega
private def bad_fourth_shape (hL:13≤L) (hu:u<L-4)
   (htop:∀ a∈A, a≤u ∨ a=L-4 ∨ a=L-1 ∨ a=L)
   (hbad:u+L+3 ∈ R A):u=L-8 ∨ u=L-7:=by
 obtain ⟨a,ha,b,hb,hab,hs⟩:=mem_R.mp hbad
 rcases htop a ha with h₁ | h₁ | h₁ | h₁ <;>
   rcases htop b hb with h₂ | h₂ | h₂ | h₂ <;> omega
def L5_nonmem (hsize:L+3=2*A.card) (hL:13≤L) (h0:0∈A)
   (huA:u∈A) (hu:u<L-4) (hc:L-4∈A) (hp:L-1∈A) (hl:L∈A)
   (htop:∀ a∈A, a≤u ∨ a=L-4 ∨ a=L-1 ∨ a=L)
   (hR:(R A).card+6=3*A.card) (hC:L-5∉R A)
   (htwo:1∈A → 2∈A):u+L+3∉R A:=by
 intro hbad
 have hus:=bad_fourth_shape hL hu htop hbad
 have hup:u≤L-7:=by omega
 have hmax:∀ a∈A, a≤L:=fun a ha => by
   rcases htop a ha with h | h | h | h <;> omega
 have hit (x:ℕ) (hx:x≤L-5):=pair_hit_of_half_card hC (low_sat hsize hL hu hc hp hl htop) hx
 have h1:1∈A:=(hit (x:=1) (by omega)).resolve_right (by
   intro h
   rcases htop _ h with h | h | h | h <;> omega)
 have h2:=htwo h1
 have hforbid:L-7∉A:=fun h => hC (mem_R.mpr ⟨2,h2,L-7,h,by omega,by omega⟩)
 have hu':u=L-8:=hus.resolve_right (fun h => hforbid (h ▸ huA))
 have h3n:3∉A:=fun h => hC (mem_R.mpr ⟨3,h,u,huA,by omega,by omega⟩)
 obtain ⟨⟨w,hw⟩,huniq⟩:=odd_gap_exists_unique_double hmax h0 hl (by omega) hsize hR
 obtain ⟨hwL,hwA,hwlo,hwhi⟩:=mem_Wset.mp hw
 obtain ⟨hlo,hhi⟩:=odd_gap_pairs hmax hsize hw
 have hw₀:0<w:=by by_contra! h; exact hwA (by rwa [show w=0 by omega])
 have hw₄:4≤w:=by
   by_contra! h
   interval_cases w
   · exact hwA h1
   · exact hwA h2
   · exact hwlo (mem_R.mpr ⟨1,h1,2,h2,by omega,by omega⟩)
 have hwu:w<u:=by
   by_contra! h
   have hx:w=u ∨ w=L-7 ∨ w=L-6 ∨ w=L-5 ∨ w=L-4 ∨ w=L-3 ∨ w=L-2 ∨ w=L-1:=by omega
   rcases hx with rfl | rfl | hv | rfl | rfl | rfl | rfl | rfl
   · exact hwA huA
   · exact hwlo (mem_R.mpr ⟨1,h1,u,huA,by omega,by omega⟩)
   · have hcpt:=hhi (L-3) (by omega) (by omega)
     have hh:L-3 ∈ A:=by rwa [show w+L-(L-3)=L-3 by omega,or_self] at hcpt
     rcases htop _ hh with h | h | h | h <;> omega
   · exact hwhi (mem_R.mpr ⟨L-4,hc,L-1,hp,by omega,by omega⟩)
   · exact hwA hc
   · exact hwlo (mem_R.mpr ⟨1,h1,L-4,hc,by omega,by omega⟩)
   · exact hwlo (mem_R.mpr ⟨2,h2,L-4,hc,by omega,by omega⟩)
   · exact hwA hp
 have hplus:∀ j, (j=2 ∨ j=3 ∨ j=5) → w+j∈A:=by
   intro j hj
   have hb:L-j∉A:=by
     intro h
     rcases htop _ h with h | h | h | h <;> omega
   exact (hhi (w+j) (by omega) (by omega)).resolve_right (by simpa only [show w+L-(w+j)=L-j by omega] using hb)
 have hn₄:w+4∉A:=fun h =>
   hwhi (mem_R.mpr ⟨w+4,h,L-4,hc,by omega,by omega⟩)
 have hn₁:w-1∉A:=fun h =>
   hwlo (mem_R.mpr ⟨1,h1,w-1,h,by omega,by omega⟩)
 have hD₄:w+4∈R A:=mem_R.mpr ⟨1,h1,w+3,hplus 3 (by simp),by omega,by omega⟩
 have hDh₄:(w+4)+L∈R A:=mem_R.mpr ⟨w+5,hplus 5 (by simp),L-1,hp,by omega,by omega⟩
 have hDh₁:(w-1)+L∈R A:=mem_R.mpr ⟨w+3,hplus 3 (by simp),L-4,hc,by omega,by omega⟩
 have hnR₁:w-1∉R A:=fun h => by
   have:=huniq (w+4) (w-1) (by omega) hn₄ hD₄ hDh₄ (by omega) hn₁ h hDh₁
   omega
 have hw₅:w=5:=by
   by_contra h
   have hne:w-3∉A:=fun he => hnR₁ (mem_R.mpr ⟨2,h2,w-3,he,by omega,by omega⟩)
   exact h3n ((hlo 3 (by omega)).resolve_right hne)
 have hD₃:3∈R A:=mem_R.mpr ⟨1,h1,2,h2,by omega,by omega⟩
 have hDh₃:3+L∈R A:=mem_R.mpr ⟨w+2,hplus 2 (by simp),L-4,hc,by omega,by omega⟩
 have:=huniq (w+4) 3 (by omega) hn₄ hD₄ hDh₄ (by omega) h3n hD₃ hDh₃
 omega
def L3_nonmem (hsize:L+3=2*A.card) (hL:13≤L) (h0:0∈A)
   (huA:u∈A) (hu:u<L-4) (hc:L-4∈A) (hp:L-1∈A) (hl:L∈A)
   (htop:∀ a∈A, a≤u ∨ a=L-4 ∨ a=L-1 ∨ a=L)
   (hR:(R A).card+6=3*A.card) (hC:L-5∉R A)
   {α:ℕ} (hα:0<α)
   (hgen:1∈A → ∀ a∈A, 1<a → α≤a ∧ a-α∈R A):u+L+3∉R A:=by
 intro hbad
 have hus:=bad_fourth_shape hL hu htop hbad
 have hup:u≤L-7:=by omega
 have hmax:∀ a∈A, a≤L:=fun a ha => by
   rcases htop a ha with h | h | h | h <;> omega
 have hit (x:ℕ) (hx:x≤L-5):=pair_hit_of_half_card hC
   (low_sat hsize hL hu hc hp hl htop) hx
 have h1:1∈A:=(hit 1 (by omega)).resolve_right (by
   intro h
   rcases htop _ h with h | h | h | h <;> omega)
 by_cases h2:2∈A
 · exact L5_nonmem hsize hL h0 huA hu hc hp hl htop hR hC (fun _ => h2) hbad
 have h2R:2∉R A:=by
   intro h
   obtain ⟨a,ha,b,hb,hab,hs⟩:=mem_R.mp h
   have hna:a≠2:=fun e => h2 (e ▸ ha)
   have hnb:b≠2:=fun e => h2 (e ▸ hb)
   omega
 have hg:L-7∈A:=by
   simpa only [show (L-5)-2=L-7 by omega] using (hit 2 (by omega)).resolve_left h2
 have hn₂:L-2∉A:=by
   intro h
   rcases htop _ h with h | h | h | h <;> omega
 have hn₃:L-3∉A:=by
   intro h
   rcases htop _ h with h | h | h | h <;> omega
 obtain ⟨⟨w,hw⟩,huniq⟩:=odd_gap_exists_unique_double hmax h0 hl (by omega) hsize hR
 obtain ⟨hwL,hwA,hwlo,hwhi⟩:=mem_Wset.mp hw
 obtain ⟨hlo,hhi⟩:=odd_gap_pairs hmax hsize hw
 have hw₀:0<w:=by by_contra! h; exact hwA (by rwa [show w=0 by omega])
 have hwp:w≤L-2:=by
   by_contra! h
   exact hwA (by rwa [show w=L-1 by omega])
 have hin₂:w+2∈A:=(hhi (w+2) (by omega) (by omega)).resolve_right
   (by simpa only [show w+L-(w+2)=L-2 by omega] using hn₂)
 by_cases h3:3∈A
 · obtain ⟨hle,hm⟩:=hgen h1 3 h3 (by omega)
   have hα₂:α=2:=by
     obtain ⟨a,ha,b,hb,hab,hs⟩:=mem_R.mp hm
     have hna:a≠2:=fun e => h2 (e ▸ ha)
     have hnb:b≠2:=fun e => h2 (e ▸ hb)
     omega
   exact hwlo (by simpa only [show w+2-α=w by omega] using (hgen h1 _ hin₂ (by omega)).2)
 have hwP:w≤L-3:=by
   by_contra! hn
   have hw':w=L-2:=by omega
   have hh:=(hlo 3 (by omega)).resolve_left h3
   rcases htop _ hh with h | h | h | h <;> omega
 have hin₃:w+3∈A:=(hhi (w+3) (by omega) (by omega)).resolve_right
   (by simpa only [show w+L-(w+3)=L-3 by omega] using hn₃)
 have hnup:w+1∉A:=fun h =>
   hwhi (mem_R.mpr ⟨w+1,h,L-1,hp,by
     intro he
     have hwa:w+2=L:=by omega
     have:w=L-2:=by omega
     omega,by omega⟩)
 have hw₄:4≤w:=by
   by_contra! h
   have hw₁:w≠1:=fun e => hwA (e.symm ▸ h1)
   have hg₂:=hgen h1 (w+2) hin₂ (by omega)
   have hshift:w+2-α=1:=by
     obtain ⟨a,ha,b,hb,hab,hs⟩:=mem_R.mp hg₂.2
     have ha₂:a≠2:=fun e => h2 (e ▸ ha)
     have hb₂:b≠2:=fun e => h2 (e ▸ hb)
     have ha₃:a≠3:=fun e => h3 (e ▸ ha)
     have hb₃:b≠3:=fun e => h3 (e ▸ hb)
     have hau:a≠w+1:=fun e => hnup (e ▸ ha)
     have hbu:b≠w+1:=fun e => hnup (e ▸ hb)
     omega
   exact h2R (by simpa only [show w+3-α=2 by omega] using (hgen h1 _ hin₃ (by omega)).2)
 have hnlo:w-1∉A:=fun h =>
   hwlo (mem_R.mpr ⟨1,h1,w-1,h,by omega,by omega⟩)
 have huphi:(w+1)+L∈R A:=mem_R.mpr ⟨w+2,hin₂,L-1,hp,by
   intro h
   have hw':w=L-3:=by omega
   exact hwlo (mem_R.mpr ⟨1,h1,L-4,hc,by omega,by omega⟩),by omega⟩
 have hlohi:(w-1)+L∈R A:=mem_R.mpr ⟨w+3,hin₃,L-4,hc,by
   intro h
   have hw':w=L-7:=by omega
   exact hwA (by rwa [hw']),by omega⟩
 have hnnext:w+1∉R A:=by
   intro hr
   have hnprev:w-1∉R A:=by
     intro hz
     have h:=huniq (w+1) (w-1) (by
       by_contra! he
       have hw':w=L-1:=by omega
       exact hwA (by rwa [hw'])) hnup hr huphi (by omega) hnlo hz hlohi
     omega
   have hbad₂:w-2∉A:=fun h =>
     hnprev (mem_R.mpr ⟨1,h1,w-2,h,by omega,by omega⟩)
   exact h2 ((hlo 2 (by omega)).resolve_right hbad₂)
 have step (x:ℕ) (hx:x<w) (hne:2*x+1≠w) (hxA:x+1∈A):x∈A:=by
   apply (hlo x (by omega)).resolve_right
   intro h
   exact hnnext (mem_R.mpr ⟨x+1,hxA,w-x,h,by omega,by omega⟩)
 have lower_absent (x:ℕ) (hx:2≤x) (hbound:2*x ≤ w):x∉A:=by
   induction x using Nat.strongRecOn with
   | ind x ih =>
     intro ha
     by_cases he:x=2
     · exact h2 (he ▸ ha)
     have hprev:=step (x-1) (by omega) (by omega) (by simpa [show x-1+1=x by omega] using ha)
     exact ih (x-1) (by omega) (by omega) (by omega) hprev
 have hodd:w%2=1:=by
   by_contra! he
   have hmid:w-w/2=w/2:=by omega
   have hmem:=hlo (w/2) (by omega)
   rw [hmid,or_self] at hmem
   exact lower_absent _ (by omega) (by omega) hmem
 let t:=w/2+1
 have hw₇:7≤w:=by
   by_contra! he
   have hw':w=5:=by omega
   have ht:=(hlo 3 (by omega)).resolve_left h3
   exact h2 (by simpa only [show w-3=2 by omega] using ht)
 have ht:t∈A:=(hlo t (by dsimp [t]; omega)).resolve_right
   (lower_absent _ (by dsimp [t]; omega) (by dsimp [t]; omega))
 have ht':t+1∈A:=(hlo (t+1) (by dsimp [t]; omega)).resolve_right
   (lower_absent _ (by dsimp [t]; omega) (by dsimp [t]; omega))
 obtain ⟨hαt,hαR⟩:=hgen h1 t ht (by dsimp [t]; omega)
 have hαval:t-α=1:=by
   obtain ⟨a,ha,b,hb,hab,hs⟩:=mem_R.mp hαR
   have ha':a< t:=by omega
   have hb':b< t:=by omega
   have hsa:a≤1:=by
     by_contra! h
     exact lower_absent _ h (by dsimp [t] at *; omega) ha
   have hsb:b≤1:=by
     by_contra! h
     exact lower_absent _ h (by dsimp [t] at *; omega) hb
   omega
 exact h2R (by simpa only [show t+1-α=2 by omega] using (hgen h1 _ ht' (by dsimp [t]; omega)).2)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def extension_of_genA2 {A:Finset ℕ} {a₁ a₂ α n:ℕ}
   (hk:8≤A.card) (h0:0∈A) (ht:Top2 A) (ha:A12 A a₁ a₂)
   (hR:(R A).card=3*A.card-6) (hn:2*A.card≤n)
   (hα:0<α) (hgen:GenA2 A a₁ α) :
   3*A.card-3≤(R (insert n A)).card:=by
 let L:=2*A.card-3
 have hL:L+3=2*A.card:=by dsimp [L]; omega
 have hpred:L-1∈A:=by
   have h:=ht.1
   simpa only [show L-1=2*A.card-4 by dsimp [L]; omega] using h
 have hLmem:L∈A:=ht.2.1
 have hbound:∀ a∈A,a≤L:=ht.2.2
 have h:=one_max_growth_three hk hL h0 hpred hLmem hbound (by omega) (by omega) (n:=n)
   (by
     intro u hu huL htop hc hC
     apply L3_nonmem hL (by omega) h0 hu huL hc hpred hLmem htop (by omega) hC hα
     intro h1 a haA hapos
     have hm:=ha.2.2.2.2.1 1 h1 (by decide)
     have ha₁:a₁=1:=by have:=ha.1; omega
     exact hgen a haA (by omega) (by omega))
 omega
def extension_of_twice {A:Finset ℕ} {a₁ a₂ n:ℕ}
   (hk:8≤A.card) (h0:0∈A) (ht:Top2 A) (ha:A12 A a₁ a₂)
   (hR:(R A).card=3*A.card-6) (hn:2*A.card≤n) (htwo:a₂=2*a₁) :
   3*A.card-3≤(R (insert n A)).card:=by
 let L:=2*A.card-3
 have hL:L+3=2*A.card:=by dsimp [L]; omega
 have hpred:L-1∈A:=by
   have h:=ht.1
   simpa only [show L-1=2*A.card-4 by dsimp [L]; omega] using h
 have hLmem:L∈A:=ht.2.1
 have hbound:∀ a∈A,a≤L:=ht.2.2
 have h:=one_max_growth_three hk hL h0 hpred hLmem hbound (by omega) (by omega) (n:=n)
   (by
     intro u hu huL htop hc hC
     apply L5_nonmem hL (by omega) h0 hu huL hc hpred hLmem htop (by omega) hC
     intro h1
     have hm:=ha.2.2.2.2.1 1 h1 (by decide)
     have ha₂:a₂=2:=by have:=ha.1; omega
     exact ha₂ ▸ ha.2.2.2.1)
 omega
def p1:P1:=by
 intro A a₁ a₂ α n hk h0 ht hR hn ha hα hgen
 exact extension_of_genA2 hk h0 ht ha hR hn hα hgen
def p6:P6:=by
 intro A a₁ a₂ n hk h0 ht hR hn ha htwo
 exact extension_of_twice hk h0 ht ha hR hn htwo
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def p630_family_count {a b J:ℕ} (ha:0 < a) (hab:a < b) (hJ:1 ≤ J) :
   3*J + 2 ≤ (R ({0, a, b} ∪ (Icc 1 J).image (fun j => a + j*b))).card:=by
 let A:Finset ℕ:={0, a, b} ∪ (Icc 1 J).image (fun j => a + j*b)
 let U:=(Icc 1 (2*J-1)).image (fun j => 2*a+j*b)
 let V:=(Icc 1 (J+1)).image (fun j => a+j*b)
 have haA:a ∈ A:=by simp [A]
 have hbA:b ∈ A:=by simp [A]
 have hzA:0 ∈ A:=by simp [A]
 have hiA (i:ℕ) (hi:i ∈ Icc 1 J):a+i*b ∈ A :=
   mem_union_right _ (mem_image_of_mem _ hi)
 have addR {x y:ℕ} (hx:x ∈ A) (hy:y ∈ A) (hne:x ≠ y):x+y ∈ R A :=
   mem_R.mpr ⟨x,hx,y,hy,hne,rfl⟩
 have hU:U ⊆ R A:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
   obtain ⟨h₁,h₂⟩:=mem_Icc.mp hi
   by_cases h:i ≤ J
   · have hr:=addR haA (hiA i (mem_Icc.mpr ⟨h₁,h⟩)) (by nlinarith)
     convert hr using 1 <;> ring
   · have hlt:i-J < J:=by omega
     have hr:=addR (hiA (i-J) (mem_Icc.mpr ⟨by omega,by omega⟩))
       (hiA J (mem_Icc.mpr ⟨hJ,le_rfl⟩)) (by nlinarith)
     have he:i-J+J=i:=by omega
     rw [←he, Nat.add_mul]
     convert hr using 1 <;> ring
 have hV:V ⊆ R A:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
   obtain ⟨h₁,h₂⟩:=mem_Icc.mp hi
   by_cases h:i ≤ J
   · simpa using addR hzA (hiA i (mem_Icc.mpr ⟨h₁,h⟩)) (by nlinarith)
   · have he:i=J+1:=by omega
     rw [he]
     convert addR hbA (hiA J (mem_Icc.mpr ⟨hJ,le_rfl⟩)) (by nlinarith) using 1 <;> ring
 have huv:Disjoint U V:=by
   apply disjoint_left.mpr
   intro z hu hv
   obtain ⟨i,_,hui⟩:=mem_image.mp hu
   obtain ⟨j,_,hvj⟩:=mem_image.mp hv
   have he:=congrArg (· % b) (hui.trans hvj.symm)
   simp only [Nat.add_mul_mod_self_right] at he
   have hh:=Nat.mod_eq_of_lt hab
   rw [hh] at he
   by_cases h:2*a < b
   · rw [Nat.mod_eq_of_lt h] at he
     omega
   · have ht:2*a=b+(2*a-b):=by omega
     nth_rw 1 [ht] at he
     rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega:2*a-b < b)] at he
     omega
 have huv':Disjoint ({a,b}:Finset ℕ) (U ∪ V):=by
   apply disjoint_left.mpr
   intro z hz h
   simp only [mem_insert,mem_singleton] at hz
   rcases mem_union.mp h with h | h
   · obtain ⟨i,hi,he⟩:=mem_image.mp h
     have:=(mem_Icc.mp hi).1
     rcases hz with rfl | rfl <;> nlinarith
   · obtain ⟨i,hi,he⟩:=mem_image.mp h
     have:=(mem_Icc.mp hi).1
     rcases hz with rfl | rfl <;> nlinarith
 have hs:({a,b}:Finset ℕ) ⊆ R A:=by
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl
   · simpa using addR hzA haA (by omega)
   · simpa using addR hzA hbA (by omega)
 have hc:=card_le_card (union_subset hs (union_subset hU hV))
 rw [card_union_of_disjoint huv',card_union_of_disjoint huv] at hc
 have hu:U.card = 2*J-1:=by
   rw [card_image_of_injective _ (by intro i j hij; nlinarith), Nat.card_Icc]
   omega
 have hv:V.card = J+1:=by
   rw [card_image_of_injective _ (by intro i j hij; nlinarith), Nat.card_Icc]
   omega
 rw [hu,hv] at hc
 simp [ne_of_lt hab] at hc
 change 3*J + 2 ≤ (R A).card
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def ne_mul_of_lt {a b:ℕ} (ha:0 < a) (hab:a < b) (p q:ℕ):a + p * b ≠ q * b:=by
 intro h
 rcases Nat.lt_or_ge p q with hqp | hqp
 · have:(p + 1) * b ≤ q * b:=Nat.mul_le_mul_right b hqp
   nlinarith
 · have:q * b ≤ p * b:=Nat.mul_le_mul_right b hqp
   omega
def two_ne_mul_of_lt {a b:ℕ} (ha:0 < a) (hab:a < b) (h2:2 * a ≠ b) (p q:ℕ) :
   2 * a + p * b ≠ q * b:=by
 intro h
 rcases Nat.lt_or_ge p q with hqp | hqp
 swap
 · have:q * b ≤ p * b:=Nat.mul_le_mul_right b hqp
   omega
 · rcases Nat.lt_or_ge q (p + 2) with hq2 | hq2
   · have:q = p + 1:=by omega
     subst this; apply h2; nlinarith
   · have:(p + 2) * b ≤ q * b:=Nat.mul_le_mul_right b hq2
     nlinarith
def two_ne_one_of_lt {a b:ℕ} (ha:0 < a) (hab:a < b) (p q:ℕ) :
   2 * a + p * b ≠ a + q * b:=by
 intro h; exact ne_mul_of_lt ha hab p q (by omega)
def card_filter_lt_lt {A:Finset ℕ} {x y:ℕ} (hx:x ∈ A) (hxy:x < y) :
   (A.filter (· < x)).card < (A.filter (· < y)).card:=by
 apply card_lt_card
 refine ⟨fun z hz => ?_, fun h => ?_⟩
 · rw [mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hxy⟩
 · have:=h (mem_filter.mpr ⟨hx, hxy⟩)
   rw [mem_filter] at this; omega
def p630_struct {A:Finset ℕ} {a₁ a₂:ℕ} (ha1pos:0 < a₁) (h12:a₁ < a₂) (h22:2 * a₁ ≠ a₂)
   (ha3:a₁ + a₂ ∈ A) (ha4:a₁ + 2 * a₂ ∈ A)
   (hlow:∀ u ∈ A, u ≠ 0 → u ≠ a₁ → a₂ ≤ u)
   (hgap3:∀ u ∈ A, a₂ < u → a₁ + a₂ ≤ u) (hgap4:∀ u ∈ A, a₁ + a₂ < u → a₁ + 2 * a₂ ≤ u)
   (hgen:∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u ≠ a₂ → ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x + y = u)
   (htr:∀ u ∈ A, a₁ + 2 * a₂ < u → ∃ v w, v ∈ A ∧ w ∈ A ∧ a₂ ≤ v ∧ a₂ ≤ w ∧ v ≠ w ∧ v + w = u + a₁) :
   ∀ u, u ∈ A → a₂ < u → ∃ j, 1 ≤ j ∧ u = a₁ + j * a₂ ∧ ∀ i, 1 ≤ i → i ≤ j → a₁ + i * a₂ ∈ A:=by
 intro u
 induction u using Nat.strong_induction_on with
 | _ u ih =>
 intro hu hu2
 by_cases h3:u = a₁ + a₂
 · exact ⟨1, le_rfl, by rw [h3, one_mul], fun i h1 h2 => by rwa [show i = 1 by omega, one_mul]⟩
 by_cases h4:u = a₁ + 2 * a₂
 · refine ⟨2, by norm_num, h4, fun i h1 h2 => ?_⟩
   rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
   · rwa [one_mul]
   · exact ha4
 have hu4:a₁ + 2 * a₂ < u:=by
   have:=hgap3 u hu hu2; have:=hgap4 u hu (by omega); omega
 have form:∀ z, z ∈ A → z < u → z ≠ 0 →
     z = a₁ ∨ z = a₂ ∨ ∃ i, 1 ≤ i ∧ z = a₁ + i * a₂ ∧ ∀ i', 1 ≤ i' → i' ≤ i → a₁ + i' * a₂ ∈ A:=by
   intro z hz hzu hz0
   by_cases hz1:z = a₁
   · exact Or.inl hz1
   by_cases hz2:z = a₂
   · exact Or.inr (Or.inl hz2)
   have:=hlow z hz hz0 hz1
   exact Or.inr (Or.inr (ih z hzu hz (by omega)))
 obtain ⟨x, y, hx, hy, hx0, hy0, hxy, hs⟩:=hgen u hu (by omega) (by omega) (by omega)
 have hG:(∃ i, 1 ≤ i ∧ u = a₁ + (i + 1) * a₂ ∧ ∀ i', 1 ≤ i' → i' ≤ i → a₁ + i' * a₂ ∈ A) ∨
     ∃ m, u = 2 * a₁ + m * a₂:=by
   rcases form x hx (by omega) hx0 with rfl | rfl | ⟨i, hi1, rfl, hcl⟩ <;>
   rcases form y hy (by omega) hy0 with rfl | rfl | ⟨i', hi1', rfl, hcl'⟩
   · exact absurd rfl hxy
   · omega
   · exact Or.inr ⟨i', by omega⟩
   · omega
   · exact absurd rfl hxy
   · exact Or.inl ⟨i', hi1', by rw [add_mul, one_mul]; omega, hcl'⟩
   · exact Or.inr ⟨i, by omega⟩
   · exact Or.inl ⟨i, hi1, by rw [add_mul, one_mul]; omega, hcl⟩
   · exact Or.inr ⟨i + i', by rw [add_mul]; omega⟩
 rcases hG with ⟨i, hi1, hui, hcl⟩ | ⟨m, hm⟩
 · refine ⟨i + 1, by omega, hui, fun i' h1 h2 => ?_⟩
   rcases Nat.lt_or_ge i' (i + 1) with hlt | hge
   · exact hcl i' h1 (by omega)
   · rw [show i' = i + 1 by omega, ← hui]; exact hu
 · exfalso
   obtain ⟨v, w, hv, hw, hv2, hw2, hvw, hvws⟩:=htr u hu hu4
   have form':∀ z, z ∈ A → a₂ ≤ z → z + a₂ ≤ u + a₁ →
       z = a₂ ∨ ∃ i, 1 ≤ i ∧ z = a₁ + i * a₂:=by
     intro z hz hz2 hzu
     by_cases hza:z = a₂
     · exact Or.inl hza
     obtain ⟨i, hi, hzi, -⟩:=ih z (by omega) hz (by omega)
     exact Or.inr ⟨i, hi, hzi⟩
   rcases form' v hv hv2 (by omega) with rfl | ⟨i, hi, rfl⟩ <;>
   rcases form' w hw hw2 (by omega) with rfl | ⟨i', hi', rfl⟩
   · exact hvw rfl
   · exact two_ne_mul_of_lt ha1pos h12 h22 m (i' + 1) (by rw [add_mul, one_mul]; omega)
   · exact two_ne_mul_of_lt ha1pos h12 h22 m (i + 1) (by rw [add_mul, one_mul]; omega)
   · exact two_ne_one_of_lt ha1pos h12 m (i + i') (by rw [add_mul]; omega)
def p6_30:P6_30:=by
 intro A l a₁ a₂ a₃ a₄ hk hN hA12 ha3 hr3 ha4 hr4 hcase hsum hgen
 obtain ⟨h0, hl, hle, hgcd⟩:=hN
 obtain ⟨ha1pos, h12, ha1, ha2, hmin1, hmin2⟩:=hA12
 have hr0:(A.filter (· < 0)).card = 0:=by simp
 have hr1:(A.filter (· < a₁)).card = 1:=by
   rw [card_eq_one]; refine ⟨0, ?_⟩; ext x; simp only [mem_filter, mem_singleton]
   constructor
   · rintro ⟨hx, hxa⟩; by_contra h; have:=hmin1 x hx h; omega
   · rintro rfl; exact ⟨h0, ha1pos⟩
 have hr2:(A.filter (· < a₂)).card = 2:=by
   rw [card_eq_two]; refine ⟨0, a₁, by omega, ?_⟩; ext x
   simp only [mem_filter, mem_insert, mem_singleton]
   constructor
   · rintro ⟨hx, hxa⟩; by_contra h; push Not at h; have:=hmin2 x hx h.1 h.2; omega
   · rintro (rfl | rfl)
     · exact ⟨h0, by omega⟩
     · exact ⟨ha1, h12⟩
 have h23:a₂ < a₃:=by
   have hne0:a₃ ≠ 0:=by rintro rfl; omega
   have hne1:a₃ ≠ a₁:=by rintro rfl; omega
   have hne2:a₃ ≠ a₂:=by rintro rfl; omega
   have:=hmin2 a₃ ha3 hne0 hne1; omega
 have gap3:∀ u ∈ A, a₂ < u → a₃ ≤ u:=by
   intro u hu hu2; by_contra h
   have:=card_filter_lt_lt ha2 hu2; have:=card_filter_lt_lt hu (show u < a₃ by omega); omega
 have h34:a₃ < a₄:=by
   have hne0:a₄ ≠ 0:=by rintro rfl; omega
   have hne1:a₄ ≠ a₁:=by rintro rfl; omega
   have hne2:a₄ ≠ a₂:=by rintro rfl; omega
   have hne3:a₄ ≠ a₃:=by rintro rfl; omega
   have:=hmin2 a₄ ha4 hne0 hne1
   have:=gap3 a₄ ha4 (by omega); omega
 have gap4:∀ u ∈ A, a₃ < u → a₄ ≤ u:=by
   intro u hu hu3; by_contra h
   have:=card_filter_lt_lt ha3 hu3; have:=card_filter_lt_lt hu (show u < a₄ by omega); omega
 have small:∀ x ∈ A, x ≠ 0 → x < a₃ → x = a₁ ∨ x = a₂:=by
   intro x hx hx0 hxa
   by_cases h1:x = a₁
   · exact Or.inl h1
   · right; have:=hmin2 x hx hx0 h1
     by_contra h; have:=gap3 x hx (by omega); omega
 have h3eq:a₃ = a₁ + a₂:=by
   have hne0:a₃ ≠ 0:=by omega
   have hne1:a₃ ≠ a₁:=by omega
   obtain ⟨x, hx, y, hy, hxy, hs⟩:=mem_R.mp (hgen a₃ ha3 hne0 hne1 (by omega))
   rw [mem_erase] at hx hy
   rcases small x hx.2 hx.1 (by omega) with rfl | rfl <;>
     rcases small y hy.2 hy.1 (by omega) with rfl | rfl <;> omega
 have h22:2 * a₁ ≠ a₂:=by
   intro h22
   have hdiv:∀ u, u ∈ A → a₁ ∣ u:=by
     intro u
     induction u using Nat.strong_induction_on with
     | _ u ih =>
     intro hu
     by_cases hu0:u = 0
     · rw [hu0]; exact dvd_zero _
     by_cases hu1:u = a₁
     · rw [hu1]
     by_cases hu2:u = a₂
     · rw [hu2, ← h22]; exact Dvd.intro_left 2 rfl
     obtain ⟨x, hx, y, hy, hxy, hs⟩:=mem_R.mp (hgen u hu hu0 hu1 hu2)
     rw [mem_erase] at hx hy
     rw [← hs]
     exact dvd_add (ih x (by omega) hx.2) (ih y (by omega) hy.2)
   have:a₁ ∣ A.gcd id:=Finset.dvd_gcd (fun b hb => hdiv b hb)
   rw [hgcd] at this
   have:=Nat.dvd_one.mp this
   omega
 set B:=(A.erase 0).image (· - a₁) with hB
 set B':=((A.erase 0).erase a₁).image (· - a₁) with hB'
 have memB':∀ b, b ∈ B' ↔ ∃ u ∈ A, u ≠ 0 ∧ u ≠ a₁ ∧ u - a₁ = b:=by
   intro b; rw [hB', mem_image]
   constructor
   · rintro ⟨u, hu, rfl⟩; rw [mem_erase, mem_erase] at hu; exact ⟨u, hu.2.2, hu.2.1, hu.1, rfl⟩
   · rintro ⟨u, hu, h0', h1', rfl⟩; exact ⟨u, by rw [mem_erase, mem_erase]; exact ⟨h1', h0', hu⟩, rfl⟩
 have h0B:0 ∈ B:=by
   rw [hB, mem_image]; exact ⟨a₁, by rw [mem_erase]; exact ⟨by omega, ha1⟩, by simp⟩
 have hB'B:∀ b, b ∈ B' → b ∈ B:=by
   intro b hb; obtain ⟨u, hu, h0', -, rfl⟩:=(memB' b).mp hb
   rw [hB, mem_image]; exact ⟨u, by rw [mem_erase]; exact ⟨h0', hu⟩, rfl⟩
 have hB'shape:∀ b ∈ B', a₂ - a₁ ≤ b ∧ (b ≤ 2 * a₂ → b = a₂ - a₁ ∨ b = a₂ ∨ b = 2 * a₂):=by
   intro b hb; obtain ⟨u, hu, h0', h1', rfl⟩:=(memB' b).mp hb
   have hu2:=hmin2 u hu h0' h1'
   refine ⟨by omega, fun hb2 => ?_⟩
   by_cases hua:u = a₂
   · left; omega
   have:=gap3 u hu (by omega)
   by_cases hub:u = a₃
   · right; left; omega
   have:=gap4 u hu (by omega)
   right; right; omega
 have notR':∀ t, (t = a₂ - a₁ ∨ t = a₂ ∨ t = 2 * a₂) → t ∉ R B':=by
   intro t ht htR
   obtain ⟨v, hv, w, hw, hvw, hs⟩:=mem_R.mp htR
   obtain ⟨hv1, hv2⟩:=hB'shape v hv
   obtain ⟨hw1, hw2⟩:=hB'shape w hw
   have hv3:=hv2 (by omega); have hw3:=hw2 (by omega)
   rcases hv3 with h | h | h <;> rcases hw3 with h' | h' | h' <;> omega
 have inB':∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u - a₁ ∈ B':=fun u hu h0' h1' =>
   (memB' _).mpr ⟨u, hu, h0', h1', rfl⟩
 have inRB:∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u - a₁ ∈ R B:=by
   intro u hu h0' h1'
   have:=hmin2 u hu h0' h1'
   exact mem_R.mpr ⟨0, h0B, u - a₁, hB'B _ (inB' u hu h0' h1'), by omega, by omega⟩
 set D:=R B \ R B' with hD
 have hsub:({a₂ - a₁, a₂, 2 * a₂}:Finset ℕ) ⊆ D:=by
   intro t ht
   simp only [mem_insert, mem_singleton] at ht
   rw [hD, mem_sdiff]
   refine ⟨?_, notR' t ht⟩
   rcases ht with rfl | rfl | rfl
   · exact inRB a₂ ha2 (by omega) (by omega)
   · have:=inRB a₃ ha3 (by omega) (by omega); rwa [h3eq, Nat.add_sub_cancel_left] at this
   · have:=inRB a₄ ha4 (by omega) (by omega)
     rwa [show a₄ - a₁ = 2 * a₂ by omega] at this
 by_cases hc:4 ≤ D.card
 · exact Or.inr hc
 left
 have h3card:({a₂ - a₁, a₂, 2 * a₂}:Finset ℕ).card = 3 :=
   card_eq_three.mpr ⟨_, _, _, by omega, by omega, by omega, rfl⟩
 have hDeq:=eq_of_subset_of_card_le hsub (by omega)
 have htr:∀ u ∈ A, a₁ + 2 * a₂ < u → ∃ v w, v ∈ A ∧ w ∈ A ∧ a₂ ≤ v ∧ a₂ ≤ w ∧ v ≠ w ∧
     v + w = u + a₁:=by
   intro u hu hu4
   have hRB:=inRB u hu (by omega) (by omega)
   have hnD:u - a₁ ∉ D:=by
     rw [← hDeq]; simp only [mem_insert, mem_singleton]; omega
   have hR':u - a₁ ∈ R B':=by
     by_contra h; exact hnD (by rw [hD, mem_sdiff]; exact ⟨hRB, h⟩)
   obtain ⟨v', hv', w', hw', hvw', hs⟩:=mem_R.mp hR'
   obtain ⟨v, hv, hv0, hv1, rfl⟩:=(memB' v').mp hv'
   obtain ⟨w, hw, hw0, hw1, rfl⟩:=(memB' w').mp hw'
   have:=hmin2 v hv hv0 hv1; have:=hmin2 w hw hw0 hw1
   exact ⟨v, w, hv, hw, by omega, by omega, by omega, by omega⟩
 have hgen':∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u ≠ a₂ →
     ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x + y = u:=by
   intro u hu h0' h1' h2'
   obtain ⟨x, hx, y, hy, hxy, hs⟩:=mem_R.mp (hgen u hu h0' h1' h2')
   rw [mem_erase] at hx hy
   exact ⟨x, y, hx.2, hy.2, hx.1, hy.1, hxy, hs⟩
 have hst:=p630_struct ha1pos h12 h22 (by rwa [← h3eq]) (by rwa [show a₁ + 2 * a₂ = a₄ by omega])
   (fun u hu h0' h1' => hmin2 u hu h0' h1')
   (fun u hu h => by have:=gap3 u hu h; omega)
   (fun u hu h => by have:=gap4 u hu (by omega); omega) hgen' htr
 obtain ⟨J, hJ1, hlJ, hall⟩:=hst l hl (by have:=hle a₄ ha4; have:=gap4 l hl (by have:=hle a₄ ha4; omega); omega)
 have hAeq:A = {0, a₁, a₂} ∪ (Finset.Icc 1 J).image (fun j => a₁ + j * a₂):=by
   ext u
   simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_Icc]
   constructor
   · intro hu
     by_cases hu0:u = 0
     · exact Or.inl (Or.inl hu0)
     by_cases hu1:u = a₁
     · exact Or.inl (Or.inr (Or.inl hu1))
     by_cases hu2:u = a₂
     · exact Or.inl (Or.inr (Or.inr hu2))
     have:=hmin2 u hu hu0 hu1
     obtain ⟨j, hj1, rfl, -⟩:=hst u hu (by omega)
     refine Or.inr ⟨j, ⟨hj1, ?_⟩, rfl⟩
     by_contra hjJ
     have:=hle _ hu
     have:(J + 1) * a₂ ≤ j * a₂:=Nat.mul_le_mul_right a₂ (by omega)
     rw [add_mul, one_mul] at this; omega
   · rintro ((rfl | rfl | rfl) | ⟨j, ⟨hj1, hjJ⟩, rfl⟩)
     · exact h0
     · exact ha1
     · exact ha2
     · exact hall j hj1 hjJ
 have hcardA:A.card ≤ J + 3:=by
   have h1:=card_union_le ({0, a₁, a₂}:Finset ℕ) ((Finset.Icc 1 J).image (fun j => a₁ + j * a₂))
   have h2:({0, a₁, a₂}:Finset ℕ).card ≤ 3:=card_le_three
   have h3:=card_image_le (s:=Finset.Icc 1 J) (f:=fun j => a₁ + j * a₂)
   rw [Nat.card_Icc] at h3
   rw [← hAeq] at h1; omega
 have hcnt:=p630_family_count ha1pos h12 hJ1
 rw [← hAeq] at hcnt
 omega
end OMA.FL.S2
namespace OMA.FL
open Finset
def T3_oddPattern (l d m v:ℕ) (U:Finset ℕ):Finset ℕ :=
 insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
   ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
end OMA.FL
namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset
def gapSet (A:Finset ℕ) (l:ℕ):Finset ℕ :=
 (range l).filter fun w => w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A
def two_gap_stmt:Prop:=∀ (A:Finset ℕ) (l:ℕ), 5 ≤ A.card → 0 ∈ A → l ∈ A →
   (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → l + 3 ≤ 2 * A.card → (gapSet A l).card ≤ 2 
def two_gap_decomp_stmt:Prop:=∀ (A:Finset ℕ) (l:ℕ), 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
   l + 3 = 2 * A.card → (gapSet A l).card = 2 →
   ∃ w₁ w₂ v:ℕ, ∃ U:Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
     (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
     U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
     A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
             fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
           ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)) 
end OMA.FL
namespace OMA.FL
open Finset
def T3_ends (l e a b:ℕ):Finset ℕ :=
 (range (a + 1)).image (· * e) ∪ (range (b + 1)).image (l - · * e)
def T3_mem_ends {l e a b x:ℕ} :
   x ∈ T3_ends l e a b ↔ (∃ i ≤ a, x = i * e) ∨ (∃ i ≤ b, x = l - i * e):=by
 simp only [T3_ends, mem_union, mem_image, mem_range, Nat.lt_succ_iff]
 constructor
 · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
   · exact Or.inl ⟨i, hi, rfl⟩
   · exact Or.inr ⟨i, hi, rfl⟩
 · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
   · exact Or.inl ⟨i, hi, rfl⟩
   · exact Or.inr ⟨i, hi, rfl⟩
def T3_no_double (A:Finset ℕ) (l:ℕ):Prop :=
 ∀ w < l, w ∉ A → w ∈ R A → w + l ∉ R A
def T3_full_class_zero {A:Finset ℕ} {l c t:ℕ} (hl:27 ≤ l) (hl3:l % 3 = 0)
   (hc:c < 3) (hct:c ≠ t) (h₀:0 ∈ A)
   (honly:∀ x ∈ A, x % 3 = c ∨ x % 3 = t)
   (hfull:∀ x < l, x % 3 = c → x ∈ A) (hdbl:T3_no_double A l):c = 0:=by
 by_contra h
 have ht:t = 0:=by
   have h0:=honly 0 h₀
   omega
 interval_cases c
 · exact h rfl
 · have h5:5 ∉ A:=fun hx ↦ by have:=honly 5 hx; omega
   have h1:=hfull 1 (by omega) (by decide)
   have h4:=hfull 4 (by omega) (by decide)
   have h7:=hfull 7 (by omega) (by decide)
   have he:=hfull (l - 2) (by omega) (by omega)
   have hz:5 ∈ R A:=mem_R.mpr ⟨1, h1, 4, h4, by decide, by decide⟩
   exact hdbl 5 (by omega) h5 hz (mem_R.mpr ⟨7, h7, l - 2, he, by omega, by omega⟩)
 · have h7:7 ∉ A:=fun hx ↦ by have:=honly 7 hx; omega
   have h2:=hfull 2 (by omega) (by decide)
   have h5:=hfull 5 (by omega) (by decide)
   have h8:=hfull 8 (by omega) (by decide)
   have he:=hfull (l - 1) (by omega) (by omega)
   have hz:7 ∈ R A:=mem_R.mpr ⟨2, h2, 5, h5, by decide, by decide⟩
   exact hdbl 7 (by omega) h7 hz (mem_R.mpr ⟨8, h8, l - 1, he, by omega, by omega⟩)
end OMA.FL
namespace OMA.FL
open Finset
structure T3FiberCtx (A:Finset ℕ) (l m:ℕ) (U:Finset ℕ) (t:ℕ):Prop where
 mpos:0 < m
 multiple:m ∣ l
 lower:3 * m ≤ l
 tlt:t < m
 texcluded:t ∉ U
 ul:U ⊆ range m
 full:∀ x < l, x % m ∈ U → x ∈ A
 only:∀ x ∈ A, x < l → x % m ∈ U ∨ x % m = t
 bound:∀ x ∈ A, x ≤ l
 pair:∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < l ∧ x % m = t ∧ y % m = t
 covered:∀ w < l, w % m ≠ (t + t) % m → w ∈ A ∨ w ∈ R A ∨ w + l ∈ R A
 nodouble:T3_no_double A l
namespace T3FiberCtx
variable {A:Finset ℕ} {l m:ℕ} {U:Finset ℕ} {t:ℕ}
private def lift_full (H:T3FiberCtx A l m U t) {u j:ℕ}
   (hu:u ∈ U) (hj:m ∣ j) (hb:u + j < l):u + j ∈ A:=by
 apply H.full _ hb
 have h:u + j ≡ u [MOD m]:=Nat.add_modEq_left_iff.mpr hj
 have hr:(u+j) % m = u:=(show (u+j) % m = u % m from h).trans
   (Nat.mod_eq_of_lt (mem_range.mp (H.ul hu)))
 rwa [hr]
private def nonmem_of_residue (H:T3FiberCtx A l m U t) {x:ℕ}
   (hxl:x < l) (hxU:x % m ∉ U) (hxt:x % m ≠ t):x ∉ A:=by
 intro hx
 exact (H.only x hx hxl).elim hxU hxt
def cross_residues (H:T3FiberCtx A l m U t) {u v:ℕ}
   (hu:u ∈ U) (hv:v ∈ U) (hne:u ≠ v):(u + v) % m ∈ U ∨ (u + v) % m = t:=by
 have hul:=mem_range.mp (H.ul hu)
 have hvl:=mem_range.mp (H.ul hv)
 have hl:=H.lower
 have huv:u+v < l:=by omega
 by_contra! h
 have huA:=H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
 have hvA:=H.full v (by omega) (by rwa [Nat.mod_eq_of_lt hvl])
 have h₁:=H.lift_full hu (dvd_refl m) (by omega:u+m < l)
 have h₂:=H.lift_full hv (Nat.dvd_sub H.multiple (dvd_refl m)) (by omega:v+(l-m) < l)
 have hdiff:u+m ≠ v+(l-m):=by omega
 exact H.nodouble (u+v) huv (H.nonmem_of_residue huv h.1 h.2)
   (mem_R.mpr ⟨u,huA,v,hvA,hne,rfl⟩) (mem_R.mpr ⟨_,h₁,_,h₂,hdiff,by omega⟩)
def cross_thin (H:T3FiberCtx A l m U t) {u:ℕ}
   (hu:u ∈ U):(u+t) % m ∈ U ∨ (u+t) % m = t:=by
 obtain ⟨x,hx,y,hy,hxy,hyl,hxr,hyr⟩:=H.pair
 have hul:=mem_range.mp (H.ul hu)
 have hl:=H.lower
 have hm:=H.mpos
 have hmod:x ≡ y [MOD m]:=hxr.trans hyr.symm
 have hdiv:=hmod.dvd'
 have hgap:m ≤ y-x:=Nat.le_of_dvd (by omega) hdiv
 have hs:u+x < l:=by omega
 have hres:(u+x)%m = (u+t)%m:=by
   have hxt:x ≡ t [MOD m]:=hxr.trans (Nat.mod_eq_of_lt H.tlt).symm
   exact (Nat.ModEq.refl u).add hxt
 by_contra! h
 have hn:u+x ∉ A:=H.nonmem_of_residue hs (hres ▸ h.1) (hres ▸ h.2)
 have huA:=H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
 have hi:=H.lift_full hu (Nat.dvd_sub H.multiple hdiv)
   (by omega:u+(l-(y-x)) < l)
 have hu_ne:u ≠ x:=by
   intro eq
   have h':u = t:=by
     rw [← eq, Nat.mod_eq_of_lt hul] at hxr
     exact hxr
   exact H.texcluded (h' ▸ hu)
 have hi_ne:u+(l-(y-x)) ≠ y:=by
   intro he
   have r:(u+(l-(y-x)))%m = u:=by
     have hh:u+(l-(y-x)) ≡ u [MOD m]:=Nat.add_modEq_left_iff.mpr (Nat.dvd_sub H.multiple hdiv)
     exact (show (u+(l-(y-x)))%m = u%m from hh).trans (Nat.mod_eq_of_lt hul)
   rw [he, hyr] at r
   exact H.texcluded (r.symm ▸ hu)
 exact H.nodouble (u+x) hs hn (mem_R.mpr ⟨u,huA,x,hx,hu_ne,rfl⟩)
   (mem_R.mpr ⟨_,hi,y,hy,hi_ne,by omega⟩)
def double_residues (H:T3FiberCtx A l m U t) (h5:5 * m ≤ l) {u:ℕ}
   (hu:u ∈ U):(u+u) % m ∈ U ∨ (u+u) % m = t:=by
 have hul:=mem_range.mp (H.ul hu)
 have hm:=H.mpos
 have hs:u+u+m < l:=by omega
 have hres:(u+u+m) % m = (u+u) % m:=Nat.add_modEq_left_iff.mpr (dvd_refl _)
 by_contra! h
 have hn:=H.nonmem_of_residue hs (hres ▸ h.1) (hres ▸ h.2)
 have h₀:=H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
 have h₁:=H.lift_full hu (dvd_refl m) (by omega:u+m < l)
 have h₂:=H.lift_full hu (dvd_mul_left m 2) (by omega:u+2*m < l)
 have h₃:=H.lift_full hu (Nat.dvd_sub H.multiple (dvd_refl m)) (by omega:u+(l-m) < l)
 exact H.nodouble (u+u+m) hs hn (mem_R.mpr ⟨_,h₀,_,h₁,by omega,by omega⟩)
   (mem_R.mpr ⟨_,h₂,_,h₃,by omega,by omega⟩)
def diagonal_cover (H:T3FiberCtx A l m U t) {w:ℕ}
   (hwl:w < m) (hwU:w ∉ U) (hwt:w ≠ t) (hw2t:w ≠ (t+t)%m) :
   ∃ u ∈ U, (u+u)%m = w:=by
 have hl:=H.lower
 have hwmod:=Nat.mod_eq_of_lt hwl
 have hwl':w < l:=by omega
 have hc:=H.covered w hwl' (by rwa [hwmod])
 have hnot:w ∉ A:=H.nonmem_of_residue hwl' (hwmod.symm ▸ hwU) (hwmod.symm ▸ hwt)
 have hs:∃ s ∈ R A, s % m = w:=by
   rcases hc with h | h | h
   · exact (hnot h).elim
   · exact ⟨w,h,hwmod⟩
   · refine ⟨w+l,h,?_⟩
     exact (show (w+l)%m=w%m from Nat.add_modEq_left_iff.mpr H.multiple).trans hwmod
 obtain ⟨s,hs,hsm⟩:=hs
 obtain ⟨x,hx,y,hy,hne,rfl⟩:=mem_R.mp hs
 have hx':=H.bound x hx
 have hy':=H.bound y hy
 have hxlt:x < l:=by
   by_contra! h
   have hxEq:x=l:=by omega
   have hyl:y < l:=by omega
   have hm0:(l+y)%m=y%m:=Nat.add_modEq_right_iff.mpr H.multiple
   rw [hxEq,hm0] at hsm
   exact (H.only y hy hyl).elim (fun e ↦ hwU (hsm ▸ e)) (fun e ↦ hwt (hsm.symm.trans e))
 have hylt:y < l:=by
   by_contra! h
   have hyEq:y=l:=by omega
   have hm0:(x+l)%m=x%m:=Nat.add_modEq_left_iff.mpr H.multiple
   rw [hyEq,hm0] at hsm
   exact (H.only x hx hxlt).elim (fun e ↦ hwU (hsm ▸ e)) (fun e ↦ hwt (hsm.symm.trans e))
 have he:(x%m+y%m)%m=w:=by rw [← Nat.add_mod, hsm]
 rcases H.only x hx hxlt with hxU | hxt <;> rcases H.only y hy hylt with hyU | hyt
 · by_cases hh:x%m=y%m
   · exact ⟨_,hxU,by rwa [← hh] at he⟩
   · exact ((H.cross_residues hxU hyU hh).elim (fun h ↦ hwU (he ▸ h))
       (fun h ↦ hwt (he.symm.trans h))).elim
 · rw [hyt] at he
   exact ((H.cross_thin hxU).elim (fun h ↦ hwU (he ▸ h)) (fun h ↦ hwt (he.symm.trans h))).elim
 · rw [hxt,add_comm] at he
   exact ((H.cross_thin hyU).elim (fun h ↦ hwU (he ▸ h)) (fun h ↦ hwt (he.symm.trans h))).elim
 · rw [hxt,hyt] at he
   exact (hw2t he.symm).elim
def ratio_lt_five (H:T3FiberCtx A l m U t) (hm:5 ≤ m)
   (hU:U.card = (m-1)/2):l < 5*m:=by
 by_contra! h
 let E:=U ∪ {t,(t+t)%m}
 have hcard:E.card < m:=by
   have hle:E.card ≤ U.card + 2:=by
     refine (card_union_le ..).trans (add_le_add_right ?_ _)
     exact (card_insert_le ..).trans (by simp)
   omega
 have hnot:¬ range m ⊆ E:=by
   intro hsub
   have hh:=card_le_card hsub
   rw [card_range] at hh
   omega
 obtain ⟨w,hw,hwE⟩:=not_subset.mp hnot
 simp only [E,mem_union,mem_insert,mem_singleton,not_or] at hwE
 obtain ⟨u,hu,rfl⟩:=H.diagonal_cover (mem_range.mp hw) hwE.1 hwE.2.1 hwE.2.2
 exact (H.double_residues h hu).elim hwE.1 hwE.2.1
end T3FiberCtx
end OMA.FL
namespace OMA.FL
open Finset
def T3_residue_classes_small {m:ℕ} [NeZero m] (hm:Odd m)
   (U:Finset (ZMod m)) {v:ZMod m} (hv:v ≠ 0)
   (hshift:∀ u ∈ U, u ≠ 0 → u + v ∈ U)
   (hdouble:∀ u ∈ U, u ≠ 0 → u + u ∉ U)
   (hadd:∀ u ∈ U, ∀ w ∈ U, u ≠ w → u + w ∈ U ∨ u + w = v) :
   U.card ≤ 2:=by
 classical
 let H:AddSubgroup (ZMod m):=AddSubgroup.zmultiples v
 have hvH:v ∈ H:=AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
 have hnH (j:ℕ):j • v ∈ H:=H.nsmul_mem hvH j
 have hperiod (x:ZMod m):m • x = 0:=by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
 have fwd {x:ZMod m} (hx:x ∈ U) (n:ℕ)
     (havoid:∀ i < n, x + i • v ≠ 0):x + n • v ∈ U:=by
   induction n with
   | zero => simpa using hx
   | succ i ih =>
     rw [succ_nsmul, ← add_assoc]
     exact hshift _ (ih (fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj)))
       (havoid i (Nat.lt_succ_self i))
 have avoids {x:ZMod m} (hx:x ∉ H) (j:ℕ):x + j • v ≠ 0:=by
   intro h
   apply hx
   have hn:=H.neg_mem (hnH j)
   convert hn using 1
   exact eq_neg_of_add_eq_zero_left h
 have backwards {x:ZMod m} (hx:x ∉ H) (hnext:x + v ∈ U):x ∈ U:=by
   have hnext':x + v ∉ H:=fun h ↦ hx (by simpa using H.sub_mem h hvH)
   have hf:=fwd hnext (m - 1) (fun j _ ↦ avoids hnext' j)
   have hsum:v + (m - 1) • v = 0:=by
     rw [← succ_nsmul', show m - 1 + 1 = m by have:=NeZero.ne m; omega, hperiod]
   rw [add_assoc, hsum, add_zero] at hf
   exact hf
 have half_in {x:ZMod m} (hx:x + x ∈ H):x ∈ H:=by
   obtain ⟨r, hr⟩:=hm
   have hm':m = r + r + 1:=by omega
   have hp:(r + r + 1) • x = 0:=(congrArg (fun t:ℕ ↦ t • x) hm').symm.trans (hperiod x)
   rw [add_nsmul, add_nsmul, one_nsmul] at hp
   have haux:x = -(r • (x + x)):=by
     rw [nsmul_add]
     exact eq_neg_of_add_eq_zero_right hp
   rw [haux]
   exact H.neg_mem (H.nsmul_mem hx r)
 have hinside:∀ u ∈ U, u ∈ H:=by
   intro u hu
   by_contra huH
   have hu0:u ≠ 0:=by intro h; exact huH (h ▸ H.zero_mem)
   have hu2H:u + u ∉ H:=fun h ↦ huH (half_in h)
   have huneq:u ≠ u + v:=by
     intro h
     apply hv
     exact add_left_cancel (h.symm.trans (add_zero u).symm)
   have hsum:=hadd u hu (u + v) (hshift u hu hu0) huneq
   rw [← add_assoc] at hsum
   rcases hsum with hs | hs
   · exact hdouble u hu hu0 (backwards hu2H hs)
   · apply hu2H
     have he:u + u = 0:=add_right_cancel (hs.trans (zero_add v).symm)
     exact he ▸ H.zero_mem
 have hreach {x:ZMod m} (hx:x ∈ H):∃ j:ℕ, x + j • v = 0:=by
   obtain ⟨z, hz⟩:=AddSubgroup.mem_zmultiples_iff.mp hx
   refine ⟨((-z:ℤ):ZMod m).val, ?_⟩
   rw [← hz, zsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, Int.cast_neg, neg_mul,
     add_neg_cancel]
 have hsub:U ⊆ ({0, -v}:Finset (ZMod m)):=by
   intro x hx
   let j:=Nat.find (hreach (hinside x hx))
   have hj:x + j • v = 0:=Nat.find_spec (hreach (hinside x hx))
   by_cases hj':j < 2
   · have hcases:j = 0 ∨ j = 1:=by omega
     rcases hcases with h | h
     · simp only [h, zero_nsmul, add_zero] at hj
       simp [hj]
     · simp only [h, one_nsmul] at hj
       simp [eq_neg_of_add_eq_zero_left hj]
   · have hav:∀ i < j, x + i • v ≠ 0:=fun i hi h ↦
       (not_le_of_gt hi) (Nat.find_min' (hreach (hinside x hx)) h)
     have h1:=fwd hx (j - 1) (fun i hi ↦ hav i (by omega))
     have h2:=fwd hx (j - 2) (fun i hi ↦ hav i (by omega))
     have hj1:x + (j - 1) • v = -v:=by
       apply eq_neg_of_add_eq_zero_left
       rw [add_assoc, ← succ_nsmul, show j - 1 + 1 = j by omega, hj]
     have hj2:x + (j - 2) • v = -v + -v:=by
       rw [← neg_add]
       apply eq_neg_of_add_eq_zero_left
       rw [add_assoc, ← two_nsmul, ← add_nsmul, show j - 2 + 2 = j by omega, hj]
     rw [hj1] at h1
     rw [hj2] at h2
     exact (hdouble (-v) h1 (neg_ne_zero.mpr hv) h2).elim
 exact (card_le_card hsub).trans (card_insert_le .. |>.trans (by simp))
end OMA.FL
namespace OMA.FL
open Finset
namespace T3FiberCtx
variable {A:Finset ℕ} {l m:ℕ} {U:Finset ℕ} {t:ℕ}
private def mod_two_cases {m x:ℕ} (hx:x < 2*m) :
   x % m = x ∨ x % m + m = x:=by
 by_cases h:x < m
 · exact Or.inl (Nat.mod_eq_of_lt h)
 · right
   rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
   omega
def card_full_le_two (H:T3FiberCtx A l m U t) (hm:Odd m) (h₀:0 ∈ U)
   (ht:0 < t) (h2t:(t+t)%m ∉ U) (hU:U.card = (m-1)/2):U.card ≤ 2:=by
 let t₂:=(t+t)%m
 let E:=insert t (insert t₂ U)
 let D:=range m \ E
 let P:=(U.erase 0).image (fun u ↦ (u+u)%m)
 have hmp:=H.mpos
 have htm:=H.tlt
 have ht₂:t₂ < m:=Nat.mod_lt _ hmp
 have htt:t ≠ t₂:=by
   have h:=mod_two_cases (m:=m) (x:=t+t) (by omega)
   change t₂ = t + t ∨ t₂ + m = t + t at h
   omega
 have hE:E ⊆ range m:=by
   intro u hu
   simp only [E, mem_insert] at hu
   rcases hu with rfl | rfl | hu
   · exact mem_range.mpr htm
   · exact mem_range.mpr ht₂
   · exact H.ul hu
 have hEc:E.card = U.card + 2:=by
   dsimp [E]
   rw [card_insert_of_notMem, card_insert_of_notMem h2t]
   simp [mem_insert, htt, H.texcluded]
 have hDc:D.card = U.card - 1:=by
   dsimp [D]
   rw [card_sdiff_of_subset hE, card_range, hEc]
   obtain ⟨r,hr⟩:=hm
   omega
 have hP:P.card = U.card - 1:=by
   dsimp [P]
   rw [card_image_of_injOn, card_erase_of_mem h₀]
   intro x hx y hy e
   have hx':=mem_range.mp (H.ul (mem_of_mem_erase hx))
   have hy':=mem_range.mp (H.ul (mem_of_mem_erase hy))
   have ex:=mod_two_cases (m:=m) (x:=x+x) (by omega)
   have ey:=mod_two_cases (m:=m) (x:=y+y) (by omega)
   change (x+x)%m = (y+y)%m at e
   obtain ⟨r,hr⟩:=hm
   omega
 have hDsub:D ⊆ P:=by
   intro w hw
   obtain ⟨hwl,hwn⟩:=mem_sdiff.mp hw
   simp only [E, mem_insert, not_or] at hwn
   obtain ⟨u,hu,he⟩:=H.diagonal_cover (mem_range.mp hwl) hwn.2.2 hwn.1 hwn.2.1
   have hu0:u ≠ 0:=by
     intro e
     subst u
     have hw0:w = 0:=by simpa using he.symm
     exact hwn.2.2 (hw0 ▸ h₀)
   exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hu0,hu⟩, he⟩
 have hDP:D = P:=eq_of_subset_of_card_le hDsub (by omega)
 have hnot (u:ℕ) (hu:u ∈ U) (hu0:u ≠ 0):(u+u)%m ∉ U:=by
   have hp:(u+u)%m ∈ P:=mem_image.mpr ⟨u,mem_erase.mpr ⟨hu0,hu⟩,rfl⟩
   rw [← hDP] at hp
   have hh:=(mem_sdiff.mp hp).2
   simp only [E, mem_insert, not_or] at hh
   exact hh.2.2
 let:NeZero m:=⟨by omega⟩
 let V:=U.image (Nat.cast:ℕ → ZMod m)
 let v:ZMod m:=t
 have hv:v ≠ 0:=by
   intro hv0
   have:=congrArg ZMod.val hv0
   change (t:ZMod m).val = (0:ZMod m).val at this
   rw [ZMod.val_natCast_of_lt htm, ZMod.val_zero] at this
   omega
 have hV (z:ZMod m):z ∈ V ↔ z.val ∈ U:=by
   constructor
   · intro hz
     obtain ⟨u,hu,rfl⟩:=mem_image.mp hz
     rwa [ZMod.val_natCast_of_lt (mem_range.mp (H.ul hu))]
   · intro h
     exact mem_image.mpr ⟨z.val,h,ZMod.natCast_zmod_val z⟩
 have valadd (x y:ZMod m):(x+y).val = (x.val+y.val)%m:=by
   rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
 have hvval:v.val = t:=ZMod.val_natCast_of_lt htm
 have hshift:∀ u ∈ V, u ≠ 0 → u + v ∈ V:=by
   intro u hu hu0
   have hui:=(hV u).mp hu
   have hult:=mem_range.mp (H.ul hui)
   have hp:u.val ≠ 0:=by
     intro h
     apply hu0
     have:=ZMod.natCast_zmod_val u
     simp [h] at this
     exact this.symm
   apply (hV (u+v)).mpr
   rw [valadd, hvval]
   rcases H.cross_thin hui with h | h
   · exact h
   · have hcases:=mod_two_cases (m:=m) (x:=u.val+t) (by omega)
     omega
 have hdouble:∀ u ∈ V, u ≠ 0 → u + u ∉ V:=by
   intro u hu hu0 ht'
   have huval:u.val ≠ 0:=by
     intro he
     apply hu0
     have:=ZMod.natCast_zmod_val u
     simp [he] at this
     exact this.symm
   have:=(hV (u+u)).mp ht'
   rw [valadd] at this
   exact hnot _ ((hV u).1 hu) huval this
 have hadd:∀ u ∈ V, ∀ w ∈ V, u ≠ w → u+w ∈ V ∨ u+w = v:=by
   intro u hu w hw hne
   have hneval:u.val ≠ w.val:=by
     intro h
     apply hne
     simpa using congrArg (Nat.cast:ℕ → ZMod m) h
   rcases H.cross_residues ((hV u).1 hu) ((hV w).1 hw) hneval with h | h
   · exact Or.inl ((hV _).2 (by rwa [valadd]))
   · right
     have hh:(u+w).val = v.val:=by rw [valadd, hvval, h]
     simpa using congrArg (Nat.cast:ℕ → ZMod m) hh
 have hvc:V.card = U.card:=by
   dsimp [V]
   apply card_image_of_injOn
   intro x hx y hy h
   have h₁:=mem_range.mp (H.ul hx)
   have h₂:=mem_range.mp (H.ul hy)
   exact (ZMod.val_natCast_of_lt h₁).symm.trans ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt h₂))
 rw [← hvc]
 exact T3_residue_classes_small hm V hv hshift hdouble hadd
end T3FiberCtx
end OMA.FL
namespace OMA.FL
open Finset
private def reduction_mod {a n m:ℕ} (h:m ∣ n):(a%n)%m = a%m :=
 (Nat.mod_modEq a n).of_dvd h
def T3_fiber_pattern {A:Finset ℕ} {l w₁ w₂ v m:ℕ} {U:Finset ℕ}
   (hw:w₁ < w₂) (hwl:w₂ < l) (hW:gapSet A l = {w₁,w₂})
   (hv:v < l) (hhalf:(2*v)%l = w₂)
   (hm:0 < m) (hlm:m ∣ l) (hdm:m ∣ w₂-w₁) (hl3:3*m ≤ l)
   (hU:U ⊆ range m) (ht:v%m ∉ U)
   (hbound:∀ x ∈ A, x ≤ l)
   (hA:A = T3_oddPattern l (w₂-w₁) m v U) (hdbl:T3_no_double A l) :
   T3FiberCtx A l m U (v%m) ∧ ((v%m)+(v%m))%m ∉ U:=by
 let d:=w₂-w₁
 have hlo:0 < l:=by omega
 have hmod (i:ℕ):((v+i*d)%l)%m = v%m:=by
   rw [reduction_mod hlm]
   exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hdm i):v+i*d ≡ v [MOD m])
 have hfull (x:ℕ) (hx:x < l) (hxu:x%m ∈ U):x ∈ A:=by
   rw [hA,T3_oddPattern]
   apply mem_insert_of_mem
   apply mem_union_left
   refine mem_image.mpr ⟨(x%m,x/m),mem_product.mpr ⟨hxu,mem_range.mpr ?_⟩,?_⟩
   · rwa [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel hlm]
   · simpa only [Nat.mul_comm (x / m) m] using Nat.mod_add_div x m
 have honly (x:ℕ) (hx:x ∈ A) (hxl:x < l):x%m ∈ U ∨ x%m = v%m:=by
   rw [hA,T3_oddPattern,mem_insert] at hx
   rcases mem_union.mp (hx.resolve_left hxl.ne) with hx | hx
   · obtain ⟨⟨u,j⟩,h,rfl⟩:=mem_image.mp hx
     obtain ⟨hu,_⟩:=mem_product.mp h
     left
     change (u+j*m)%m ∈ U
     have he:(u+j*m)%m = u%m:=Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
     rwa [he,Nat.mod_eq_of_lt (mem_range.mp (hU hu))]
   · obtain ⟨i,_,rfl⟩:=mem_image.mp hx
     exact Or.inr (hmod i)
 have hratio:3 ≤ l/m:=by
   apply (Nat.le_div_iff_mul_le hm).mpr
   omega
 have thin_mem (i:ℕ) (hi:i < (l/m+1)/2):(v+i*d)%l ∈ A:=by
   rw [hA,T3_oddPattern]
   exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
 have h0:=thin_mem 0 (by omega)
 rw [zero_mul,add_zero,Nat.mod_eq_of_lt hv] at h0
 have h1:=thin_mem 1 (by omega)
 rw [one_mul] at h1
 have hne:(v+d)%l ≠ v:=by
   intro he
   have hm':v+d ≡ v [MOD l]:=he.trans (Nat.mod_eq_of_lt hv).symm
   have hdv:=Nat.add_modEq_left_iff.mp hm'
   have:=Nat.le_of_dvd (show 0 < d by dsimp [d]; omega) hdv
   dsimp [d] at this
   omega
 have hlo₁:(v+d)%l < l:=Nat.mod_lt _ hlo
 have h1mod:((v+d)%l)%m = v%m:=by simpa using hmod 1
 have hpair:∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < l ∧ x%m = v%m ∧ y%m = v%m:=by
   rcases lt_or_gt_of_ne hne with h | h
   · exact ⟨_,h1,v,h0,h,hv,h1mod,rfl⟩
   · exact ⟨v,h0,_,h1,h,hlo₁,rfl,h1mod⟩
 have hw₂:w₂%m = ((v%m)+(v%m))%m:=by
   rw [← hhalf,reduction_mod hlm,← Nat.add_mod,two_mul]
 have hw₁:w₁%m = w₂%m:=by
   have hh:w₁+(w₂-w₁) ≡ w₁ [MOD m]:=Nat.add_modEq_left_iff.mpr hdm
   rw [show w₁+(w₂-w₁) = w₂ by omega] at hh
   exact hh.symm
 have hw₂W:w₂ ∈ gapSet A l:=by rw [hW]; simp
 have hw₂A:w₂ ∉ A:=(mem_filter.mp hw₂W).2.1
 refine ⟨⟨hm,hlm,hl3,Nat.mod_lt _ hm,ht,hU,hfull,honly,hbound,hpair,?_,hdbl⟩,?_⟩
 · intro w hwl hwmod
   by_contra! h
   have hmem:w ∈ gapSet A l:=mem_filter.mpr ⟨mem_range.mpr hwl,h⟩
   rw [hW] at hmem
   simp only [mem_insert,mem_singleton] at hmem
   rcases hmem with rfl | rfl
   · exact hwmod (hw₁.trans hw₂)
   · exact hwmod hw₂
 · intro h
   exact hw₂A (hfull _ hwl (hw₂.symm ▸ h))
def T3_pattern_zero_full {A:Finset ℕ} {l w₁ w₂ v m:ℕ} {U:Finset ℕ}
   (hm:0 < m) (hlm:l = 3*m) (hw₁:0 < w₁) (hw:w₁ < w₂) (hwl:w₂ < l)
   (hdm:m ∣ w₂-w₁) (hv:v < l) (hhalf:(2*v)%l = w₂)
   (h0:0 ∈ A) (hA:A = T3_oddPattern l (w₂-w₁) m v U):0 ∈ U:=by
 by_contra h
 let d:=w₂-w₁
 have hlo:0 < l:=by omega
 have hr:l/m = 3:=by rw [hlm, mul_comm, Nat.mul_div_cancel_left _ hm]
 rw [hA,T3_oddPattern,hr,mem_insert] at h0
 rcases mem_union.mp (h0.resolve_left (by omega)) with hf | ht
 · obtain ⟨⟨u,j⟩,hu,he⟩:=mem_image.mp hf
   have hU:=(mem_product.mp hu).1
   change u+j*m = 0 at he
   have hu0:u = 0:=by omega
   exact h (hu0 ▸ hU)
 · obtain ⟨i,hi,he⟩:=mem_image.mp ht
   change (v+i*d)%l = 0 at he
   have hil:i < 2:=by simpa using mem_range.mp hi
   have hv0:v≠0:=by
     intro h
     rw [h, mul_zero, Nat.zero_mod] at hhalf
     omega
   have hi1:i = 1:=by
     have hi0:i≠0:=by
       intro hi0
       rw [hi0, zero_mul, add_zero, Nat.mod_eq_of_lt hv] at he
       exact hv0 he
     omega
   rw [hi1,one_mul] at he
   have hvd:v+d = l:=by
     have hdl:d < l:=by dsimp [d]; omega
     by_cases hr':v+d < l
     · rw [Nat.mod_eq_of_lt hr'] at he
       omega
     · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
       omega
   have hmv:m ∣ v:=by
     have hml:m ∣ l:=by rw [hlm]; exact dvd_mul_left _ _
     have:=Nat.dvd_sub hml hdm
     rwa [show l-d = v by omega] at this
   obtain ⟨j,hj⟩:=hmv
   have hj':j < 3:=by
     apply (Nat.lt_of_mul_lt_mul_left (a:=m))
     rw [← hj, mul_comm m 3, ← hlm]
     exact hv
   have hvCases:v = m ∨ v = 2*m:=by
     interval_cases j <;> simp_all [mul_two, two_mul] <;> omega
   have hsum:d = w₂:=by
     rcases hvCases with he' | he'
     · rw [he',Nat.mod_eq_of_lt (by omega)] at hhalf
       omega
     · rw [he',Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hhalf
       omega
   dsimp [d] at hsum
   omega
end OMA.FL
namespace OMA.FL
open Finset
def T3_eq_no_double {A:Finset ℕ} {l:ℕ} (hcard:3 ≤ A.card)
   (hl:l + 3 = 2 * A.card) (h0:0 ∈ A) (htop:l ∈ A)
   (hbound:∀ a ∈ A, a ≤ l)
   (hW:((range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)).card ≤ 2)
   (hR:(R A).card = 3 * A.card - 7) :
   ((range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)).card = 2 ∧ T3_no_double A l:=by
 let D:=range l \ A
 let L:=D.filter (· ∈ R A)
 let U:=D.filter (fun w ↦ w + l ∈ R A)
 let W:=(range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)
 let B:=A.erase 0
 let C:=A.erase l
 let E:=C.erase 0
 have hl0:0 < l:=by omega
 have hC:range l ∩ A = C:=by
   ext x
   simp only [mem_inter, mem_range, mem_erase, C]
   constructor
   · rintro ⟨h, hx⟩
     exact ⟨h.ne, hx⟩
   · rintro ⟨h, hx⟩
     exact ⟨lt_of_le_of_ne (hbound x hx) h, hx⟩
 have hDcard:D.card = l + 1 - A.card:=by
   have h:=card_sdiff_add_card_inter (s:=range l) (t:=A)
   change D.card + (range l ∩ A).card = (range l).card at h
   rw [hC, card_range, show C.card = A.card - 1 by exact card_erase_of_mem htop] at h
   omega
 have hW_eq:W = D \ (L ∪ U):=by
   ext w
   simp [W, D, L, U, mem_sdiff, mem_filter, mem_range, not_or]
   tauto
 have hDU:=card_sdiff_add_card_eq_card
   (show L ∪ U ⊆ D from union_subset (filter_subset ..) (filter_subset ..))
 rw [← hW_eq, hDcard] at hDU
 have hLU:=card_union_add_card_inter L U
 let S:=B ∪ L
 let T:=(E ∪ U).image (· + l)
 have hSB:Disjoint B L:=by
   apply disjoint_left.mpr
   intro x hx hx'
   exact (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_of_mem_erase hx)
 have hTE:Disjoint E U:=by
   apply disjoint_left.mpr
   intro x hx hx'
   exact (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_of_mem_erase (mem_of_mem_erase hx))
 have hS:S ⊆ R A:=by
   intro x hx
   rcases mem_union.mp hx with h | h
   · obtain ⟨hn, hx⟩:=mem_erase.mp h
     exact mem_R.mpr ⟨0, h0, x, hx, hn.symm, by simp⟩
   · exact (mem_filter.mp h).2
 have hT:T ⊆ R A:=by
   intro x hx
   obtain ⟨y, hy, rfl⟩:=mem_image.mp hx
   rcases mem_union.mp hy with h | h
   · obtain ⟨_, hy⟩:=mem_erase.mp h
     obtain ⟨hn, hy⟩:=mem_erase.mp hy
     exact mem_R.mpr ⟨y, hy, l, htop, hn, rfl⟩
   · exact (mem_filter.mp h).2
 have hST:Disjoint S T:=by
   apply disjoint_left.mpr
   intro x hx hy
   obtain ⟨y, hyt, hxy⟩:=mem_image.mp hy
   have hy0:y ≠ 0:=by
     intro hyz
     subst y
     rcases mem_union.mp hyt with he | hu
     · exact (mem_erase.mp he).1 rfl
     · exact (mem_sdiff.mp (mem_filter.mp hu).1).2 h0
   have hxl:x ≤ l:=by
     rcases mem_union.mp hx with hx | hx
     · exact hbound _ (mem_of_mem_erase hx)
     · exact (mem_range.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).le
   omega
 have hBcard:B.card = A.card - 1:=card_erase_of_mem h0
 have hEcard:E.card = A.card - 2:=by
   dsimp [E, C]
   have hh:0 ∈ A.erase l:=mem_erase.mpr ⟨hl0.ne, h0⟩
   rw [card_erase_of_mem hh, card_erase_of_mem htop]
   omega
 have hScard:S.card = A.card - 1 + L.card:=by
   rw [show S = B ∪ L from rfl, card_union_of_disjoint hSB, hBcard]
 have hTcard:T.card = A.card - 2 + U.card:=by
   rw [show T = (E ∪ U).image (· + l) from rfl,
     card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h),
     card_union_of_disjoint hTE, hEcard]
 have htotal:=card_le_card (union_subset hS hT)
 rw [card_union_of_disjoint hST, hScard, hTcard, hR] at htotal
 change W.card ≤ 2 at hW
 have hempty:(L ∩ U).card = 0:=by omega
 refine ⟨show W.card = 2 by omega, ?_⟩
 intro w hwl hwa hw hwu
 have hwd:w ∈ D:=mem_sdiff.mpr ⟨mem_range.mpr hwl, hwa⟩
 have hmem:w ∈ L ∩ U:=mem_inter.mpr ⟨mem_filter.mpr ⟨hwd, hw⟩, mem_filter.mpr ⟨hwd, hwu⟩⟩
 have:=card_pos.mpr ⟨w, hmem⟩
 omega
end OMA.FL
namespace OMA.FL
def T3_wrap_no_change {l d a:ℕ} (hd:0 < d) (hdl:d < l) (ha:6 ≤ a)
   (hpair:∀ (i j u v:ℕ), i ≤ a → j ≤ a → u ≤ a → v ≤ a →
     i ≠ j → u ≠ v → a < i + j → i + j = u + v →
       i * d % l + j * d % l = u * d % l + v * d % l) :
   (∀ i, 1 ≤ i → i ≤ a → i * d % l = i * d) ∨
     (∀ i, 1 ≤ i → i ≤ a → i * d % l + i * (l - d) = l):=by
 let r (i:ℕ):=i * d % l
 have hcompare (j:ℕ) (hj:1 ≤ j) (hja:j + 3 ≤ a) :
     r a + r j = r (a - 1) + r (j + 1) :=
   hpair a j (a - 1) (j + 1) le_rfl (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (by omega)
 have hlast:r (a - 1) + r 2 = r (a - 2) + r 3 :=
   hpair (a - 1) 2 (a - 2) 3 (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (by omega)
 have hstep (j:ℕ) (hj:1 ≤ j) (hja:j < a) :
     r (j + 1) + r (a - 1) = r j + r a:=by
   by_cases h:j + 3 ≤ a
   · have:=hcompare j hj h
     omega
   by_cases h':j = a - 1
   · subst j
     rw [show a - 1 + 1 = a by omega, add_comm]
   · have hj':j = a - 2:=by omega
     subst j
     rw [show a - 2 + 1 = a - 1 by omega]
     have h₂:=hcompare 2 (by decide) (by omega)
     change r a + r 2 = r (a - 1) + r 3 at h₂
     omega
 have hr1:r 1 = d:=by simp [r, Nat.mod_eq_of_lt hdl]
 have hmod:r a = r (a - 1) + d ∨ r a + l = r (a - 1) + d:=by
   have hlt:r (a - 1) < l:=Nat.mod_lt _ (by omega)
   have heq:r a = (r (a - 1) + d) % l:=by
     dsimp [r]
     conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.add_mul, one_mul,
       Nat.add_mod, Nat.mod_eq_of_lt hdl]
   rw [heq]
   by_cases h:r (a - 1) + d < l
   · exact Or.inl (Nat.mod_eq_of_lt h)
   · right
     rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
     omega
 rcases hmod with h | h
 · left
   intro i hi hia
   change r i = i * d
   induction i with
   | zero => omega
   | succ j ih =>
     by_cases hj:j = 0
     · simpa [hj] using hr1
     · have hs:=hstep j (by omega) (by omega)
       have he:=ih (by omega) (by omega)
       rw [Nat.succ_mul]
       omega
 · right
   intro i hi hia
   change r i + i * (l - d) = l
   induction i with
   | zero => omega
   | succ j ih =>
     by_cases hj:j = 0
     · rw [hj, zero_add, one_mul, hr1]
       omega
     · have hs:=hstep j (by omega) (by omega)
       have he:=ih (by omega) (by omega)
       rw [Nat.succ_mul]
       omega
end OMA.FL
namespace OMA.FL
open Finset
def T3_modEnds (l d a b:ℕ):Finset ℕ :=
 (range (a + 1)).image (fun i ↦ i * d % l) ∪
 (range (b + 1)).image (fun i ↦ l - i * d % l)
private def mem_modEnds {l d a b x:ℕ} :
   x ∈ T3_modEnds l d a b ↔
     (∃ i ≤ a, i * d % l = x) ∨ (∃ i ≤ b, l - i * d % l = x):=by
 simp only [T3_modEnds, mem_union, mem_image, mem_range, Nat.lt_succ_iff]
private def mod_compl {l d i:ℕ} (hl:0 < l) (hd:d ≤ l)
   (hr:i * d % l ≠ 0):i * (l - d) % l = l - i * d % l:=by
 have he:i * (l - d) + i * d = i * l:=by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
 have hs:(i * (l - d) % l + i * d % l) % l = 0:=by
   rw [← Nat.add_mod, he, Nat.mul_mod_left]
 have ha:=Nat.mod_lt (i * (l - d)) hl
 have hb:=Nat.mod_lt (i * d) hl
 by_cases h:i * (l - d) % l + i * d % l < l
 · rw [Nat.mod_eq_of_lt h] at hs
   omega
 · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
   omega
def T3_modEnds_swap {l d a b:ℕ} (_hd:0 < d) (hdl:d < l)
   (ha:a < l) (hb:b < l)
   (hinj:Set.InjOn (fun i:ℕ ↦ i * d % l) (Set.Iio l)) :
   T3_modEnds l d a b = T3_modEnds l (l - d) b a:=by
 have hlo:0 < l:=by omega
 have hn (i:ℕ) (hi:i < l) (hi0:i ≠ 0):i * d % l ≠ 0:=by
   intro h
   exact hi0 (hinj hi hlo (by simpa using h))
 have hs (i:ℕ) (hi:i < l) (hi0:i ≠ 0) :
     i * (l - d) % l = l - i * d % l:=mod_compl hlo hdl.le (hn i hi hi0)
 ext x
 simp only [mem_modEnds]
 constructor
 · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
   · by_cases h0:i = 0
     · exact Or.inl ⟨0, Nat.zero_le _, by simp [h0]⟩
     · exact Or.inr ⟨i, hi, by rw [hs i (by omega) h0]; have:=Nat.mod_lt (i * d) hlo; omega⟩
   · by_cases h0:i = 0
     · exact Or.inr ⟨0, Nat.zero_le _, by simp [h0]⟩
     · exact Or.inl ⟨i, hi, hs i (by omega) h0⟩
 · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
   · by_cases h0:i = 0
     · exact Or.inl ⟨0, Nat.zero_le _, by simp [h0]⟩
     · exact Or.inr ⟨i, hi, (hs i (by omega) h0).symm⟩
   · by_cases h0:i = 0
     · exact Or.inr ⟨0, Nat.zero_le _, by simp [h0]⟩
     · exact Or.inl ⟨i, hi, by rw [hs i (by omega) h0]; have:=Nat.mod_lt (i * d) hlo; omega⟩
private def eq_of_same_residue {l u v:ℕ} (hl:0 < l) (hu:u < 2 * l) (hv:v < 2 * l)
   (hr:u % l = v % l):u = v ∨
     (u = u % l ∧ v = u % l + l) ∨ (v = u % l ∧ u = u % l + l):=by
 have split (x:ℕ) (hx:x < 2 * l):x = x % l ∨ x = x % l + l:=by
   by_cases xh:x < l
   · exact Or.inl (Nat.mod_eq_of_lt xh).symm
   · right
     rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
     omega
 have h1:=split u hu
 have h2:=split v hv
 omega
private def T3_modEnds_ordered {l d a b:ℕ} (hl:l = 2 * (a + b) + 1)
   (ha:6 ≤ a) (hab:b ≤ a) (hd:0 < d) (hdl:d < l)
   (hinj:Set.InjOn (fun i:ℕ ↦ i * d % l) (Set.Iio l))
   (hn:T3_no_double (T3_modEnds l d a b) l) :
   ∃ e s t:ℕ, 1 ≤ e ∧ e ≤ 4 ∧ s + t = a + b ∧ s * e < l ∧ t * e < l ∧
     T3_modEnds l d a b = T3_ends l e s t:=by
 have hlo:0 < l:=by omega
 have hnonzero (i:ℕ) (hi:i < l) (hi0:i ≠ 0):i * d % l ≠ 0:=by
   intro h
   exact hi0 (hinj hi hlo (by simpa using h))
 have hpair (i j u v:ℕ) (hi:i ≤ a) (hj:j ≤ a) (hu:u ≤ a) (hv:v ≤ a)
     (hij:i ≠ j) (huv:u ≠ v) (hs:a < i+j) (he:i+j = u+v) :
     i*d%l + j*d%l = u*d%l + v*d%l:=by
   let w:=(i+j)*d%l
   have hwlt:w < l:=Nat.mod_lt _ hlo
   have hw:w ∉ T3_modEnds l d a b:=by
     intro hw
     rcases mem_modEnds.mp hw with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
     · have hh:t = i+j:=hinj (by exact show t < l by omega)
         (by exact show i+j < l by omega) ht'
       omega
     · by_cases h0:t = 0
       · simp [h0] at ht'
         omega
       · have htt:(l - t) * d % l = l - t*d%l:=by
           have hm:(l - t) * d + t*d = l*d:=by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
           have hmod:((l - t)*d%l + t*d%l)%l = 0:=by
             rw [← Nat.add_mod, hm, Nat.mul_mod_right]
           have hlt:=Nat.mod_lt ((l - t)*d) hlo
           have hlt':=Nat.mod_lt (t*d) hlo
           have ht0:=hnonzero t (by omega) h0
           by_cases hh:(l - t)*d%l + t*d%l < l
           · rw [Nat.mod_eq_of_lt hh] at hmod
             omega
           · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
             omega
         have hh:l - t = i+j:=hinj (by exact show l - t < l by omega)
           (by exact show i+j < l by omega) (htt.trans ht')
         omega
   have hmem (p:ℕ) (hp:p ≤ a) :
       p*d%l ∈ T3_modEnds l d a b:=mem_modEnds.mpr (Or.inl ⟨p, hp, rfl⟩)
   have hne (p q:ℕ) (hp:p ≤ a) (hq:q ≤ a) (hpq:p ≠ q):p*d%l ≠ q*d%l :=
     fun hh ↦ hpq (hinj (by exact show p < l by omega) (by exact show q < l by omega) hh)
   have h₁:i*d%l + j*d%l ∈ R (T3_modEnds l d a b) :=
     mem_R.mpr ⟨_, hmem i hi, _, hmem j hj, hne i j hi hj hij, rfl⟩
   have h₂:u*d%l + v*d%l ∈ R (T3_modEnds l d a b) :=
     mem_R.mpr ⟨_, hmem u hu, _, hmem v hv, hne u v hu hv huv, rfl⟩
   have hmod₁:(i*d%l + j*d%l)%l = w:=by rw [← Nat.add_mod, ← Nat.add_mul]
   have hmod₂:(u*d%l + v*d%l)%l = w:=by rw [← Nat.add_mod, ← Nat.add_mul, ← he]
   by_contra hneq
   have hs₁:i*d%l + j*d%l < 2*l:=by
     have:=Nat.mod_lt (i*d) hlo
     have:=Nat.mod_lt (j*d) hlo
     omega
   have hs₂:u*d%l + v*d%l < 2*l:=by
     have:=Nat.mod_lt (u*d) hlo
     have:=Nat.mod_lt (v*d) hlo
     omega
   have hrepr:=eq_of_same_residue hlo hs₁ hs₂ (hmod₁.trans hmod₂.symm)
   rw [hmod₁] at hrepr
   rcases hrepr with e | ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
   · exact hneq e
   · exact hn w hwlt hw (e₁ ▸ h₁) (e₂ ▸ h₂)
   · exact hn w hwlt hw (e₁ ▸ h₂) (e₂ ▸ h₁)
 rcases T3_wrap_no_change hd hdl ha hpair with h | h
 · have hda:a*d < l:=by
     rw [← h a (by omega) le_rfl]
     exact Nat.mod_lt _ hlo
   have hdb:b*d < l:=(Nat.mul_le_mul_right _ hab).trans_lt hda
   have hd4:d ≤ 4:=by
     by_contra! hd'
     have hh:a*5 ≤ a*d:=Nat.mul_le_mul_left _ hd'
     omega
   refine ⟨d, a, b, hd, hd4, rfl, hda, hdb, ?_⟩
   have hh (i:ℕ) (hi:i ≤ a):i*d%l = i*d :=
     Nat.mod_eq_of_lt ((Nat.mul_le_mul_right _ hi).trans_lt hda)
   ext x
   simp only [mem_modEnds, T3_mem_ends]
   constructor
   · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
     · exact Or.inl ⟨i, hi, (he.symm.trans (hh i hi))⟩
     · exact Or.inr ⟨i, hi, by rw [← hh i (hi.trans hab)]; exact he.symm⟩
   · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
     · exact Or.inl ⟨i, hi, (hh i hi).trans he.symm⟩
     · exact Or.inr ⟨i, hi, by rw [hh i (hi.trans hab), he]⟩
 · let e:=l-d
   have he:0 < e:=by dsimp [e]; omega
   have hea:a*e < l:=by
     have hh:=h a (by omega) le_rfl
     have hn0:=hnonzero a (by omega) (by omega)
     change a*d%l + a*e = l at hh
     omega
   have heb:b*e < l:=(Nat.mul_le_mul_right _ hab).trans_lt hea
   have he4:e ≤ 4:=by
     by_contra! he'
     have hh:a*5 ≤ a*e:=Nat.mul_le_mul_left _ he'
     omega
   refine ⟨e, b, a, he, he4, by omega, heb, hea, ?_⟩
   have hh (i:ℕ) (hi:i ≤ a) (hi0:i ≠ 0):i*d%l = l-i*e:=by
     have h':=h i (by omega) hi
     change i*d%l + i*e = l at h'
     omega
   ext x
   simp only [mem_modEnds, T3_mem_ends]
   constructor
   · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
     · by_cases h0:i = 0
       · exact Or.inl ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
       · exact Or.inr ⟨i, hi, (he.symm.trans (hh i hi h0))⟩
     · by_cases h0:i = 0
       · exact Or.inr ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
       · rw [hh i (hi.trans hab) h0] at he
         exact Or.inl ⟨i, hi, by have:=(Nat.mul_le_mul_right e (hi.trans hab)).trans_lt hea; omega⟩
   · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
     · by_cases h0:i = 0
       · exact Or.inl ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
       · refine Or.inr ⟨i, hi, ?_⟩
         rw [hh i (hi.trans hab) h0]
         have:=(Nat.mul_le_mul_right e (hi.trans hab)).trans_lt hea
         omega
     · by_cases h0:i = 0
       · exact Or.inr ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
       · exact Or.inl ⟨i, hi, (hh i hi h0).trans he.symm⟩
def T3_modEnds_large {l d a b:ℕ} (hl:l = 2 * (a + b) + 1)
   (hab:11 ≤ a + b) (hd:0 < d) (hdl:d < l)
   (hinj:Set.InjOn (fun i:ℕ ↦ i * d % l) (Set.Iio l))
   (hn:T3_no_double (T3_modEnds l d a b) l) :
   ∃ e s t:ℕ, 1 ≤ e ∧ e ≤ 4 ∧ s + t = a + b ∧ s * e < l ∧ t * e < l ∧
     T3_modEnds l d a b = T3_ends l e s t:=by
 by_cases h:b ≤ a
 · exact T3_modEnds_ordered hl (by omega) h hd hdl hinj hn
 have hswap:=T3_modEnds_swap hd hdl (by omega) (by omega) hinj (a:=a) (b:=b)
 rw [hswap] at hn ⊢
 have hlo:0 < l:=by omega
 have hc (i:ℕ) (hi:i < l) (hi0:i ≠ 0) :
     i * (l - d) % l = l - i * d % l:=by
   apply mod_compl hlo hdl.le
   intro h
   exact hi0 (hinj hi hlo (by simpa using h))
 have hnew:Set.InjOn (fun i:ℕ ↦ i * (l - d) % l) (Set.Iio l):=by
   intro i hi j hj heq
   change i < l at hi
   change j < l at hj
   change i * (l - d) % l = j * (l - d) % l at heq
   by_cases hi0:i = 0
   · by_contra hne
     have hj0:j ≠ 0:=by omega
     rw [hi0, zero_mul, Nat.zero_mod, hc j hj hj0] at heq
     have:=Nat.mod_lt (j * d) hlo
     omega
   by_cases hj0:j = 0
   · rw [hj0, zero_mul, Nat.zero_mod, hc i hi hi0] at heq
     have:=Nat.mod_lt (i * d) hlo
     omega
   · rw [hc i hi hi0, hc j hj hj0] at heq
     have h₁:=Nat.mod_lt (i * d) hlo
     have h₂:=Nat.mod_lt (j * d) hlo
     apply hinj hi hj
     change i * d % l = j * d % l
     omega
 have h':=T3_modEnds_ordered (show l = 2 * (b + a) + 1 by omega) (by omega)
   (show a ≤ b by omega) (show 0 < l - d by omega) (show l - d < l by omega) hnew hn
 simpa only [Nat.add_comm b a] using h'
end OMA.FL
namespace OMA.FL
open Finset
def T3_mul_mod_inj {l d:ℕ} (hl:0 < l) (hc:d.Coprime l) :
   Set.InjOn (fun i:ℕ ↦ i*d%l) (Set.Iio l):=by
 intro x hx y hy h
 change x*d ≡ y*d [MOD l] at h
 have h':=h.cancel_right_div_gcd hl
 rw [Nat.gcd_comm, show d.gcd l = 1 from hc, Nat.div_one] at h'
 change x % l = y % l at h'
 rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
private def mod_add_sub_index {l v d i t:ℕ} (hi:t ≤ i)
   (hz:(v + t*d)%l = 0):(v+i*d)%l = (i-t)*d%l:=by
 calc
   _ = (v+t*d+(i-t)*d)%l:=by
     rw [add_assoc, ← Nat.add_mul, show t + (i - t) = i by omega]
   _ = _:=by rw [Nat.add_mod, hz, zero_add, Nat.mod_mod]
private def mod_sub_add_index {l v d i t:ℕ} (hl:0 < l) (hi:i < t)
   (hz:(v + t*d)%l = 0) (hne:(t-i)*d%l ≠ 0) :
   (v+i*d)%l = l - (t-i)*d%l:=by
 have he:v+i*d+(t-i)*d = v+t*d:=by
   rw [add_assoc, ← Nat.add_mul, show i + (t - i) = t by omega]
 have hm:((v+i*d)%l + (t-i)*d%l)%l = 0:=by rwa [← Nat.add_mod, he]
 have h₁:=Nat.mod_lt (v+i*d) hl
 have h₂:=Nat.mod_lt ((t-i)*d) hl
 by_cases h:(v+i*d)%l + (t-i)*d%l < l
 · rw [Nat.mod_eq_of_lt h] at hm
   omega
 · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
   omega
def T3_rebase_rotation {A:Finset ℕ} {l q d v:ℕ} (hl:l+3=2*q) (hq:3 ≤ q)
   (h₀:0 ∈ A) (hinj:Set.InjOn (fun i:ℕ ↦ i*d%l) (Set.Iio l))
   (hA:A = T3_oddPattern l d 1 v ∅) :
   ∃ a b, a+b=q-2 ∧ A = T3_modEnds l d a b:=by
 have hlo:0 < l:=by omega
 have hrot:A = insert l ((range (q-1)).image (fun i ↦ (v+i*d)%l)):=by
   rw [hA]
   simp [T3_oddPattern, show (l+1)/2 = q-1 by omega]
 have hz:0 ∈ (range (q-1)).image (fun i ↦ (v+i*d)%l):=by
   rw [hrot,mem_insert] at h₀
   exact h₀.resolve_left (by omega)
 obtain ⟨b,hb,hbz⟩:=mem_image.mp hz
 have hbr:b < q-1:=mem_range.mp hb
 let a:=q-2-b
 have hsum:a+b=q-2:=by dsimp [a]; omega
 have hnonzero (z:ℕ) (hz:0 < z) (hzl:z < l):z*d%l ≠ 0:=by
   intro h
   have he:z=0:=hinj hzl hlo (by simpa using h)
   omega
 refine ⟨a,b,hsum,?_⟩
 rw [hrot]
 ext x
 simp only [mem_insert, mem_image, mem_range, T3_modEnds, mem_union]
 constructor
 · rintro (rfl | ⟨i,hi,rfl⟩)
   · exact Or.inr ⟨0,by omega,by simp⟩
   · by_cases hib:b ≤ i
     · exact Or.inl ⟨i-b,by omega,(mod_add_sub_index hib hbz).symm⟩
     · have hj0:=hnonzero (b-i) (by omega) (by omega)
       exact Or.inr ⟨b-i,by omega,(mod_sub_add_index hlo (by omega) hbz hj0).symm⟩
 · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
   · exact Or.inr ⟨b+i,by omega,by simpa using mod_add_sub_index (show b ≤ b+i by omega) hbz⟩
   · by_cases hi0:i=0
     · exact Or.inl (by simp [hi0])
     · have hj0:=hnonzero i (by omega) (by omega)
       have he:=mod_sub_add_index hlo (show b-i < b by omega) hbz
         (by rwa [show b-(b-i)=i by omega])
       rw [show b-(b-i)=i by omega] at he
       exact Or.inr ⟨b-i,by omega,he⟩
end OMA.FL
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL
open Finset
def InvOddCore (A:Finset ℕ) (l:ℕ):Prop :=
 (∃ e a b:ℕ, 1 ≤ e ∧ e ≤ 4 ∧ a+b+2=A.card ∧ a*e<l ∧ b*e<l ∧
   A = T3_ends l e a b) ∨
 (∃ t:ℕ, 0<t ∧ t<3 ∧ 3 ∣ l ∧ (∀ x ∈ A, x%3=0 ∨ x%3=t) ∧
   ∀ x < l, x%3=0 → x ∈ A)
private def inv_odd_of_pattern {A:Finset ℕ} {l w₁ w₂ v:ℕ} {U:Finset ℕ}
   (hq:13 ≤ A.card) (hl:l + 3 = 2*A.card)
   (h₀:0 ∈ A) (htop:l ∈ A) (hbound:∀ x ∈ A, x ≤ l)
   (hw₁:0 < w₁) (hw:w₁ < w₂) (hw₂:w₂ < l) (hW:gapSet A l = {w₁,w₂})
   (hv:v < l) (hhalf:(2*v)%l = w₂)
   (hU:U ⊆ range (Nat.gcd (w₂-w₁) l))
   (hcU:U.card = (Nat.gcd (w₂-w₁) l-1)/2)
   (hnU:v%Nat.gcd (w₂-w₁) l ∉ U)
   (hA:A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U)
   (hR:(R A).card = 3*A.card-7) (hdbl:T3_no_double A l) :
   InvOddCore A l:=by
 let d:=w₂-w₁
 let m:=Nat.gcd d l
 have hdp:0 < d:=by dsimp [d]; omega
 have hdl:d < l:=by dsimp [d]; omega
 have hlp:0 < l:=by omega
 have hm:0 < m:=Nat.gcd_pos_of_pos_right _ hlp
 have hmd:m ∣ d:=Nat.gcd_dvd_left ..
 have hml:m ∣ l:=Nat.gcd_dvd_right ..
 have hmlt:m < l:=(Nat.le_of_dvd hdp hmd).trans_lt hdl
 have hfac:l/m*m = l:=Nat.div_mul_cancel hml
 have hlodd:Odd l:=⟨A.card-2, by omega⟩
 obtain ⟨hratioOdd,hmOdd⟩:=Nat.odd_mul.mp (hfac.symm ▸ hlodd)
 have hratio:3 ≤ l/m:=by
   have h2:2 ≤ l/m:=by
     by_contra! hh
     have hle:=Nat.mul_le_mul_right m (show l/m ≤ 1 by omega)
     rw [hfac,one_mul] at hle
     omega
   obtain ⟨x,hx⟩:=hratioOdd
   omega
 have hlm:3*m ≤ l:=(Nat.mul_le_mul_right m hratio).trans_eq hfac
 obtain ⟨H,h2U⟩:=T3_fiber_pattern hw hw₂ hW hv hhalf hm hml hmd hlm hU hnU hbound hA hdbl
 have hmc:m < 5:=by
   by_contra! hh
   have hl5:=H.ratio_lt_five hh hcU
   have hratio5:l/m < 5:=(Nat.div_lt_iff_lt_mul hm).mpr hl5
   have hr3:l/m = 3:=by obtain ⟨x,hx⟩:=hratioOdd; omega
   have hlf:l = 3*m:=by rw [hr3] at hfac; exact hfac.symm
   have h0U:=T3_pattern_zero_full hm hlf hw₁ hw hw₂ hmd hv hhalf h₀ hA
   have htpos:0 < v%m:=by
     by_contra! ht'
     exact hnU (show v%m = 0 by omega ▸ h0U)
   have hhU:=H.card_full_le_two hmOdd h0U htpos h2U hcU
   change U.card = (m-1)/2 at hcU
   obtain ⟨x,hx⟩:=hmOdd
   omega
 have hmCases:m = 1 ∨ m = 3:=by obtain ⟨x,hx⟩:=hmOdd; omega
 rcases hmCases with hm1 | hm3
 · have hA':A = T3_oddPattern l d 1 v ∅:=by
     change U.card = (m-1)/2 at hcU
     rw [hm1] at hcU
     have he:U=∅:=card_eq_zero.mp (by simpa using hcU)
     change A = T3_oddPattern l d m v U at hA
     rw [hA,hm1,he]
   have hinj:=T3_mul_mod_inj hlp (show Nat.Coprime d l from hm1)
   obtain ⟨a,b,hab,hmod⟩:=T3_rebase_rotation hl (by omega) h₀ hinj hA'
   have heq:l = 2*(a+b)+1:=by omega
   rw [hmod] at hdbl
   obtain ⟨e,s,t,he,he4,hst,hs,ht,hshape⟩ :=
     T3_modEnds_large heq (by omega) hdp hdl hinj hdbl
   exact Or.inl ⟨e,s,t,he,he4,by omega,hs,ht,hmod.trans hshape⟩
 · change U.card = (m-1)/2 at hcU
   rw [hm3] at hcU
   obtain ⟨c,hc⟩:=card_eq_one.mp (by simpa using hcU)
   have hcU':c ∈ U:=by rw [hc]; simp
   have hcm:c < 3:=by
     have:=mem_range.mp (hU hcU')
     change c < m at this
     rwa [hm3] at this
   have hthree:3 ∣ l:=hm3 ▸ hml
   have hl3:l%3 = 0:=Nat.mod_eq_zero_of_dvd hthree
   have hl27:27 ≤ l:=by omega
   let t:=v%m
   have hct:c ≠ t:=by
     intro he
     apply hnU
     change t ∈ U
     simpa only [he] using hcU'
   have honly (x:ℕ) (hx:x ∈ A):x%3 = c ∨ x%3 = t:=by
     by_cases hxl:x < l
     · have hh:=H.only x hx hxl
       change x%m ∈ U ∨ x%m = t at hh
       simpa only [hm3,hc,mem_singleton] using hh
     · have hxe:x = l:=by have:=hbound x hx; omega
       have hh:=H.only 0 h₀ hlp
       change 0%m ∈ U ∨ 0%m = t at hh
       simpa only [hxe,hl3,Nat.zero_mod,hc,mem_singleton] using hh
   have hfull (x:ℕ) (hxl:x < l) (hx:x%3 = c):x ∈ A:=by
     apply H.full x hxl
     change x%m ∈ U
     rw [hm3,hx]
     exact hcU'
   have hc0:=T3_full_class_zero hl27 hl3 hcm hct h₀ honly hfull hdbl
   have only0 (x:ℕ) (hx:x ∈ A):x%3 = 0 ∨ x%3 = t:=by simpa only [hc0] using honly x hx
   have full0 (x:ℕ) (hxl:x < l) (hx:x%3 = 0):x ∈ A:=hfull x hxl (hx.trans hc0.symm)
   have htpos:0 < t:=by omega
   have htlt:t < 3:=by
     dsimp [t]
     rw [hm3]
     exact Nat.mod_lt _ (by decide)
   exact Or.inr ⟨t,htpos,htlt,hthree,only0,full0⟩
def inv_odd_core
   (hTwoGap:two_gap_stmt) (hDecomp:two_gap_decomp_stmt) {A:Finset ℕ} {l:ℕ} (hq:13 ≤ A.card)
   (hl:l+3 = 2*A.card) (h₀:0 ∈ A) (htop:l ∈ A) (hbound:∀ x ∈ A, x ≤ l)
   (hg:A.gcd id = 1) (hR:(R A).card = 3*A.card-7) :
   InvOddCore A l:=by
 have hgap:=hTwoGap A l (by omega) h₀ htop hbound hg hl.le
 obtain ⟨hcard,hdbl⟩:=T3_eq_no_double (by omega) hl h₀ htop hbound hgap hR
 obtain ⟨w₁,w₂,v,U,hw,hw₂,hW,hv,hhalf,hU,hUc,hUs,hA⟩ :=
   hDecomp A l h₀ htop hbound hl hcard
 have hw₁:0 < w₁:=by
   have hh:w₁ ∈ gapSet A l:=by rw [hW]; simp
   have hn:w₁ ∉ A:=(mem_filter.mp hh).2.1
   by_contra! h
   have he:w₁ = 0:=by omega
   exact hn (he.symm ▸ h₀)
 have hA':A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U:=hA
 exact inv_odd_of_pattern hq hl h₀ htop hbound hw₁ hw hw₂ hW hv hhalf hU hUc hUs hA' hR hdbl
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
def OddTop2Family (A:Finset ℕ) (k:ℕ):Prop :=
   (∃ m, 1 ≤ m ∧ m + 3 ≤ k ∧ A = range (m + 1) ∪ Icc (m + k - 1) (2 * k - 3)) ∨
   (k % 3 = 2 ∧ A = (range (2 * k - 3)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 1) (2 * k - 3)).filter (fun x => x % 3 = (k - 1) % 3)) ∨
   (k % 2 = 0 ∧ A = (range (2 * k - 3)).filter (fun x => x % 4 = 0) ∪
       (range (2 * k - 2)).filter (fun x => x % 4 = 1)) ∨
   (k % 3 = 0 ∧ A = (range (2 * k - 2)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 1) (2 * k - 4)).filter (fun x => x % 3 = (k - 1) % 3)) ∨
   A ∈ S2
def OddTop7Family (A:Finset ℕ) (k:ℕ):Prop :=
   A = (range (2 * k - 5)).filter (fun x => x % 2 = 0) ∪ {2 * k - 5, 2 * k - 3} ∨
   (k % 3 = 1 ∧ A = (range (2 * k - 4)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 2) (2 * k - 3)).filter (fun x => x % 3 = (k - 2) % 3)) ∨
   (k % 3 = 0 ∧ A = (range (2 * k - 2)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 2) (2 * k - 5)).filter (fun x => x % 3 = (k - 2) % 3)) ∨
   A ∈ S7a
private def mem_ends_iff {l e a b x:ℕ} (he:0 < e) (hb:b*e < l) :
   x ∈ T3_ends l e a b ↔
     (x ≤ a*e ∧ x%e=0) ∨ (x ≤ l ∧ l-x ≤ b*e ∧ (l-x)%e=0):=by
 rw [T3_mem_ends]
 have hmul (j:ℕ) (h:j ≤ b):j*e < l :=
   (Nat.mul_le_mul_right e h).trans_lt hb
 constructor
 · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
   · exact Or.inl ⟨Nat.mul_le_mul_right e hi, by simp⟩
   · have hil:=hmul i hi
     exact Or.inr ⟨Nat.sub_le .., by
       rw [show l-(l-i*e)=i*e by omega]; exact Nat.mul_le_mul_right e hi, by
       rw [show l-(l-i*e)=i*e by omega]; simp⟩
 · rintro (⟨hx,hmod⟩ | ⟨hx,hy,hmod⟩)
   · exact Or.inl ⟨x/e, (Nat.div_le_iff_le_mul_of_dvd he.ne' (Nat.dvd_of_mod_eq_zero hmod)).mpr hx, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
   · exact Or.inr ⟨(l-x)/e, (Nat.div_le_iff_le_mul_of_dvd he.ne' (Nat.dvd_of_mod_eq_zero hmod)).mpr hy, by
       rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; omega⟩
private def interval_three_shape {A:Finset ℕ} {l t p:ℕ}
   (hl:3 ∣ l) (hl0:l ∈ A) (hA:∀ x ∈ A, x ≤ l)
   (ht:0 < t) (htp:p % 3 = t) (hp:p ∈ A)
   (hpmax:∀ x ∈ A, x%3=t → x ≤ p)
   (hall:∀ x ∈ A, x%3=0 ∨ x%3=t)
   (hfull:∀ x < l, x%3=0 → x ∈ A) (hn:T3_no_double A l) :
   ∃ q, q % 3 = t ∧ q ≤ p ∧ q + 3 * A.card = p + l + 6 ∧
     (∀ x, x ∈ A ↔ (x ≤ l ∧ x%3=0) ∨ (q ≤ x ∧ x ≤ p ∧ x%3=t)):=by
 let C:=A.filter (fun x => x%3=t)
 have hC:C.Nonempty:=⟨p,mem_filter.mpr ⟨hp,htp⟩⟩
 let q:=C.min' hC
 have hqC:=min'_mem C hC
 obtain ⟨hqA,hqt⟩:=mem_filter.mp hqC
 have hqp:=min'_le C p (mem_filter.mpr ⟨hp,htp⟩)
 have hpl:p < l:=by
   have:=hA p hp
   have:=Nat.mod_eq_zero_of_dvd hl
   omega
 have hshape (x:ℕ):x ∈ A ↔ (x ≤ l ∧ x%3=0) ∨ (q ≤ x ∧ x ≤ p ∧ x%3=t):=by
   constructor
   · intro hx
     rcases hall x hx with h | h
     · exact Or.inl ⟨hA x hx,h⟩
     · exact Or.inr ⟨min'_le C x (mem_filter.mpr ⟨hx,h⟩),hpmax x hx h,h⟩
   · rintro (⟨hx,h⟩ | ⟨hxq,hxp,hxt⟩)
     · rcases lt_or_eq_of_le hx with h' | rfl
       · exact hfull x h' h
       · exact hl0
     · by_contra h
       have hxq':q < x:=by by_contra! hh; exact h (show q=x by omega ▸ hqA)
       have hxp':x < p:=by by_contra! hh; exact h (show p=x by omega ▸ hp)
       have ha:x-q ∈ A:=hfull _ (by omega) (by omega)
       have hb:x+l-p ∈ A:=hfull _ (by omega) (by
         have:=Nat.mod_eq_zero_of_dvd hl
         omega)
       exact hn x (by omega) h
         (mem_R.mpr ⟨q,hqA,x-q,ha,by omega,by omega⟩)
         (mem_R.mpr ⟨p,hp,x+l-p,hb,by
           intro he
           have:=Nat.mod_eq_zero_of_dvd hl
           omega,by omega⟩)
 let E:=(range (l/3+1)).image (fun i => 3*i)
 let F:=(range ((p-q)/3+1)).image (fun i => q+3*i)
 have hE (x:ℕ):x ∈ E ↔ x ≤ l ∧ x%3=0:=by
   simp only [E,mem_image,mem_range]
   constructor
   · rintro ⟨i,hi,rfl⟩; omega
   · intro h
     exact ⟨x/3,by omega,by omega⟩
 have hF (x:ℕ):x ∈ F ↔ q ≤ x ∧ x ≤ p ∧ x%3=t:=by
   simp only [F,mem_image,mem_range]
   constructor
   · rintro ⟨i,hi,rfl⟩; omega
   · intro h
     exact ⟨(x-q)/3,by omega,by omega⟩
 have hEF:A=E∪F:=Finset.ext (fun x => by rw [mem_union,hE,hF,hshape])
 have hdisj:Disjoint E F:=by
   rw [disjoint_left]
   intro x hx hy
   have:=(hE x).mp hx
   have:=(hF x).mp hy
   omega
 have hEc:E.card=l/3+1:=by
   rw [card_image_of_injective _ (fun a b h => by omega),card_range]
 have hFc:F.card=(p-q)/3+1:=by
   rw [card_image_of_injective _ (fun a b h => by omega),card_range]
 have hc:A.card=l/3+1+((p-q)/3+1):=by
   rw [hEF,card_union_of_disjoint hdisj,hEc,hFc]
 have hl3:=Nat.mod_eq_zero_of_dvd hl
 exact ⟨q,hqt,hqp,by omega,hshape⟩
private def odd_no_singleton_endpoint {l b:ℕ} (hl:l=2*b+1) (hb:1 ≤ b)
   (hg:(gapSet (T3_ends l 1 0 b) l).card=2):False:=by
 have hs:gapSet (T3_ends l 1 0 b) l ⊆ {1}:=by
   intro x hx
   simp only [gapSet,mem_filter,mem_range] at hx
   obtain ⟨hxl,hxA,_,hxR⟩:=hx
   have hmem (u:ℕ) (h₁:l-b ≤ u) (h₂:u ≤ l):u ∈ T3_ends l 1 0 b:=by
     apply (mem_ends_iff (by decide) (by omega)).mpr
     exact Or.inr ⟨h₂,by omega,by omega⟩
   have hx0:0<x:=by
     by_contra! h
     rw [show x=0 by omega] at hxA
     exact hxA (T3_mem_ends.mpr (Or.inl ⟨0,by omega,by simp⟩))
   have hxb:x<l-b:=by by_contra! h; exact hxA (hmem x h hxl.le)
   by_contra hh
   have hx1:x≠1:=by simpa using hh
   exact hxR (mem_R.mpr ⟨l-b,hmem _ le_rfl (by omega),x+b,
     hmem _ (by omega) (by omega),by omega,by omega⟩)
 have h:=card_le_card hs
 rw [hg,card_singleton] at h
 omega
private def odd_no_full_even {l a:ℕ} (hl:l=2*a+1) (ha:2 ≤ a)
   (hg:(gapSet (T3_ends l 2 a 0) l).card=2):False:=by
 have hs:gapSet (T3_ends l 2 a 0) l ⊆ {l-2}:=by
   intro x hx
   simp only [gapSet,mem_filter,mem_range] at hx
   obtain ⟨hxl,hxA,_,hxR⟩:=hx
   have hmem (u:ℕ) (hu:u ≤ l-1) (hm:u%2=0):u ∈ T3_ends l 2 a 0:=by
     apply (mem_ends_iff (by decide) (by omega)).mpr
     exact Or.inl ⟨by omega,hm⟩
   have hm:x%2=1:=by
     by_contra h
     exact hxA (hmem x (by omega) (by omega))
   by_contra hh
   have hx2:x≠l-2:=by simpa using hh
   exact hxR (mem_R.mpr ⟨l-1,hmem _ le_rfl (by omega),x+1,
     hmem _ (by omega) (by omega),by omega,by omega⟩)
 have h:=card_le_card hs
 rw [hg,card_singleton] at h
 omega
private def ends_top2 {A:Finset ℕ} {k l e a b:ℕ} (hk:13 ≤ k)
   (hc:A.card=k) (hl:l+3=2*k) (hab:a+b+2=k)
   (he:1 ≤ e) (he4:e ≤ 4) (ha:a*e<l) (hb:b*e<l)
   (hA:A=T3_ends l e a b) (h1:l-1 ∈ A) (hgap:(gapSet A l).card=2) :
   OddTop2Family A k:=by
 have hmem (x:ℕ):x ∈ A ↔
     (x ≤ a*e ∧ x%e=0) ∨ (x ≤ l ∧ l-x ≤ b*e ∧ (l-x)%e=0):=by
   rw [hA,mem_ends_iff he hb]
 have h:=(hmem (l-1)).mp h1
 unfold OddTop2Family
 interval_cases e
 · have hb1:1 ≤ b:=by omega
   have ha1:1 ≤ a:=by
     by_contra! hh
     have hzero:a=0:=by omega
     rw [hA,hzero] at hgap
     exact odd_no_singleton_endpoint (by omega) (by omega) hgap
   refine Or.inl ⟨a,ha1,by omega,?_⟩
   ext x
   rw [hmem]
   simp only [mem_union,mem_range,mem_Icc]
   omega
 · have hb0:b=0:=by omega
   rw [hA,hb0] at hgap
   exact False.elim (odd_no_full_even (by omega) (by omega) hgap)
 · have hal:3*a=l-1:=by omega
   refine Or.inr (Or.inl ⟨by omega,?_⟩)
   ext x
   rw [hmem]
   simp only [mem_union,mem_filter,mem_range,mem_Icc]
   omega
 · have hl4:l=4*a+1:=by omega
   have hba:b=a:=by omega
   refine Or.inr (Or.inr (Or.inl ⟨by omega,?_⟩))
   ext x
   rw [hmem]
   simp only [mem_union,mem_filter,mem_range,mem_Icc]
   omega
private def ends_top7 {A:Finset ℕ} {k l e a b:ℕ} (hk:13 ≤ k)
   (hl:l+3=2*k) (hab:a+b+2=k)
   (he:1 ≤ e) (he4:e ≤ 4) (ha:a*e<l) (hb:b*e<l)
   (hA:A=T3_ends l e a b) (h3:l-3 ∈ A) (h2:l-2 ∈ A) (h1:l-1 ∉ A) :
   OddTop7Family A k:=by
 have hmem (x:ℕ):x ∈ A ↔
     (x ≤ a*e ∧ x%e=0) ∨ (x ≤ l ∧ l-x ≤ b*e ∧ (l-x)%e=0):=by
   rw [hA,mem_ends_iff he hb]
 have h₁:=(hmem (l-1)).not.mp h1
 have h₂:=(hmem (l-2)).mp h2
 have h₃:=(hmem (l-3)).mp h3
 unfold OddTop7Family
 interval_cases e
 · omega
 · have ha':2*a=l-3:=by omega
   have hb':b=1:=by omega
   refine Or.inl ?_
   ext x
   rw [hmem]
   simp only [mem_union,mem_filter,mem_range,mem_insert,mem_singleton]
   omega
 · have ha':3*a=l-2:=by omega
   refine Or.inr (Or.inl ⟨by omega,?_⟩)
   ext x
   rw [hmem]
   simp only [mem_union,mem_filter,mem_range,mem_Icc]
   omega
 · omega
def odd_large_top2 {A:Finset ℕ} {l:ℕ}
   (hq:13 ≤ A.card) (hl:l+3=2*A.card) (hbound:∀ x ∈ A,x ≤ l)
   (htop:l ∈ A) (h1:l-1 ∈ A) (hgap:(gapSet A l).card=2)
   (hdbl:T3_no_double A l) (hcore:InvOddCore A l):OddTop2Family A A.card:=by
 rcases hcore with ⟨e,a,b,he,he4,hab,ha,hb,hA⟩ | ⟨t,ht,ht3,h3,honly,hfull⟩
 · exact ends_top2 hq rfl hl hab he he4 ha hb hA h1 hgap
 · have hl3:=Nat.mod_eq_zero_of_dvd h3
   have ht2:(l-1)%3=t:=by have:=honly _ h1; omega
   obtain ⟨q,hqt,hqp,hqk,hshape⟩:=interval_three_shape h3 htop hbound ht ht2 h1
     (fun x hx ht' => by have:=hbound x hx; omega) honly hfull hdbl
   unfold OddTop2Family
   refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,?_⟩)))
   ext x
   rw [hshape]
   simp only [mem_union,mem_filter,mem_range,mem_Icc]
   omega
def odd_large_top7 {A:Finset ℕ} {l:ℕ}
   (hq:13 ≤ A.card) (hl:l+3=2*A.card) (hbound:∀ x ∈ A,x ≤ l)
   (htop:l ∈ A) (h3:l-3 ∈ A) (h2:l-2 ∈ A) (h1:l-1 ∉ A)
   (hdbl:T3_no_double A l) (hcore:InvOddCore A l):OddTop7Family A A.card:=by
 rcases hcore with ⟨e,a,b,he,he4,hab,ha,hb,hA⟩ | ⟨t,ht,ht3,hdiv,honly,hfull⟩
 · exact ends_top7 hq hl hab he he4 ha hb hA h3 h2 h1
 · have hl3:=Nat.mod_eq_zero_of_dvd hdiv
   have ht2:(l-2)%3=t:=by have:=honly _ h2; omega
   obtain ⟨q,hqt,hqp,hqk,hshape⟩:=interval_three_shape hdiv htop hbound ht ht2 h2
     (fun x hx ht' => by have:=hbound x hx; omega) honly hfull hdbl
   unfold OddTop7Family
   refine Or.inr (Or.inr (Or.inl ⟨by omega,?_⟩))
   ext x
   rw [hshape]
   simp only [mem_union,mem_filter,mem_range,mem_Icc]
   omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def OddTop2Candidates (k:ℕ):Finset (Finset ℕ) :=
 (Icc 1 (k - 3)).image (fun m => range (m + 1) ∪ Icc (m + k - 1) (2 * k - 3)) ∪
 (if k % 3 = 2 then {(range (2 * k - 3)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 1) (2 * k - 3)).filter (fun x => x % 3 = (k - 1) % 3)} else ∅) ∪
 (if k % 2 = 0 then {(range (2 * k - 3)).filter (fun x => x % 4 = 0) ∪
       (range (2 * k - 2)).filter (fun x => x % 4 = 1)} else ∅) ∪
 (if k % 3 = 0 then {(range (2 * k - 2)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 1) (2 * k - 4)).filter (fun x => x % 3 = (k - 1) % 3)} else ∅) ∪ S2
def OddTop7Candidates (k:ℕ):Finset (Finset ℕ) :=
 {(range (2 * k - 5)).filter (fun x => x % 2 = 0) ∪ {2 * k - 5, 2 * k - 3}} ∪
 (if k % 3 = 1 then {(range (2 * k - 4)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 2) (2 * k - 3)).filter (fun x => x % 3 = (k - 2) % 3)} else ∅) ∪
 (if k % 3 = 0 then {(range (2 * k - 2)).filter (fun x => x % 3 = 0) ∪
       (Icc (k - 2) (2 * k - 5)).filter (fun x => x % 3 = (k - 2) % 3)} else ∅) ∪ S7a
private def mem_if_singleton {p:Prop} [Decidable p] {A B:Finset ℕ} :
   A ∈ (if p then ({B}:Finset (Finset ℕ)) else ∅) ↔ p ∧ A = B:=by
 by_cases h:p <;> simp [h]
def InvOddFinite (k:ℕ):Prop :=
 let l:=2 * k - 3
 ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
   let d:=w₂ - w₁
   let m:=d.gcd l
   let v:=if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
   ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
     let A:=T3_oddPattern l d m v U
     A.card = k → 0 ∈ A →
     (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * k - 7 → A ∈ OddTop2Candidates k) ∧
     (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (2*l+1) A = 3 * k - 7 →
       A ∈ OddTop7Candidates k)
def oddTop2Family_of_finite {A:Finset ℕ} {k:ℕ} (hk:3 ≤ k)
   (h:A ∈ OddTop2Candidates k):OddTop2Family A k:=by
 simp only [OddTop2Candidates,mem_union,mem_if_singleton,mem_image,mem_Icc] at h
 rcases h with ((((⟨m,hm,hA⟩ | h) | h) | h) | h)
 · exact Or.inl ⟨m,hm.1,by omega,hA.symm⟩
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr (Or.inl h))
 · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
 · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
def oddTop7Family_of_finite {A:Finset ℕ} {k:ℕ}
   (h:A ∈ OddTop7Candidates k):OddTop7Family A k:=by
 simp only [OddTop7Candidates,mem_union,mem_if_singleton,mem_singleton] at h
 rcases h with (((h | h) | h) | h)
 · exact Or.inl h
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr (Or.inl h))
 · exact Or.inr (Or.inr (Or.inr h))
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def tableRange8 (lo hi:ℕ):Prop :=
 let l:=2 * 8 - 3
 ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
   let d:=w₂ - w₁
   let m:=d.gcd l
   let v:=if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
   ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
     let A:=T3_oddPattern l d m v U
     A.card = 8 → 0 ∈ A →
     (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 8 - 7 → A ∈ OddTop2Candidates 8) ∧
     (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (2*l+1) A = 3 * 8 - 7 →
       A ∈ OddTop7Candidates 8)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_1_4:tableRange8 1 4:=by
 unfold tableRange8
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_4_7:tableRange8 4 7:=by
 unfold tableRange8
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_7_10:tableRange8 7 10:=by
 unfold tableRange8
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_10_13:tableRange8 10 13:=by
 unfold tableRange8
 decide +kernel
def invOddFinite8:InvOddFinite 8:=by
 intro w hw
 have hw':=mem_Ico.mp hw
 change 1 ≤ w ∧ w < 13 at hw'
 by_cases h4:w < 4
 · exact table8_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
 by_cases h7:w < 7
 · exact table8_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
 by_cases h10:w < 10
 · exact table8_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
 exact table8_10_13 w (mem_Ico.mpr ⟨by omega,by omega⟩)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def tableRange9 (lo hi:ℕ):Prop :=
 let l:=2 * 9 - 3
 ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
   let d:=w₂ - w₁
   let m:=d.gcd l
   let v:=if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
   ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
     let A:=T3_oddPattern l d m v U
     A.card = 9 → 0 ∈ A →
     (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 9 - 7 → A ∈ OddTop2Candidates 9) ∧
     (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (2*l+1) A = 3 * 9 - 7 →
       A ∈ OddTop7Candidates 9)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_1_4:tableRange9 1 4:=by
 unfold tableRange9
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_4_7:tableRange9 4 7:=by
 unfold tableRange9
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_7_10:tableRange9 7 10:=by
 unfold tableRange9
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_10_13:tableRange9 10 13:=by
 unfold tableRange9
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_13_15:tableRange9 13 15:=by
 unfold tableRange9
 decide +kernel
def invOddFinite9:InvOddFinite 9:=by
 intro w hw
 have hw':=mem_Ico.mp hw
 change 1 ≤ w ∧ w < 15 at hw'
 by_cases h4:w < 4
 · exact table9_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
 by_cases h7:w < 7
 · exact table9_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
 by_cases h10:w < 10
 · exact table9_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
 by_cases h13:w < 13
 · exact table9_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
 exact table9_13_15 w (mem_Ico.mpr ⟨by omega,by omega⟩)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def tableRange10 (lo hi:ℕ):Prop :=
 let l:=2 * 10 - 3
 ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
   let d:=w₂ - w₁
   let m:=d.gcd l
   let v:=if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
   ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
     let A:=T3_oddPattern l d m v U
     A.card = 10 → 0 ∈ A →
     (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 10 - 7 → A ∈ OddTop2Candidates 10) ∧
     (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (2*l+1) A = 3 * 10 - 7 →
       A ∈ OddTop7Candidates 10)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_1_4:tableRange10 1 4:=by
 unfold tableRange10
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_4_7:tableRange10 4 7:=by
 unfold tableRange10
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_7_10:tableRange10 7 10:=by
 unfold tableRange10
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_10_13:tableRange10 10 13:=by
 unfold tableRange10
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_13_16:tableRange10 13 16:=by
 unfold tableRange10
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_16_17:tableRange10 16 17:=by
 unfold tableRange10
 decide +kernel
def invOddFinite10:InvOddFinite 10:=by
 intro w hw
 have hw':=mem_Ico.mp hw
 change 1 ≤ w ∧ w < 17 at hw'
 by_cases h4:w < 4
 · exact table10_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
 by_cases h7:w < 7
 · exact table10_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
 by_cases h10:w < 10
 · exact table10_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
 by_cases h13:w < 13
 · exact table10_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
 by_cases h16:w < 16
 · exact table10_13_16 w (mem_Ico.mpr ⟨by omega,h16⟩)
 exact table10_16_17 w (mem_Ico.mpr ⟨by omega,by omega⟩)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def tableRange11 (lo hi:ℕ):Prop :=
 let l:=2 * 11 - 3
 ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
   let d:=w₂ - w₁
   let m:=d.gcd l
   let v:=if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
   ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
     let A:=T3_oddPattern l d m v U
     A.card = 11 → 0 ∈ A →
     (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 11 - 7 → A ∈ OddTop2Candidates 11) ∧
     (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (2*l+1) A = 3 * 11 - 7 →
       A ∈ OddTop7Candidates 11)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_1_4:tableRange11 1 4:=by
 unfold tableRange11
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_4_7:tableRange11 4 7:=by
 unfold tableRange11
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_7_10:tableRange11 7 10:=by
 unfold tableRange11
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_10_13:tableRange11 10 13:=by
 unfold tableRange11
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_13_16:tableRange11 13 16:=by
 unfold tableRange11
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_16_19:tableRange11 16 19:=by
 unfold tableRange11
 decide +kernel
def invOddFinite11:InvOddFinite 11:=by
 intro w hw
 have hw':=mem_Ico.mp hw
 change 1 ≤ w ∧ w < 19 at hw'
 by_cases h4:w < 4
 · exact table11_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
 by_cases h7:w < 7
 · exact table11_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
 by_cases h10:w < 10
 · exact table11_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
 by_cases h13:w < 13
 · exact table11_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
 by_cases h16:w < 16
 · exact table11_13_16 w (mem_Ico.mpr ⟨by omega,h16⟩)
 exact table11_16_19 w (mem_Ico.mpr ⟨by omega,by omega⟩)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def tableRange12 (lo hi:ℕ):Prop :=
 let l:=2 * 12 - 3
 ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
   let d:=w₂ - w₁
   let m:=d.gcd l
   let v:=if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
   ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
     let A:=T3_oddPattern l d m v U
     A.card = 12 → 0 ∈ A →
     (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 12 - 7 → A ∈ OddTop2Candidates 12) ∧
     (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (2*l+1) A = 3 * 12 - 7 →
       A ∈ OddTop7Candidates 12)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_1_4:tableRange12 1 4:=by
 unfold tableRange12
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_4_7:tableRange12 4 7:=by
 unfold tableRange12
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_7_10:tableRange12 7 10:=by
 unfold tableRange12
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_10_13:tableRange12 10 13:=by
 unfold tableRange12
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_13_16:tableRange12 13 16:=by
 unfold tableRange12
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_16_19:tableRange12 16 19:=by
 unfold tableRange12
 decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_19_21:tableRange12 19 21:=by
 unfold tableRange12
 decide +kernel
def invOddFinite12:InvOddFinite 12:=by
 intro w hw
 have hw':=mem_Ico.mp hw
 change 1 ≤ w ∧ w < 21 at hw'
 by_cases h4:w < 4
 · exact table12_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
 by_cases h7:w < 7
 · exact table12_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
 by_cases h10:w < 10
 · exact table12_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
 by_cases h13:w < 13
 · exact table12_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
 by_cases h16:w < 16
 · exact table12_13_16 w (mem_Ico.mpr ⟨by omega,h16⟩)
 by_cases h19:w < 19
 · exact table12_16_19 w (mem_Ico.mpr ⟨by omega,h19⟩)
 exact table12_19_21 w (mem_Ico.mpr ⟨by omega,by omega⟩)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def T3_modular_half {l w v:ℕ} (hl:Odd l) (hv:v < l)
   (h:(2*v)%l = w):v = if w%2 = 0 then w/2 else (w+l)/2:=by
 obtain ⟨t,ht⟩:=hl
 by_cases hc:2*v < l
 · rw [Nat.mod_eq_of_lt hc] at h
   simp only [if_pos (show w%2 = 0 by omega)]
   omega
 · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
   simp only [if_neg (show w%2≠0 by omega)]
   omega
private def odd_pattern_finite {A:Finset ℕ} {l w₁ w₂ v:ℕ} {U:Finset ℕ}
   (hq:8 ≤ A.card) (hq':A.card ≤ 12) (hl:l+3=2*A.card)
   (h0:0 ∈ A) (hbound:∀ x ∈ A,x≤l) (hR:(R A).card = 3*A.card-7)
   (hw₁:0<w₁) (hw:w₁<w₂) (hw₂:w₂<l) (hv:v<l) (hhalf:2*v%l=w₂)
   (hU:U ⊆ range (Nat.gcd (w₂-w₁) l)) (hcU:U.card=(Nat.gcd (w₂-w₁) l-1)/2)
   (hnU:v%Nat.gcd (w₂-w₁) l ∉ U)
   (hA:A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U) :
   (l-1 ∈ A → OddTop2Family A A.card) ∧
   (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → OddTop7Family A A.card):=by
 have hfinite:InvOddFinite A.card:=by
   have h:A.card=8 ∨ A.card=9 ∨ A.card=10 ∨ A.card=11 ∨ A.card=12:=by omega
   rcases h with h | h | h | h | h <;> rw [h]
   · exact invOddFinite8
   · exact invOddFinite9
   · exact invOddFinite10
   · exact invOddFinite11
   · exact invOddFinite12
 have hOdd:Odd l:=⟨A.card-2,by omega⟩
 have hcanon:=T3_modular_half hOdd hv hhalf
 unfold InvOddFinite at hfinite
 dsimp only at hfinite
 rw [show 2*A.card-3=l by omega] at hfinite
 have htab:=hfinite w₁ (mem_Ico.mpr ⟨hw₁,by omega⟩) w₂ (mem_Ico.mpr ⟨hw,hw₂⟩)
 rw [← hcanon] at htab
 have hUm:U ⊆ (range (Nat.gcd (w₂-w₁) l)).erase (v%Nat.gcd (w₂-w₁) l):=by
   intro u hu
   exact mem_erase.mpr ⟨fun h => hnU (h ▸ hu),hU hu⟩
 have htab:=htab U (mem_powersetCard.mpr ⟨hUm,hcU⟩)
 rw [← hA] at htab
 have hf:T3_fast_card (2*l+1) A = 3*A.card-7:=by
   rw [T3_fast_card_eq_of_bound hbound (by omega),hR]
 obtain ⟨h2,h7⟩:=htab rfl h0
 exact ⟨fun h => oddTop2Family_of_finite (by omega) (h2 h hf),
   fun h3 h2' h1 => oddTop7Family_of_finite (h7 h3 h2' h1 hf)⟩
private def odd_classification
   (hTwoGap:two_gap_stmt) (hDecomp:two_gap_decomp_stmt)
   {A:Finset ℕ} {l:ℕ} (hq:8≤A.card) (hl:l+3=2*A.card)
   (h0:0∈ A) (hTop:l∈ A) (hbound:∀ x ∈ A,x≤l)
   (hg:A.gcd id=1) (hR:(R A).card=3*A.card-7) :
   (l-1 ∈ A → OddTop2Family A A.card) ∧
   (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → OddTop7Family A A.card):=by
 have hgap:=hTwoGap A l (by omega) h0 hTop hbound hg hl.le
 obtain ⟨hwCard,hnd⟩:=T3_eq_no_double (by omega) hl h0 hTop hbound hgap hR
 by_cases hh:A.card≤12
 · obtain ⟨w₁,w₂,v,U,hw,hw₂,hW,hv,hhalf,hU,hUc,hUs,hA⟩ :=
     hDecomp A l h0 hTop hbound hl hwCard
   have hw₁:0<w₁:=by
     have hm:w₁ ∈ gapSet A l:=by rw [hW]; simp
     have hn:w₁ ∉ A:=(mem_filter.mp hm).2.1
     by_contra! h
     exact hn (show w₁=0 by omega ▸ h0)
   exact odd_pattern_finite hq hh hl h0 hbound hR hw₁ hw hw₂ hv hhalf hU hUc hUs hA
 · have hc:=inv_odd_core hTwoGap hDecomp (by omega) hl h0 hTop hbound hg hR
   exact ⟨fun h => odd_large_top2 (by omega) hl hbound hTop h hwCard hnd hc,
     fun h3 h2 h1 => odd_large_top7 (by omega) hl hbound hTop h3 h2 h1 hnd hc⟩
private def adjacent_gcd {A:Finset ℕ} {u:ℕ} (h:u∈ A) (h':u+1∈ A) :
   A.gcd id=1:=by
 have hd:=Nat.dvd_sub (Finset.gcd_dvd (f:=id) h') (Finset.gcd_dvd (f:=id) h)
 change A.gcd id ∣ u+1-u at hd
 rw [show u+1-u=1 by omega] at hd
 exact Nat.dvd_one.mp hd
def inv_t2_from
   (hTwoGap:two_gap_stmt) (hDecomp:two_gap_decomp_stmt):InvT2:=by
 intro A hq h0 ⟨h1,hTop,hbound⟩ hR
 let l:=2*A.card-3
 have hl:l+3=2*A.card:=by dsimp [l]; omega
 have hg:=adjacent_gcd h1 (show (2*A.card-4)+1 ∈ A by
   rwa [show 2*A.card-4+1=2*A.card-3 by omega])
 have h1':l-1∈ A:=by rwa [show l-1=2*A.card-4 by omega]
 exact (odd_classification hTwoGap hDecomp hq hl h0 hTop hbound hg hR).1 h1'
def inv_t7a_from
   (hTwoGap:two_gap_stmt) (hDecomp:two_gap_decomp_stmt):InvT7a:=by
 intro A hq h0 ⟨h3,h2,hTop,_,hbound,htop⟩ hR
 let l:=2*A.card-3
 have hl:l+3=2*A.card:=by dsimp [l]; omega
 have hg:=adjacent_gcd h3 (show (2*A.card-6)+1 ∈ A by
   rwa [show 2*A.card-6+1=2*A.card-5 by omega])
 have h3':l-3∈ A:=by rwa [show l-3=2*A.card-6 by omega]
 have h2':l-2∈ A:=by rwa [show l-2=2*A.card-5 by omega]
 have h1:l-1∉ A:=by
   intro h
   have:=htop (l-1) h (by omega)
   omega
 exact (odd_classification hTwoGap hDecomp hq hl h0 hTop hbound hg hR).2 h3' h2' h1
end OMA.FL.S2
namespace OMA.FL.B2
open Finset
section Abstract
variable {G:Type*} [AddCommGroup G] (P:Set G) {w₁ w₂:G}
 (AI₁:∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
 (AI₂:∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
 (CV₁:∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂:∀ x, x ∈ P ∨ w₂ - x ∈ P)
include AI₁ CV₂ in
def step_in {x:G} (hx:x ∈ P) (hne:x + x ≠ w₁):x + (w₂ - w₁) ∈ P:=by
 have h1:w₁ - x ∉ P:=fun h => hne (AI₁ x hx h)
 rcases CV₂ (w₁ - x) with h | h
 · exact absurd h h1
 · rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel] at h
include AI₂ CV₁ in
def step_out {x:G} (hx:x ∉ P) (hne:(w₁ - x) + (w₁ - x) ≠ w₂) :
   x + (w₂ - w₁) ∉ P:=by
 intro h
 have h1:w₁ - x ∈ P:=(CV₁ x).resolve_left hx
 exact hne (AI₂ _ h1 (by rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel]))
def half_mem_of_CV {c w:G} (hc:c + c = w) (CV:∀ x, x ∈ P ∨ w - x ∈ P):c ∈ P:=by
 rcases CV c with h | h
 · exact h
 · rwa [show w - c = c by rw [← hc]; abel] at h
include AI₂ CV₁ in
def end_out (h12:w₁ ≠ w₂) {c:G} (hc:c + c = w₁):c + (w₂ - w₁) ∉ P:=by
 intro h
 have hcP:=half_mem_of_CV P hc CV₁
 exact h12 (by rw [← hc]; exact AI₂ c hcP (by rwa [show w₂ - c = c + (w₂ - w₁) by rw [← hc]; abel]))
include AI₁ CV₂ in
def start_out (h12:w₁ ≠ w₂) {v:G} (hv:v + v = w₂):v - (w₂ - w₁) ∉ P:=by
 intro h
 have hvP:=half_mem_of_CV P hv CV₂
 exact h12 (by rw [← hv]; exact (AI₁ v hvP (by rwa [show w₁ - v = v - (w₂ - w₁) by rw [← hv]; abel])).symm)
def half_iff {v:G} (hv:v + v = w₂) (t:ℕ) :
   (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ ↔ (2 * t + 1) • (w₂ - w₁) = 0:=by
 constructor
 · intro h
   have:(2 * t + 1) • (w₂ - w₁) = (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) - w₁ - (v + v - w₂):=by
     rw [add_smul, mul_smul, two_smul, one_smul]; abel
   rw [this, h, hv]; abel
 · intro h
   have:(v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ + (v + v - w₂) + (2 * t + 1) • (w₂ - w₁):=by
     rw [add_smul, mul_smul, two_smul, one_smul]; abel
   rw [this, h, hv]; abel
end Abstract
section Arcs
variable {G:Type*} [AddCommGroup G] (P:Set G) {w₁ w₂:G}
 (AI₁:∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
 (AI₂:∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
 (CV₁:∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂:∀ x, x ∈ P ∨ w₂ - x ∈ P)
 (h12:w₁ ≠ w₂) (hn:0 < addOrderOf (w₂ - w₁))
def nsmul_d_eq_zero_iff (k:ℕ):k • (w₂ - w₁) = 0 ↔ (addOrderOf (w₂ - w₁)) ∣ k :=
 addOrderOf_dvd_iff_nsmul_eq_zero.symm
include AI₁ CV₂ in
def arc_mem_upto {v:G} (hv:v + v = w₂) (T:ℕ)
   (hT:∀ t < T, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1):∀ t ≤ T, v + t • (w₂ - w₁) ∈ P:=by
 intro t ht
 induction t with
 | zero => simpa using half_mem_of_CV P hv CV₂
 | succ t ih =>
   have hmem:=ih (by omega)
   have hne:(v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) ≠ w₁:=by
     rw [Ne, half_iff hv t, nsmul_d_eq_zero_iff]; exact hT t (by omega)
   have:=step_in P AI₁ CV₂ hmem hne
   rwa [succ_nsmul, ← add_assoc]
include AI₁ CV₂ h12 hn in
def order_odd {v:G} (hv:v + v = w₂):Odd (addOrderOf (w₂ - w₁)):=by
 by_contra hodd
 rw [Nat.not_odd_iff_even] at hodd
 have hT:∀ t < (addOrderOf (w₂ - w₁)) - 1, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1:=by
   intro t _ hdvd
   have:=(even_iff_two_dvd.mp hodd).trans hdvd
   omega
 have hmem:=arc_mem_upto P AI₁ CV₂ hv ((addOrderOf (w₂ - w₁)) - 1) hT ((addOrderOf (w₂ - w₁)) - 1) le_rfl
 have hstart:=start_out P AI₁ CV₂ h12 hv
 apply hstart
 have:((addOrderOf (w₂ - w₁)) - 1) • (w₂ - w₁) = -(w₂ - w₁):=by
   rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel hn, addOrderOf_nsmul_eq_zero]
 rwa [this, ← sub_eq_add_neg] at hmem
include AI₁ CV₂ h12 hn in
def arc_mem {v:G} (hv:v + v = w₂):∀ t ≤ ((addOrderOf (w₂ - w₁)) - 1) / 2, v + t • (w₂ - w₁) ∈ P:=by
 have hodd:=order_odd P AI₁ CV₂ h12 hn hv
 apply arc_mem_upto P AI₁ CV₂ hv
 intro t ht hdvd
 have:=Nat.le_of_dvd (by omega) hdvd
 obtain ⟨j, hj⟩:=hodd
 omega
include AI₁ AI₂ CV₁ CV₂ h12 hn in
def arc_out {v:G} (hv:v + v = w₂) :
   ∀ t, ((addOrderOf (w₂ - w₁)) - 1) / 2 < t → t < (addOrderOf (w₂ - w₁)) → v + t • (w₂ - w₁) ∉ P:=by
 have hodd:=order_odd P AI₁ CV₂ h12 hn hv
 obtain ⟨j, hj⟩:=hodd
 intro t ht1 ht2
 induction t with
 | zero => omega
 | succ t ih =>
   by_cases hbase:t = ((addOrderOf (w₂ - w₁)) - 1) / 2
   · subst hbase
     have hc:(v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) + (v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) = w₁:=by
       rw [half_iff hv, nsmul_d_eq_zero_iff]
       rw [show 2 * (((addOrderOf (w₂ - w₁)) - 1) / 2) + 1 = (addOrderOf (w₂ - w₁)) by omega]
     have:=end_out P AI₂ CV₁ h12 hc
     rw [succ_nsmul, ← add_assoc]; exact this
   · have hprev:=ih (by omega) (by omega)
     have hne:(w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁))) ≠ w₂:=by
       intro h
       have h2:(2 * t + 2) • (w₂ - w₁) = 0:=by
         have:(2 * t + 2) • (w₂ - w₁) = -(((w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁)))) - w₂) - ((v + v) - w₂):=by
           rw [add_smul, mul_smul, two_smul, two_smul]; abel
         rw [this, h, hv]; abel
       rw [nsmul_d_eq_zero_iff] at h2
       have hcop:Nat.Coprime (addOrderOf (w₂ - w₁)) 2 :=
         Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
       have:(addOrderOf (w₂ - w₁)) ∣ t + 1:=hcop.dvd_of_dvd_mul_right (by rw [show (t + 1) * 2 = 2 * t + 2 by ring]; exact h2)
       have:=Nat.le_of_dvd (by omega) this
       omega
     have:=step_out P AI₂ CV₁ hprev hne
     rwa [succ_nsmul, ← add_assoc]
include AI₁ CV₂ h12 hn in
def coset_mem {v₀:G} (hv₀:v₀ + v₀ = w₂) {x:G} (hx:x ∈ P)
   (hoff:∀ v, v + v = w₂ → ∀ t:ℕ, x ≠ v + t • (w₂ - w₁)) :
   ∀ t:ℕ, x + t • (w₂ - w₁) ∈ P:=by
 obtain ⟨j, hj⟩:=order_odd P AI₁ CV₂ h12 hn hv₀
 have hnd:(addOrderOf (w₂ - w₁)) • (w₂ - w₁) = 0:=addOrderOf_nsmul_eq_zero _
 intro t
 induction t with
 | zero => simpa using hx
 | succ t ih =>
   have hne:(x + t • (w₂ - w₁)) + (x + t • (w₂ - w₁)) ≠ w₁:=by
     intro hc
     set c:=x + t • (w₂ - w₁) with hcdef
     set s:=((addOrderOf (w₂ - w₁)) - 1) / 2
     have h2s:(2 * s + 1) • (w₂ - w₁) = 0:=by
       rw [show 2 * s + 1 = (addOrderOf (w₂ - w₁)) by omega]; exact hnd
     have hv:(c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = w₂:=by
       have:(c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = (c + c) - w₁ + w₂ - (2 * s + 1) • (w₂ - w₁):=by
         rw [add_smul, mul_smul, two_smul, one_smul]; abel
       rw [this, hc, h2s]; abel
     apply hoff _ hv (s + ((addOrderOf (w₂ - w₁)) - 1) * t)
     have hnt:((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = 0:=by rw [mul_comm, mul_smul, hnd, smul_zero]
     have:c - s • (w₂ - w₁) + (s + ((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) = x + ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁):=by
       rw [hcdef, add_smul]
       have:((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = (((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) + t • (w₂ - w₁):=by
         rw [← add_smul]; congr 1
         rcases Nat.eq_zero_or_pos t with h | h
         · subst h; simp
         · have:1 ≤ (addOrderOf (w₂ - w₁)):=hn
           nlinarith [Nat.sub_add_cancel this]
       rw [this]; abel
     rw [this, hnt, add_zero]
   have:=step_in P AI₁ CV₂ ih hne
   rwa [succ_nsmul, ← add_assoc]
end Arcs
section Interface
variable {A:Finset ℕ} {l:ℕ}
def two_gap_setup (hA:∀ a ∈ A, a ≤ l) (hlk:l + 3 ≤ 2 * A.card) (hl0:0 < l)
   {w₁ w₂:ℕ} (h1:w₁ ∈ Wset A l) (h2:w₂ ∈ Wset A l) (h12:w₁ ≠ w₂) :
   haveI:NeZero l:=⟨by omega⟩
   (∀ x, x ∈ (↑(Pmod A l):Set (ZMod l)) → (w₁:ZMod l) - x ∈ (↑(Pmod A l):Set (ZMod l)) → x + x = w₁) ∧
   (∀ x, x ∈ (↑(Pmod A l):Set (ZMod l)) → (w₂:ZMod l) - x ∈ (↑(Pmod A l):Set (ZMod l)) → x + x = w₂) ∧
   (∀ x, x ∈ (↑(Pmod A l):Set (ZMod l)) ∨ (w₁:ZMod l) - x ∈ (↑(Pmod A l):Set (ZMod l))) ∧
   (∀ x, x ∈ (↑(Pmod A l):Set (ZMod l)) ∨ (w₂:ZMod l) - x ∈ (↑(Pmod A l):Set (ZMod l))) ∧
   (w₁:ZMod l) ≠ w₂ ∧ 0 < addOrderOf ((w₂:ZMod l) - w₁) ∧ ∃ v:ZMod l, v + v = w₂:=by
 haveI:NeZero l:=⟨by omega⟩
 obtain ⟨cv1, -⟩:=gap_CV_half hA hlk h1
 obtain ⟨cv2, v, -, hv⟩:=gap_CV_half hA hlk h2
 refine ⟨fun x hx hy => gap_AI hA h1 x hx hy, fun x hx hy => gap_AI hA h2 x hx hy,
   fun x => cv1 x, fun x => cv2 x, ?_, addOrderOf_pos _, v, hv⟩
 intro h
 rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp h1).1,
   Nat.mod_eq_of_lt (mem_Wset.mp h2).1] at h
 exact h12 h
def two_gap_order_odd (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l + 3 ≤ 2 * A.card) {w₁ w₂:ℕ} (h1:w₁ ∈ Wset A l) (h2:w₂ ∈ Wset A l)
   (h12:w₁ ≠ w₂):Odd (addOrderOf ((w₂:ZMod l) - w₁)):=by
 have hl0:0 < l:=by have:=(mem_Wset.mp h1).1; omega
 obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩:=two_gap_setup hA hlk hl0 h1 h2 h12
 exact order_odd _ AI1 CV2 hne hn hv
def two_gap_arc_mem (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l + 3 ≤ 2 * A.card) {w₁ w₂:ℕ} (h1:w₁ ∈ Wset A l) (h2:w₂ ∈ Wset A l)
   (h12:w₁ ≠ w₂) :
   ∀ v:ZMod l, v + v = (w₂:ZMod l) → ∀ t:ℕ, t ≤ (addOrderOf ((w₂:ZMod l) - w₁) - 1) / 2 →
     v + t • ((w₂:ZMod l) - w₁) ∈ Pmod A l:=by
 have hl0:0 < l:=by have:=(mem_Wset.mp h1).1; omega
 obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩:=two_gap_setup hA hlk hl0 h1 h2 h12
 intro v hv t ht
 exact arc_mem _ AI1 CV2 hne hn hv t ht
def two_gap_arc_out (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l + 3 ≤ 2 * A.card) {w₁ w₂:ℕ} (h1:w₁ ∈ Wset A l) (h2:w₂ ∈ Wset A l)
   (h12:w₁ ≠ w₂) :
   ∀ v:ZMod l, v + v = (w₂:ZMod l) → ∀ t:ℕ,
     (addOrderOf ((w₂:ZMod l) - w₁) - 1) / 2 < t → t < addOrderOf ((w₂:ZMod l) - w₁) →
     v + t • ((w₂:ZMod l) - w₁) ∉ Pmod A l:=by
 have hl0:0 < l:=by have:=(mem_Wset.mp h1).1; omega
 obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩:=two_gap_setup hA hlk hl0 h1 h2 h12
 intro v hv t ht1 ht2
 exact arc_out _ AI1 AI2 CV1 CV2 hne hn hv t ht1 ht2
def two_gap_coset (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l + 3 ≤ 2 * A.card) {w₁ w₂:ℕ} (h1:w₁ ∈ Wset A l) (h2:w₂ ∈ Wset A l)
   (h12:w₁ ≠ w₂) :
   ∀ x ∈ Pmod A l, (∀ v:ZMod l, v + v = (w₂:ZMod l) → ∀ t:ℕ,
     x ≠ v + t • ((w₂:ZMod l) - w₁)) → ∀ t:ℕ, x + t • ((w₂:ZMod l) - w₁) ∈ Pmod A l:=by
 have hl0:0 < l:=by have:=(mem_Wset.mp h1).1; omega
 obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩:=two_gap_setup hA hlk hl0 h1 h2 h12
 intro x hx hoff t
 exact coset_mem _ AI1 CV2 hne hn hv hx hoff t
end Interface
end OMA.FL.B2
namespace OMA.FL
open Finset
def OrbitPrims (A:Finset ℕ) (l w₁ w₂:ℕ):Prop :=
 Odd (addOrderOf ((w₂:ZMod l) - w₁)) ∧
 (∀ v:ZMod l, v + v = (w₂:ZMod l) → ∀ t:ℕ, t ≤ (addOrderOf ((w₂:ZMod l) - w₁) - 1) / 2 →
     v + t • ((w₂:ZMod l) - w₁) ∈ B2.Pmod A l) ∧
 (∀ v:ZMod l, v + v = (w₂:ZMod l) → ∀ t:ℕ,
     (addOrderOf ((w₂:ZMod l) - w₁) - 1) / 2 < t → t < addOrderOf ((w₂:ZMod l) - w₁) →
     v + t • ((w₂:ZMod l) - w₁) ∉ B2.Pmod A l) ∧
 (∀ x ∈ B2.Pmod A l, (∀ v:ZMod l, v + v = (w₂:ZMod l) → ∀ t:ℕ,
     x ≠ v + t • ((w₂:ZMod l) - w₁)) → ∀ t:ℕ, x + t • ((w₂:ZMod l) - w₁) ∈ B2.Pmod A l)
def mem_of_pmod (A:Finset ℕ) (l x:ℕ) (h0:0 ∈ A) (hle:∀ a ∈ A, a ≤ l) (hx:x < l)
   (hP:(x:ZMod l) ∈ B2.Pmod A l):x ∈ A:=by
 simp only [B2.Pmod, mem_image] at hP
 obtain ⟨a, ha, hax⟩:=hP
 rw [ZMod.natCast_eq_natCast_iff'] at hax
 have hal:=hle a ha
 rcases lt_or_eq_of_le hal with h | h
 · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hx] at hax; rwa [← hax]
 · subst h; rw [Nat.mod_self, Nat.mod_eq_of_lt hx] at hax; rw [← hax]; exact h0
def pmod_of_mem (A:Finset ℕ) (l x:ℕ) (hx:x ∈ A):(x:ZMod l) ∈ B2.Pmod A l:=by
 simp only [B2.Pmod, mem_image]; exact ⟨x, hx, rfl⟩
def half_unique {l:ℕ} (hl:Odd l) {v v' w:ZMod l} (hv:v + v = w) (hv':v' + v' = w) :
   v = v':=by
 have h2:IsUnit (2:ZMod l):=by
   rw [show (2:ZMod l) = ((2:ℕ):ZMod l) by norm_num, ZMod.isUnit_iff_coprime]
   exact Nat.coprime_two_left.2 hl
 have:(2:ZMod l) * v = 2 * v':=by rw [two_mul, two_mul, hv, hv']
 exact h2.mul_left_cancel this
def gcd_mem_multiples {l:ℕ} [NeZero l] (dn:ℕ) :
   ∃ s:ℕ, ((Nat.gcd dn l:ℕ):ZMod l) = s • (dn:ZMod l):=by
 have hg:((Nat.gcd dn l:ℕ):ℤ) = dn * Nat.gcdA dn l + l * Nat.gcdB dn l:=Nat.gcd_eq_gcd_ab dn l
 refine ⟨(Nat.gcdA dn l:ZMod l).val, ?_⟩
 have hcast:((Nat.gcd dn l:ℕ):ZMod l) = (dn:ZMod l) * (Nat.gcdA dn l:ZMod l):=by
   have:=congrArg (fun z:ℤ => (z:ZMod l)) hg
   push_cast at this; rw [this, ZMod.natCast_self, zero_mul, add_zero]
 rw [hcast, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
def decomp_of_prims (A:Finset ℕ) (l:ℕ) (h0:0 ∈ A) (hl:l ∈ A) (hle:∀ a ∈ A, a ≤ l)
   (hlk:l + 3 = 2 * A.card) (hW:(gapSet A l).card = 2)
   (hprims:∀ w₁ w₂, w₁ ∈ gapSet A l → w₂ ∈ gapSet A l → w₁ < w₂ → OrbitPrims A l w₁ w₂) :
   ∃ w₁ w₂ v:ℕ, ∃ U:Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
     (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
     U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
     A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
             fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
           ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)):=by
 classical
 obtain ⟨x, y, hxy, hxyW⟩:=card_eq_two.1 hW
 obtain ⟨w₁, w₂, h12, hWeq⟩:∃ w₁ w₂, w₁ < w₂ ∧ gapSet A l = {w₁, w₂}:=by
   rcases lt_or_gt_of_ne hxy with h | h
   · exact ⟨x, y, h, hxyW⟩
   · exact ⟨y, x, h, by rw [hxyW, pair_comm]⟩
 have hw₁:w₁ ∈ gapSet A l:=by rw [hWeq]; simp
 have hw₂:w₂ ∈ gapSet A l:=by rw [hWeq]; simp
 have hw₂l:w₂ < l:=by
   have:=(mem_filter.1 hw₂).1; exact mem_range.1 this
 obtain ⟨hodd, harc, hout, hcos⟩:=hprims w₁ w₂ hw₁ hw₂ h12
 have hlpos:0 < l:=by omega
 haveI:NeZero l:=⟨by omega⟩
 have hlodd:Odd l:=⟨A.card - 2, by omega⟩
 set dn:=w₂ - w₁ with hdn
 have hdnpos:0 < dn:=by omega
 have hdnl:dn < l:=by omega
 have hd:((w₂:ZMod l) - w₁) = (dn:ZMod l):=by rw [hdn, Nat.cast_sub h12.le]
 set m:=Nat.gcd dn l with hm
 have hmpos:0 < m:=Nat.gcd_pos_of_pos_left _ hdnpos
 have hmdl:m ∣ l:=Nat.gcd_dvd_right dn l
 have hmdd:m ∣ dn:=Nat.gcd_dvd_left dn l
 set h:=l / m with hh
 have hlmh:l = m * h:=(Nat.mul_div_cancel' hmdl).symm
 have hn:addOrderOf ((w₂:ZMod l) - w₁) = h:=by
   rw [hd, ZMod.addOrderOf_coe dn (by omega), Nat.gcd_comm]
 rw [hn] at hodd harc hout
 simp only [hd] at harc hout hcos
 have hh3:3 ≤ h:=by
   obtain ⟨j, hj⟩:=hodd
   have hne1:h ≠ 1:=by
     intro h1
     have:addOrderOf (dn:ZMod l) = 1:=by rw [← hd, hn, h1]
     rw [AddMonoid.addOrderOf_eq_one_iff, ZMod.natCast_eq_zero_iff] at this
     exact absurd (Nat.le_of_dvd hdnpos this) (by omega)
   omega
 set vn:=(w₂ * ((l + 1) / 2)) % l with hvn
 have hvnl:vn < l:=Nat.mod_lt _ hlpos
 have h2v:((2 * vn:ℕ):ZMod l) = (w₂:ZMod l):=by
   have:2 * ((l + 1) / 2) = l + 1:=by obtain ⟨j, hj⟩:=hlodd; omega
   rw [ZMod.natCast_eq_natCast_iff', hvn, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
     show 2 * (w₂ * ((l + 1) / 2)) = w₂ * l + w₂ by rw [mul_left_comm, this]; ring]
   simp [Nat.add_mod]
 have hvhalf:(vn:ZMod l) + (vn:ZMod l) = (w₂:ZMod l):=by
   rw [← h2v]; push_cast; ring
 have h2vmod:(2 * vn) % l = w₂:=by
   have:=(ZMod.natCast_eq_natCast_iff' _ _ _).1 h2v
   rwa [Nat.mod_eq_of_lt hw₂l] at this
 have toA:∀ z, z < l → (z:ZMod l) ∈ B2.Pmod A l → z ∈ A:=fun z hz hP =>
   mem_of_pmod A l z h0 hle hz hP
 obtain ⟨s, hs⟩:=gcd_mem_multiples (l:=l) dn
 have coset:∀ a, a < l → (∀ t:ℕ, (a:ZMod l) + t • (dn:ZMod l) ∈ B2.Pmod A l) →
     ∀ i, i < h → a % m + i * m ∈ A:=by
   intro a ha hall i hi
   have hamh:a / m < h:=by
     rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at ha; linarith [mul_comm h m]
   have hlt:a % m + i * m < l:=by
     have:=Nat.mod_lt a hmpos
     rw [hlmh]; nlinarith
   apply toA _ hlt
   have hkey:((a % m + i * m:ℕ):ZMod l) = (a:ZMod l) + ((i + h - a / m) * s) • (dn:ZMod l):=by
     rw [mul_nsmul', ← hs, nsmul_eq_mul]
     have e1:a % m + a / m * m = a:=Nat.mod_add_div' a m
     have e3:(i + h - a / m) * m + (a / m) * m = (i + h) * m:=by
       rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
     have e4:(i + h) * m = i * m + h * m:=Nat.add_mul i h m
     have enat:a % m + i * m + h * m = a + (i + h - a / m) * m:=by omega
     have e2:((h * m:ℕ):ZMod l) = 0:=by rw [mul_comm, ← hlmh, ZMod.natCast_self]
     have:=congrArg (fun z:ℕ => (z:ZMod l)) enat
     simp only [Nat.cast_add, Nat.cast_mul] at this
     rw [show ((h:ZMod l) * (m:ZMod l)) = ((h * m:ℕ):ZMod l) by push_cast; ring, e2, add_zero] at this
     push_cast
     rw [this]
     try (congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring)
   rw [hkey]; exact hall _
 have arcmem:∀ i, i < (h + 1) / 2 → (vn + i * dn) % l ∈ A:=by
   intro i hi
   apply toA _ (Nat.mod_lt _ hlpos)
   have:(((vn + i * dn) % l:ℕ):ZMod l) = (vn:ZMod l) + i • (dn:ZMod l):=by
     rw [ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
   rw [this]; exact harc _ hvhalf i (by obtain ⟨j, hj⟩:=hodd; omega)
 set U:=(range m).filter (fun u => ∀ i, i < h → u + i * m ∈ A) with hU
 have hmodl:∀ z, z % l % m = z % m:=fun z => Nat.mod_mod_of_dvd z hmdl
 have arcres:∀ i, (vn + i * dn) % l % m = vn % m:=by
   intro i; rw [hmodl]
   obtain ⟨c, hc⟩:=hmdd
   rw [hc, show vn + i * (m * c) = vn + m * (i * c) by ring, Nat.add_mul_mod_self_left]
 have hcosI:∀ u ∈ U, ∀ i, i < h → u + i * m ∈ A:=fun u hu => (mem_filter.1 hu).2
 have hvU:vn % m ∉ U:=by
   intro hv
   set t₀:=(h + 1) / 2
   have ht₀:t₀ < h:=by omega
   set y:=(vn + t₀ * dn) % l
   have hyl:y < l:=Nat.mod_lt _ hlpos
   have hyA:y ∈ A:=by
     have e:y = y % m + (y / m) * m:=(Nat.mod_add_div' y m).symm
     rw [e, show y % m = vn % m from arcres t₀]
     apply hcosI _ hv
     rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at hyl; linarith [mul_comm h m]
   have hyP:=pmod_of_mem A l y hyA
   have:((y:ℕ):ZMod l) = (vn:ZMod l) + t₀ • (dn:ZMod l):=by
     simp only [y]; rw [ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
   rw [this] at hyP
   exact hout _ hvhalf t₀ (by obtain ⟨j, hj⟩:=hodd; omega) ht₀ hyP
 set C:=(U ×ˢ range h).image fun p:ℕ × ℕ => p.1 + p.2 * m with hC
 set Arc:=(range ((h + 1) / 2)).image fun i => (vn + i * dn) % l with hArc
 have hAeq:A = insert l (C ∪ Arc):=by
   ext a
   simp only [mem_insert, mem_union, hC, hArc, mem_image, mem_product, mem_range, Prod.exists]
   constructor
   · intro ha
     by_cases hal:a = l
     · exact Or.inl hal
     right
     have hal':a < l:=lt_of_le_of_ne (hle a ha) hal
     have haP:=pmod_of_mem A l a ha
     by_cases hon:∃ v':ZMod l, v' + v' = (w₂:ZMod l) ∧ ∃ t:ℕ, (a:ZMod l) = v' + t • (dn:ZMod l)
     · obtain ⟨v', hv', t, hat⟩:=hon
       have hvv:v' = (vn:ZMod l):=half_unique hlodd hv' hvhalf
       subst hvv
       have hnord:addOrderOf (dn:ZMod l) = h:=by rw [← hd, hn]
       set t':=t % h
       have ht':(a:ZMod l) = (vn:ZMod l) + t' • (dn:ZMod l):=by
         rw [hat, show t' = t % addOrderOf (dn:ZMod l) by rw [hnord], mod_addOrderOf_nsmul]
       have ht'h:t' < h:=Nat.mod_lt _ (by omega)
       by_cases hsmall:t' < (h + 1) / 2
       · right
         refine ⟨t', hsmall, ?_⟩
         have:(((vn + t' * dn) % l:ℕ):ZMod l) = (a:ZMod l):=by
           rw [ht', ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
         rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt hal'] at this
         exact this
       · exfalso
         rw [ht'] at haP
         exact hout _ hvhalf t' (by obtain ⟨j, hj⟩:=hodd; omega) ht'h haP
     · push Not at hon
       have hall:=hcos _ haP (fun v' hv' t h' => hon v' hv' t h')
       left
       refine ⟨a % m, a / m, ⟨?_, ?_⟩, Nat.mod_add_div' a m⟩
       · exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hmpos), coset a hal' hall⟩
       · rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at hal'; linarith [mul_comm h m]
   · rintro (rfl | ⟨u, i, ⟨hu, hi⟩, rfl⟩ | ⟨i, hi, rfl⟩)
     · exact hl
     · exact hcosI u hu i hi
     · exact arcmem i hi
 have hCcard:C.card = U.card * h:=by
   rw [hC, card_image_of_injOn, card_product, card_range]
   intro p hp q hq hpq
   simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hq
   have hpu:p.1 < m:=mem_range.1 (mem_filter.1 hp.1).1
   have hqu:q.1 < m:=mem_range.1 (mem_filter.1 hq.1).1
   simp only at hpq
   have h1:p.1 = q.1:=by
     have:=congrArg (· % m) hpq; simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpu,
       Nat.mod_eq_of_lt hqu] at this; exact this
   have h2:p.2 = q.2:=by
     rw [h1] at hpq; exact Nat.eq_of_mul_eq_mul_right hmpos (by omega)
   exact Prod.ext h1 h2
 have hArccard:Arc.card = (h + 1) / 2:=by
   rw [hArc, card_image_of_injOn, card_range]
   intro i hi j hj hij
   simp only [coe_range, Set.mem_Iio] at hi hj
   simp only at hij
   have hc:=congrArg (fun z:ℕ => (z:ZMod l)) hij
   simp only [ZMod.natCast_mod] at hc
   push_cast at hc
   have:i • (dn:ZMod l) = j • (dn:ZMod l):=by
     rw [nsmul_eq_mul, nsmul_eq_mul]; linear_combination hc
   have hnord:addOrderOf (dn:ZMod l) = h:=by rw [← hd, hn]
   exact nsmul_injOn_Iio_addOrderOf (by rw [hnord]; simp; omega) (by rw [hnord]; simp; omega) this
 have hdisj:Disjoint C Arc:=by
   rw [disjoint_left]
   intro z hz hz'
   simp only [hC, hArc, mem_image, mem_product, mem_range, Prod.exists] at hz hz'
   obtain ⟨u, i, ⟨hu, hi⟩, rfl⟩:=hz
   obtain ⟨j, hj, hj'⟩:=hz'
   have hum:u < m:=mem_range.1 (mem_filter.1 hu).1
   have:=congrArg (· % m) hj'
   simp only [arcres, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hum] at this
   exact hvU (this ▸ hu)
 have hlnot:l ∉ C ∪ Arc:=by
   simp only [mem_union, hC, hArc, mem_image, mem_product, mem_range, Prod.exists, not_or]
   constructor
   · rintro ⟨u, i, ⟨hu, hi⟩, he⟩
     have hum:u < m:=mem_range.1 (mem_filter.1 hu).1
     rw [hlmh] at he; nlinarith
   · rintro ⟨j, -, he⟩
     have:=Nat.mod_lt (vn + j * dn) hlpos; omega
 have hcardA:A.card = 1 + U.card * h + (h + 1) / 2:=by
   conv_lhs => rw [hAeq]
   rw [card_insert_of_notMem hlnot, card_union_of_disjoint hdisj, hCcard, hArccard]; ring
 have hUcard:U.card = (m - 1) / 2:=by
   obtain ⟨j, hj⟩:=hodd
   have h2:(h + 1) / 2 = j + 1:=by omega
   rw [h2] at hcardA
   have e:(2 * U.card + 1) * h = m * h:=by
     have:l + 3 = 2 * (1 + U.card * h + (j + 1)):=by rw [← hcardA]; exact hlk
     rw [hlmh] at this; nlinarith
   have:=Nat.eq_of_mul_eq_mul_right (by omega:0 < h) e
   omega
 refine ⟨w₁, w₂, vn, U, h12, hw₂l, hWeq, hvnl, h2vmod, filter_subset _ _, hUcard, hvU, ?_⟩
 exact hAeq
def two_gap_decomp_proved:∀ (A:Finset ℕ) (l:ℕ), 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
   l + 3 = 2 * A.card → (gapSet A l).card = 2 →
   ∃ w₁ w₂ v:ℕ, ∃ U:Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
     (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
     U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
     A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
             fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
           ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)):=by
 intro A l h0 hl hle hlk hW
 apply decomp_of_prims A l h0 hl hle hlk hW
 intro w₁ w₂ h1 h2 h12
 have hlk':l + 3 ≤ 2 * A.card:=le_of_eq hlk
 exact ⟨B2.two_gap_order_odd hle h0 hl hlk' h1 h2 h12.ne,
   B2.two_gap_arc_mem hle h0 hl hlk' h1 h2 h12.ne,
   B2.two_gap_arc_out hle h0 hl hlk' h1 h2 h12.ne,
   B2.two_gap_coset hle h0 hl hlk' h1 h2 h12.ne⟩
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
private def inv_two_gap:two_gap_stmt:=by
 intro A l hk h0 hl hbound hg hlen
 have hc:A.card ≤ (range (l+1)).card :=
   card_le_card (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (hbound a ha)))
 rw [card_range] at hc
 exact B2.Wset_card_le_two hbound (by omega) hlen
def inv_t2:InvT2 :=
 inv_t2_from inv_two_gap two_gap_decomp_proved
def inv_t7a:InvT7a :=
 inv_t7a_from inv_two_gap two_gap_decomp_proved
end OMA.FL.S2
namespace OMA.FL
open Finset B2
private def cast_mem_Pmod {A:Finset ℕ} {l:ℕ} [NeZero l]
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) {x:ℕ} (hx:x < l) :
   (x:ZMod l) ∈ Pmod A l ↔ x ∈ A:=by
 constructor
 · intro h
   obtain ⟨a, ha, he⟩:=mem_image.mp h
   rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx] at he
   by_cases hl:a = l
   · subst a
     have hx0:x = 0:=by simpa using he.symm
     simpa [hx0] using h0
   · have hal:=lt_of_le_of_ne (hA a ha) hl
     rw [Nat.mod_eq_of_lt hal] at he
     simpa [← he] using ha
 · intro h
   exact mem_image.mpr ⟨x,h,rfl⟩
private def even_gap_fixed {A:Finset ℕ} {l w:ℕ} [NeZero l]
   (hA:∀ a ∈ A, a ≤ l) (hlk:l+4=2*A.card) (hw:w ∈ Wset A l) :
   ∀ x:ZMod l, x+x=(w:ZMod l) → x ∈ Pmod A l:=by
 let P:=Pmod A l
 let Q:=P.image (fun x => (w:ZMod l)-x)
 let F:=(univ:Finset (ZMod l)).filter (fun x => x+x=(w:ZMod l))
 have hQ:Q.card=P.card:=card_image_of_injective _ (fun x y h => by simpa using h)
 have hIE:=card_union_add_card_inter P Q
 have hU:(P ∪ Q).card ≤ l:=by
   have h:=card_le_univ (P ∪ Q)
   simpa [ZMod.card] using h
 have hPc:A.card-1 ≤ P.card:=card_Pmod_ge hA
 have hPQs:P ∩ Q ⊆ F:=by
   intro x hx
   obtain ⟨hxP,hxQ⟩:=mem_inter.mp hx
   obtain ⟨y,hy,rfl⟩:=mem_image.mp hxQ
   refine mem_filter.mpr ⟨mem_univ _,gap_AI hA hw _ hxP ?_⟩
   simpa only [sub_sub_cancel] using hy
 have hF:F.card ≤ 2:=by
   have hp:l%2=0:=by omega
   simpa [F,hp] using card_halves_le (w:ZMod l)
 have he:P ∩ Q = F:=eq_of_subset_of_card_le hPQs (by omega)
 intro x hx
 have hxF:x ∈ F:=mem_filter.mpr ⟨mem_univ _,hx⟩
 rw [← he] at hxF
 exact (mem_inter.mp hxF).1
def even_gap_pair {A:Finset ℕ} {l w x y:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l)
   (hx:x ≤ l) (hy:y ≤ l) (hs:x+y=w ∨ x+y=w+l) :
   (x ∈ A ∨ y ∈ A) ∧ (x ∈ A → y ∈ A → x=y):=by
 obtain ⟨hwl,hwA,hwR,hwR'⟩:=mem_Wset.mp hw
 have hlo:0<l:=by omega
 letI:NeZero l:=⟨by omega⟩
 have hcast (t:ℕ) (ht:t ≤ l) :
     (t:ZMod l) ∈ Pmod A l ↔ t ∈ A:=by
   by_cases h:t=l
   · subst t
     have hz:(0:ZMod l) ∈ Pmod A l:=by
       simpa using (cast_mem_Pmod hA h0 (x:=0) hlo).mpr h0
     simp [hl,hz]
   · exact cast_mem_Pmod hA h0 (lt_of_le_of_ne ht h)
 have hsum:(w:ZMod l)-(x:ZMod l)=(y:ZMod l):=by
   apply sub_eq_iff_eq_add.mpr
   rw [← Nat.cast_add, add_comm y x]
   rcases hs with h | h <;> simp [h]
 refine ⟨?_, ?_⟩
 · rcases (gap_CV_half hA (by omega) hw).1 (x:ZMod l) with h | h
   · exact Or.inl ((hcast x hx).mp h)
   · exact Or.inr ((hcast y hy).mp (hsum ▸ h))
 · intro hxA hyA
   by_contra hxy
   have hR:=mem_R.mpr ⟨x,hxA,y,hyA,hxy,rfl⟩
   rcases hs with h | h
   · exact hwR (h ▸ hR)
   · exact hwR' (h ▸ hR)
def even_gap_even {A:Finset ℕ} {l w:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (hlk:l+4=2*A.card) (hw:w ∈ Wset A l):w%2=0:=by
 have hwl:=(mem_Wset.mp hw).1
 have hlo:0<l:=by omega
 letI:NeZero l:=⟨by omega⟩
 obtain ⟨c,_,hc⟩:=(gap_CV_half hA (by omega) hw).2
 rw [← ZMod.natCast_zmod_val c, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff',
   Nat.mod_eq_of_lt hwl] at hc
 have hd:=Nat.div_add_mod (c.val+c.val) l
 rw [hc] at hd
 have hl_even:l = 2 * (l/2):=by omega
 let q:=(c.val+c.val)/l
 have he:l*q = 2*((l/2)*q):=by
   calc
     l*q = (2*(l/2))*q:=congrArg (· * q) hl_even
     _ = _:=Nat.mul_assoc _ _ _
 change l*q+w=c.val+c.val at hd
 rw [he] at hd
 omega
def even_gap_midpoints {A:Finset ℕ} {l w:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l) :
   w/2 ∈ A ∧ (w+l)/2 ∈ A:=by
 have hwl:=(mem_Wset.mp hw).1
 have he:=even_gap_even hA hlk hw
 letI:NeZero l:=⟨by omega⟩
 constructor
 · refine (cast_mem_Pmod hA h0 (by omega)).mp (even_gap_fixed hA hlk hw _ ?_)
   rw [← Nat.cast_add, show w / 2 + w / 2 = w by omega]
 · refine (cast_mem_Pmod hA h0 (by omega)).mp (even_gap_fixed hA hlk hw _ ?_)
   rw [← Nat.cast_add, show (w+l)/2+(w+l)/2=w+l by omega, Nat.cast_add]
   simp
private def even_gap_go_up {A:Finset ℕ} {l w s m b:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l)
   (hs:s=w ∨ s=w+l) (hm:2*m=s) (hmA:m ∈ A)
   (hb:b ≤ l) (hbs:b ≤ s) (hsR:s-1 ∉ R A) :
   ∀ x, m ≤ x → x ≤ b → x ∈ A:=by
 have walk (j:ℕ) (hj:m+j ≤ b):m+j ∈ A:=by
   induction j with
   | zero => simpa using hmA
   | succ j ih =>
     have hx:m+j ∈ A:=ih (by omega)
     let y:=s-1-(m+j)
     have hy:y ∉ A:=by
       intro hyA
       apply hsR
       exact mem_R.mpr ⟨m+j,hx,y,hyA,by dsimp [y]; omega,by dsimp [y]; omega⟩
     have hsum:m+(j+1)+y=s:=by dsimp [y]; omega
     have h:=(even_gap_pair hA h0 hl hlk hw (x:=m+(j+1)) (y:=y)
       (by omega) (by dsimp [y]; omega) (by rw [hsum]; exact hs)).1
     exact h.resolve_right hy
 intro x hx hx'
 simpa [Nat.add_sub_of_le hx] using walk (x-m) (by omega)
private def even_gap_go_down {A:Finset ℕ} {l w s m b:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l)
   (hs:s=w ∨ s=w+l) (hm:2*m=s) (hmA:m ∈ A)
   (hb:s-b ≤ l) (hsR:s+1 ∉ R A) :
   ∀ x, b ≤ x → x ≤ m → x ∈ A:=by
 have hmL:=hA m hmA
 have walk (j:ℕ) (hj:j ≤ m-b):m-j ∈ A:=by
   induction j with
   | zero => simpa using hmA
   | succ j ih =>
     have hx:m-j ∈ A:=ih (by omega)
     let y:=s+1-(m-j)
     have hy:y ∉ A:=by
       intro hyA
       apply hsR
       exact mem_R.mpr ⟨m-j,hx,y,hyA,by dsimp [y]; omega,by dsimp [y]; omega⟩
     have hsum:m-(j+1)+y=s:=by dsimp [y]; omega
     have h:=(even_gap_pair hA h0 hl hlk hw (x:=m-(j+1)) (y:=y)
       (by omega) (by dsimp [y]; omega) (by rw [hsum]; exact hs)).1
     exact h.resolve_right hy
 intro x hx hx'
 have h:=walk (m-x) (by omega)
 rwa [show m-(m-x)=x by omega] at h
def even_gap_prev_sum {A:Finset ℕ} {l w:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l):w-1 ∈ R A:=by
 have ⟨hwl,hwA,_,_⟩:=mem_Wset.mp hw
 have hw0:w≠0:=fun h => hwA (h.symm ▸ h0)
 have he:=even_gap_even hA hlk hw
 have hm:=(even_gap_midpoints hA h0 hlk hw).1
 by_contra hh
 have hy:=even_gap_go_up hA h0 hl hlk hw (s:=w) (m:=w/2) (b:=w-1)
   (Or.inl rfl) (by omega) hm (by omega) (by omega) hh (w-1) (by omega) le_rfl
 exact hh (mem_R.mpr ⟨0,h0,w-1,hy,by omega,by omega⟩)
def even_gap_next_sum {A:Finset ℕ} {l w:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l):(w+1)+l ∈ R A:=by
 have hwl:=(mem_Wset.mp hw).1
 have he:=even_gap_even hA hlk hw
 have hm:=(even_gap_midpoints hA h0 hlk hw).2
 by_contra hh
 have hhs:w+l+1 ∉ R A:=by simpa [Nat.add_right_comm] using hh
 have hy:=even_gap_go_down hA h0 hl hlk hw (s:=w+l) (m:=(w+l)/2) (b:=w+1)
   (Or.inr rfl) (by omega) hm (by omega) hhs (w+1) le_rfl (by omega)
 exact hh (mem_R.mpr ⟨w+1,hy,l,hl,by omega,by omega⟩)
def even_gap_upper_of_prev {A:Finset ℕ} {l w:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l) (hs:w-1+l ∉ R A) :
   ∀ x, (w+l)/2 ≤ x → x ≤ l → x ∈ A:=by
 have ⟨hwl,hwA,_,_⟩:=mem_Wset.mp hw
 have hw0:w≠0:=fun h => hwA (h.symm ▸ h0)
 have he:=even_gap_even hA hlk hw
 have hm:=(even_gap_midpoints hA h0 hlk hw).2
 exact even_gap_go_up hA h0 hl hlk hw (s:=w+l) (m:=(w+l)/2) (b:=l)
   (Or.inr rfl) (by omega) hm le_rfl (by omega) (by
     rwa [show w+l-1=w-1+l by omega])
def even_gap_lower_of_next {A:Finset ℕ} {l w:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l) (hs:w+1 ∉ R A) :
   ∀ x ≤ w/2, x ∈ A:=by
 have he:=even_gap_even hA hlk hw
 have hm:=(even_gap_midpoints hA h0 hlk hw).1
 intro x hx
 exact even_gap_go_down hA h0 hl hlk hw (s:=w) (m:=w/2) (b:=0)
   (Or.inl rfl) (by omega) hm (by have:=(mem_Wset.mp hw).1; omega) hs x (by omega) hx
end OMA.FL
namespace OMA.FL
open Finset B2
private def pair_rep_interval {A:Finset ℕ} {u v:ℕ}
   (hs:u+v ∉ R A) :
   let B:=A ∩ Icc u v
   let f:=fun x:ℕ => min x (u+v-x)
   Set.InjOn f B ∧ B.image f ⊆ Icc u ((u+v)/2):=by
 dsimp only
 constructor
 · intro x hx y hy he
   have hxA:=(mem_inter.mp hx).1
   have hyA:=(mem_inter.mp hy).1
   have hxI:=mem_Icc.mp (mem_inter.mp hx).2
   have hyI:=mem_Icc.mp (mem_inter.mp hy).2
   by_contra hne
   apply hs
   refine mem_R.mpr ⟨x,hxA,y,hyA,hne,?_⟩
   simp only [min_def] at he
   split_ifs at he <;> omega
 · intro z hz
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
   have hxI:=mem_Icc.mp (mem_inter.mp hx).2
   apply mem_Icc.mpr
   simp only [min_def]
   split_ifs <;> omega
def no_sum_interval_card {A:Finset ℕ} {u v:ℕ}
   (hs:u+v ∉ R A) :
   (A ∩ Icc u v).card ≤ (u+v)/2+1-u:=by
 obtain ⟨hi,hh⟩:=pair_rep_interval hs
 have hc:=card_le_card hh
 rwa [card_image_of_injOn hi,Nat.card_Icc] at hc
def no_sum_saturated_pair {A:Finset ℕ} {u v x y:ℕ}
   (hs:u+v ∉ R A) (hc:(u+v)/2+1-u ≤ (A ∩ Icc u v).card)
   (hx:x ∈ Icc u v) (hy:y ∈ Icc u v) (hxy:x+y=u+v) :
   x ∈ A ∨ y ∈ A:=by
 obtain ⟨hi,hh⟩:=pair_rep_interval hs
 have heq:=eq_of_subset_of_card_le hh (by rw [card_image_of_injOn hi,Nat.card_Icc]; exact hc)
 have hxI:=mem_Icc.mp hx
 have hyI:=mem_Icc.mp hy
 have hz:min x y ∈ Icc u ((u+v)/2):=by
   apply mem_Icc.mpr
   simp only [min_def]; split_ifs <;> omega
 rw [← heq] at hz
 obtain ⟨z,hza,he⟩:=mem_image.mp hz
 have hzA:=(mem_inter.mp hza).1
 have hzI:=mem_Icc.mp (mem_inter.mp hza).2
 have hzxy:z=x ∨ z=y:=by
   simp only [min_def] at he
   split_ifs at he <;> omega
 rcases hzxy with rfl | rfl
 · exact Or.inl hzA
 · exact Or.inr hzA
def even_gap_low_card {A:Finset ℕ} {l w:ℕ}
   (hA:∀ a ∈ A, a ≤ l) (h0:0 ∈ A) (hl:l ∈ A)
   (hlk:l+4=2*A.card) (hw:w ∈ Wset A l) :
   (A ∩ Icc 0 w).card = w/2+1:=by
 obtain ⟨hwl,_,hwR,_⟩:=mem_Wset.mp hw
 have hs:0+w ∉ R A:=by simpa using hwR
 obtain ⟨hin,hsub⟩:=pair_rep_interval hs
 have hrev:Icc 0 ((0+w)/2) ⊆ (A ∩ Icc 0 w).image (fun x => min x (0+w-x)):=by
   intro i hi
   have hii:=(mem_Icc.mp hi).2
   have hor:=(even_gap_pair hA h0 hl hlk hw (x:=i) (y:=w-i) (by omega) (by omega)
     (Or.inl (by omega))).1
   rcases hor with h | h
   · exact mem_image.mpr ⟨i,mem_inter.mpr ⟨h,mem_Icc.mpr ⟨by omega,by omega⟩⟩,by
       simp only [min_def]; split_ifs <;> omega⟩
   · exact mem_image.mpr ⟨w-i,mem_inter.mpr ⟨h,mem_Icc.mpr ⟨by omega,by omega⟩⟩,by
       simp only [min_def]; split_ifs <;> omega⟩
 have h:=Finset.Subset.antisymm hsub hrev
 have hc:=congrArg Finset.card h
 rw [card_image_of_injOn hin] at hc
 simpa only [Nat.card_Icc,zero_add,Nat.sub_zero] using hc
structure InvEvenCtx (A:Finset ℕ) (l:ℕ):Prop where
 big:8 ≤ A.card
 len:l+4=2*A.card
 zero:0 ∈ A
 one:1 ∈ A
 two:2 ∈ A
 top:l ∈ A
 bounded:∀ x ∈ A, x ≤ l
 eqR:(R A).card=3*A.card-7
def EvenDouble (A:Finset ℕ) (l x:ℕ):Prop :=
 x<l ∧ x ∉ A ∧ x ∈ R A ∧ x+l ∈ R A
namespace InvEvenCtx
variable {A:Finset ℕ} {l:ℕ} (H:InvEvenCtx A l)
include H
def gap_card (D:Finset ℕ) (hD:∀ x ∈ D, EvenDouble A l x) :
   1+D.card ≤ (Wset A l).card:=by
 have h:=card_R_ge_count H.bounded H.zero H.top (by have:=H.len; have:=H.big; omega) D hD
 have he:=H.eqR; have hl:=H.len; have hk:=H.big
 omega
def gap_card_le:(Wset A l).card ≤ 2 :=
 Wset_card_le_two H.bounded (by have:=H.len; have:=H.big; omega) (by have:=H.len; omega)
def no_double_one (h:(Wset A l).card=1) {x:ℕ} (hx:EvenDouble A l x):False:=by
 have hh:=H.gap_card {x} (by simpa using hx)
 rw [h,card_singleton] at hh
 omega
def double_unique {x y:ℕ} (hx:EvenDouble A l x) (hy:EvenDouble A l y):x=y:=by
 by_contra h
 have hh:=H.gap_card {x,y} (by
   intro z hz
   simp only [mem_insert,mem_singleton] at hz
   rcases hz with rfl | rfl <;> assumption)
 rw [card_insert_of_notMem (by simpa using h),card_singleton] at hh
 have:=H.gap_card_le
 omega
def gap_bounds {w:ℕ} (hw:w ∈ Wset A l):4 ≤ w ∧ w ≤ l-2 ∧ w%2=0:=by
 have hw':=mem_Wset.mp hw
 have he:=even_gap_even H.bounded H.len hw
 have hn0:w≠0:=fun h => hw'.2.1 (h.symm ▸ H.zero)
 have hn2:w≠2:=fun h => hw'.2.1 (h.symm ▸ H.two)
 have hl:=H.len
 omega
def pair {w x y:ℕ} (hw:w ∈ Wset A l) (hx:x ≤ l) (hy:y ≤ l)
   (hs:x+y=w ∨ x+y=w+l) :
   (x ∈ A ∨ y ∈ A) ∧ (x ∈ A → y ∈ A → x=y) :=
 even_gap_pair H.bounded H.zero H.top H.len hw hx hy hs
def gap_prev_absent {w:ℕ} (hw:w ∈ Wset A l):w-1 ∉ A:=by
 have hb:=H.gap_bounds hw
 intro h
 have hh:=H.pair hw (x:=w-1) (y:=1) (by omega) (by omega) (Or.inl (by omega))
 have:=hh.2 h H.one
 omega
def gap_next_absent {w:ℕ} (hw:w ∈ Wset A l) (hw':w<l-2)
   (hl1:l-1 ∈ A):w+1 ∉ A:=by
 intro h
 have hh:=H.pair hw (x:=w+1) (y:=l-1) (by omega) (by omega) (Or.inr (by omega))
 have:=hh.2 h hl1
 omega
end InvEvenCtx
end OMA.FL
namespace OMA.FL
open Finset B2
namespace InvEvenCtx
variable {A:Finset ℕ} {l:ℕ} (H:InvEvenCtx A l)
def prefix_card_after_interval {c b w:ℕ} (hcb:c ≤ b) (hbw:b ≤ w)
   (hI:∀ x, c<x → x ≤ b → x ∈ A) (hN:∀ x, b<x → x ≤ w → x ∉ A) :
   (A ∩ Icc 0 w).card = (A ∩ Icc 0 c).card + (b-c):=by
 have he:A ∩ Icc 0 w = (A ∩ Icc 0 c) ∪ Icc (c+1) b:=by
   ext x
   simp only [mem_inter,mem_Icc,mem_union,Nat.zero_le,true_and]
   constructor
   · rintro ⟨hx,hxw⟩
     by_cases h:x ≤ c
     · exact Or.inl ⟨hx,h⟩
     · exact Or.inr ⟨by omega,by by_contra! hh; exact hN x hh hxw hx⟩
   · rintro (⟨hx,hx'⟩ | ⟨hx,hx'⟩)
     · exact ⟨hx,by omega⟩
     · exact ⟨hI x (by omega) hx',by omega⟩
 have hd:Disjoint (A ∩ Icc 0 c) (Icc (c+1) b):=by
   rw [disjoint_left]
   intro x hx hy
   have:=(mem_Icc.mp (mem_inter.mp hx).2).2
   have:=(mem_Icc.mp hy).1
   omega
 rw [he,card_union_of_disjoint hd,Nat.card_Icc]
 congr 1
 omega
include H
def two_interval_shape {w:ℕ} (hw:w ∈ Wset A l)
   (hlo:∀ x ≤ w/2, x ∈ A) (hhi:∀ x, (w+l)/2 ≤ x → x ≤ l → x ∈ A) :
   A = Icc 0 (w/2) ∪ Icc ((w+l)/2) l:=by
 ext x
 simp only [mem_union,mem_Icc,Nat.zero_le,true_and]
 constructor
 · intro hx
   have hxL:=H.bounded x hx
   by_cases h:x ≤ w/2
   · exact Or.inl h
   by_cases h':(w+l)/2 ≤ x
   · exact Or.inr ⟨h',hxL⟩
   exfalso
   by_cases hxw:x ≤ w
   · have hn:=hlo (w-x) (by omega)
     have hh:=(H.pair hw hxL (by have:=H.gap_bounds hw; omega) (Or.inl (show x+(w-x)=w by omega))).2 hx hn
     omega
   · have hn:=hhi (w+l-x) (by omega) (by omega)
     have hh:=(H.pair hw hxL (by omega) (Or.inr (show x+(w+l-x)=w+l by omega))).2 hx hn
     omega
 · rintro (hx | ⟨hx,hx'⟩)
   · exact hlo x hx
   · exact hhi x hx hx'
def two_gaps_shape {w₁ w₂:ℕ} (hw₁:w₁ ∈ Wset A l) (hw₂:w₂ ∈ Wset A l) (h12:w₁<w₂) :
   A = Icc 0 ((A.card-5)/2) ∪ Icc (A.card-3) ((3*A.card-9)/2) ∪
     {2*A.card-5,2*A.card-4} ∧ A.card%2=1:=by
 have hk:=H.big
 have hlen:=H.len
 have hb1:=H.gap_bounds hw₁
 have hb2:=H.gap_bounds hw₂
 have hNOT2:=(mem_Wset.mp hw₂).2
 have hD:EvenDouble A l (w₁-1):=by
   refine ⟨by omega,H.gap_prev_absent hw₁,even_gap_prev_sum H.bounded H.zero H.top hlen hw₁,?_⟩
   by_contra h
   have hu:=even_gap_upper_of_prev H.bounded H.zero H.top hlen hw₁ h
   by_cases hh:(w₁+l)/2 ≤ w₂
   · exact hNOT2.1 (hu w₂ hh (by omega))
   · have hk2:(w₁+l)/2 < l+w₂-(w₁+l)/2:=by omega
     exact hNOT2.2.2 (mem_R.mpr ⟨(w₁+l)/2,hu _ le_rfl (by omega),
       l+w₂-(w₁+l)/2,hu _ (by omega) (by omega),by omega,by omega⟩)
 have hUpper:∀ x, (w₂+l)/2 ≤ x → x ≤ l → x ∈ A:=by
   apply even_gap_upper_of_prev H.bounded H.zero H.top hlen hw₂
   intro h
   have he:=H.double_unique hD ⟨by omega,H.gap_prev_absent hw₂,
     even_gap_prev_sum H.bounded H.zero H.top hlen hw₂,h⟩
   omega
 have hl1:l-1 ∈ A:=hUpper _ (by omega) (by omega)
 have hw2:w₂=l-2:=by
   by_contra hh
   have hw₂':w₂<l-2:=by omega
   have hLow:∀ x ≤ w₂/2,x ∈ A:=by
     apply even_gap_lower_of_next H.bounded H.zero H.top hlen hw₂
     intro h
     have he:=H.double_unique hD ⟨by omega,H.gap_next_absent hw₂ hw₂' hl1,h,
       even_gap_next_sum H.bounded H.zero H.top hlen hw₂⟩
     omega
   apply (mem_Wset.mp hw₁).2.2.1
   by_cases hh':w₁ ≤ w₂/2
   · exact mem_R.mpr ⟨0,H.zero,w₁,hLow _ hh',by omega,by omega⟩
   · exact mem_R.mpr ⟨w₂/2,hLow _ le_rfl,w₁-w₂/2,hLow _ (by omega),by omega,by omega⟩
 have h1plus:w₁+1 ∉ A:=H.gap_next_absent hw₁ (by omega) hl1
 have h2plus:w₁+2 ∈ A:=by
   have hh:=(H.pair hw₁ (x:=w₁+2) (y:=w₂) (by omega) (by omega) (Or.inr (by omega))).1
   exact hh.resolve_right hNOT2.1
 have hLow:∀ x ≤ w₁/2,x ∈ A:=by
   apply even_gap_lower_of_next H.bounded H.zero H.top hlen hw₁
   intro h
   have he:=H.double_unique hD ⟨by omega,h1plus,h,
     even_gap_next_sum H.bounded H.zero H.top hlen hw₁⟩
   omega
 have hAbsent1 (x:ℕ) (ha:w₁/2<x) (hb:x ≤ w₁+1):x ∉ A:=by
   intro hx
   by_cases h:x ≤ w₁
   · have hh:=(H.pair hw₁ (x:=x) (y:=w₁-x) (by omega) (by omega) (Or.inl (by omega))).2
     have:=hh hx (hLow _ (by omega))
     omega
   · exact h1plus (show x=w₁+1 by omega ▸ hx)
 have hCenter (x:ℕ) (ha:w₂-1-w₁ ≤ x) (hb:x ≤ w₂-1-w₁/2):x ∈ A:=by
   have hh:=(H.pair hw₂ (x:=x) (y:=w₂-x) (by omega) (by omega) (Or.inl (by omega))).1
   exact hh.resolve_right (hAbsent1 _ (by omega) (by omega))
 have hAbsent2 (x:ℕ) (ha:w₂-1-w₁/2<x) (hb:x ≤ w₂):x ∉ A:=by
   intro hx
   have hh:=(H.pair hw₂ (x:=x) (y:=w₂-x) (by omega) (by omega) (Or.inl (by omega))).2
   have:=hh hx (hLow _ (by omega))
   omega
 have hmiddle:w₁+2=w₂/2:=by
   by_contra hne
   let c:=w₂-2-w₁
   have hcs:c+(w₁+2)=w₂:=by dsimp [c]; omega
   have hcA:c ∉ A:=by
     intro hc
     have hh:=(H.pair hw₂ (x:=c) (y:=w₁+2) (by omega) (by omega) (Or.inl hcs)).2 hc h2plus
     exact hne (by omega)
   have hcR:c+l ∈ R A:=mem_R.mpr ⟨c+1,hCenter _ (by dsimp [c]; omega) (by dsimp [c]; omega),
     l-1,hl1,by omega,by omega⟩
   have hncR:c ∉ R A:=by
     intro hc
     have hh:=H.double_unique hD ⟨by dsimp [c]; omega,hcA,hc,hcR⟩
     dsimp [c] at hh
     omega
   have hcUpper:=prefix_card_after_interval (A:=A) (b:=w₂-1-w₁/2) (w:=w₂) (c:=c)
     (by dsimp [c]; omega) (by omega) (fun x hx hy => hCenter x (by dsimp [c] at hx; omega) hy) hAbsent2
   have hcW:=even_gap_low_card H.bounded H.zero H.top hlen hw₂
   have hcc:0+c ∉ R A:=by simpa using hncR
   have hcm:c/2 ∈ A:=by
     have hi:c/2 ∈ Icc 0 c:=mem_Icc.mpr ⟨by omega,by omega⟩
     have h:=no_sum_saturated_pair hcc (by dsimp [c] at *; omega) hi hi (by dsimp [c]; omega)
     exact h.elim id id
   have hup:(w₁+l)/2 ∈ A:=(even_gap_midpoints H.bounded H.zero hlen hw₁).2
   exact hNOT2.2.1 (mem_R.mpr ⟨c/2,hcm,(w₁+l)/2,hup,by dsimp [c]; omega,by dsimp [c]; omega⟩)
 refine ⟨?_,by omega⟩
 ext x
 simp only [mem_union,mem_Icc,Nat.zero_le,true_and,mem_insert,mem_singleton]
 have hmid:=(even_gap_midpoints H.bounded H.zero hlen hw₂).1
 constructor
 · intro hx
   have hxL:=H.bounded x hx
   by_cases hx0:x ≤ w₁/2
   · exact Or.inl (Or.inl (by omega))
   by_cases hx1:x ≤ w₁+1
   · exact False.elim (hAbsent1 x (by omega) hx1 hx)
   by_cases hx2:x ≤ w₂-1-w₁/2
   · exact Or.inl (Or.inr ⟨by omega,by omega⟩)
   by_cases hx3:x ≤ w₂
   · exact False.elim (hAbsent2 x (by omega) hx3 hx)
   · exact Or.inr (by omega)
 · rintro ((hx | ⟨hx,hy⟩) | (hx | hx))
   · exact hLow x (by omega)
   · by_cases ht:x=w₂/2
     · simpa [ht] using hmid
     · exact hCenter x (by omega) (by omega)
   · rw [show x=l-1 by omega]; exact hl1
   · rw [show x=l by omega]; exact H.top
end InvEvenCtx
end OMA.FL
namespace OMA.FL
open Finset B2
namespace InvEvenCtx
variable {A:Finset ℕ} {l:ℕ} (H:InvEvenCtx A l)
include H
def one_gap_shape {w:ℕ} (hw:w ∈ Wset A l) (hc:(Wset A l).card=1) :
   (∃ a, 2 ≤ a ∧ a+3 ≤ A.card ∧ A=Icc 0 a ∪ Icc (a+A.card-2) l) ∨
   (∃ a, 2 ≤ a ∧ a ≤ A.card-5 ∧
     A=Icc 0 a ∪ Icc (A.card-3) (2*A.card-7-a) ∪ {2*A.card-5,2*A.card-4}):=by
 have hlen:=H.len
 have hk:=H.big
 have hwB:=H.gap_bounds hw
 have hlend:l-2=2*(A.card-3):=by omega
 have hmid:=(even_gap_midpoints H.bounded H.zero hlen hw).1
 have hUpper:∀ x, (w+l)/2 ≤ x → x ≤ l → x ∈ A:=by
   apply even_gap_upper_of_prev H.bounded H.zero H.top hlen hw
   intro h
   exact H.no_double_one hc ⟨by omega,H.gap_prev_absent hw,
     even_gap_prev_sum H.bounded H.zero H.top hlen hw,h⟩
 have hl1:l-1 ∈ A:=hUpper _ (by omega) (by omega)
 have regular (hLo:∀ x ≤ w/2,x ∈ A) :
     ∃ a, 2 ≤ a ∧ a+3 ≤ A.card ∧ A=Icc 0 a ∪ Icc (a+A.card-2) l:=by
   refine ⟨w/2,by omega,by omega,?_⟩
   simpa only [show (w+l)/2=w/2+A.card-2 by omega] using H.two_interval_shape hw hLo hUpper
 by_cases hwlt:w<l-2
 · apply Or.inl
   apply regular
   apply even_gap_lower_of_next H.bounded H.zero H.top hlen hw
   intro h
   exact H.no_double_one hc ⟨by omega,H.gap_next_absent hw hwlt hl1,h,
     even_gap_next_sum H.bounded H.zero H.top hlen hw⟩
 have hwE:w=l-2:=by omega
 let C:=Icc 0 w \ A
 have hC:C.Nonempty:=⟨w,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,(mem_Wset.mp hw).2.1⟩⟩
 let p:=C.min' hC
 have hp:=mem_sdiff.mp (min'_mem C hC)
 have hpn:p ∉ A:=hp.2
 let a:=p-1
 have hp3:3 ≤ p:=by
   have h0:p≠0:=fun h => hpn (h.symm ▸ H.zero)
   have h1:p≠1:=fun h => hpn (h.symm ▸ H.one)
   have h2:p≠2:=fun h => hpn (h.symm ▸ H.two)
   omega
 have hap:a+1=p:=by dsimp [a]; omega
 have hpw:=(mem_Icc.mp hp.1).2
 have hLow (x:ℕ) (hx:x ≤ a):x ∈ A:=by
   by_contra h
   have hc':x ∈ C:=mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
   have:=min'_le C x hc'
   change p ≤ x at this
   omega
 have ham:a ≤ w/2:=by
   by_contra! hh
   have hh':=(H.pair hw (x:=w/2-1) (y:=w/2+1) (by omega) (by omega) (Or.inl (by omega))).2
      (hLow _ (by omega)) (hLow _ (by omega))
   omega
 by_cases haeq:a=w/2
 · exact Or.inl (regular (by simpa [haeq] using hLow))
 have ha':a+2 ≤ w/2:=by
   by_contra! h
   exact hpn (show p=w/2 by omega ▸ hmid)
 have hGap:∀ x, a<x → x<w/2 → x ∉ A:=by
   intro x hx hxmid hxA
   let B:=A ∩ Icc (a+1) (w/2-1)
   have hB:B.Nonempty:=⟨x,mem_inter.mpr ⟨hxA,mem_Icc.mpr ⟨by omega,by omega⟩⟩⟩
   let β:=B.min' hB
   obtain ⟨hβA,hβI⟩:=mem_inter.mp (min'_mem B hB)
   have hβbounds:=mem_Icc.mp hβI
   have hβpos:a+2 ≤ β:=by
     by_contra! h
     exact hpn (show p=β by omega ▸ hβA)
   have beforeβ (y:ℕ) (hy:a<y) (hy':y<β):y ∉ A:=by
     intro hyA
     have hb:=min'_le B y (mem_inter.mpr ⟨hyA,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
     change β ≤ y at hb
     omega
   let c:=w-β
   let b:=w-a-1
   have hCA:c ∉ A:=by
     intro h
     have hh:=(H.pair hw (x:=c) (y:=β) (by dsimp [c]; omega) (by omega)
       (Or.inl (by dsimp [c]; omega))).2 h hβA
     dsimp [c] at hh
     omega
   have hMiddle (y:ℕ) (hy:c<y) (hy':y ≤ b):y ∈ A:=by
     have hh:=(H.pair hw (x:=y) (y:=w-y) (by dsimp [b] at hy'; omega) (by omega)
       (Or.inl (by dsimp [b] at hy'; omega))).1
     exact hh.resolve_right (beforeβ _ (by dsimp [b] at hy'; omega) (by dsimp [c] at hy; omega))
   have hAbsent (y:ℕ) (hy:b<y) (hy':y ≤ w):y ∉ A:=by
     intro hyA
     have hh:=(H.pair hw (x:=y) (y:=w-y) (by omega) (by omega) (Or.inl (by omega))).2
       hyA (hLow _ (by dsimp [b] at hy; omega))
     dsimp [b] at hy
     omega
   have hcR:c+l ∈ R A:=mem_R.mpr ⟨c+1,hMiddle _ (by omega) (by dsimp [b,c]; omega),
     l-1,hl1,by dsimp [c]; omega,by omega⟩
   have hcNo:0+c ∉ R A:=by
     intro h
     exact H.no_double_one hc ⟨by dsimp [c]; omega,hCA,by simpa using h,hcR⟩
   have hct:=prefix_card_after_interval (A:=A) (c:=c) (b:=b) (w:=w)
     (by dsimp [b,c]; omega) (by dsimp [b]; omega) hMiddle hAbsent
   have hwt:=even_gap_low_card H.bounded H.zero H.top hlen hw
   have hbound:=no_sum_interval_card hcNo
   have hβlarge:2*a+2 ≤ β:=by dsimp [b,c] at *; omega
   let z:=2*a-1
   have hzA:z ∉ A:=beforeβ _ (by dsimp [z]; omega) (by dsimp [z]; omega)
   have hzR:z ∈ R A:=mem_R.mpr ⟨a,hLow _ le_rfl,a-1,hLow _ (by omega),
     by omega,by dsimp [z]; omega⟩
   have hzNo:z+l ∉ R A:=by
     intro h
     exact H.no_double_one hc ⟨by dsimp [z]; omega,hzA,hzR,h⟩
   have hEq:A ∩ Icc z l = A \ Icc 0 a:=by
     ext y
     simp only [mem_inter,mem_Icc,mem_sdiff,Nat.zero_le,true_and]
     constructor
     · rintro ⟨hy,hyz,hyL⟩
       exact ⟨hy,by dsimp [z] at hyz; omega⟩
     · rintro ⟨hy,hya⟩
       refine ⟨hy,?_,H.bounded y hy⟩
       by_contra! hh
       exact beforeβ y (by omega) (by dsimp [z] at hh; omega) hy
   have hZcard:(A ∩ Icc z l).card=A.card-(a+1):=by
     rw [hEq,card_sdiff_of_subset (show Icc 0 a ⊆ A from fun y hy => hLow y (mem_Icc.mp hy).2),Nat.card_Icc]
     omega
   have hSat:(z+l)/2+1-z ≤ (A ∩ Icc z l).card:=by rw [hZcard]; dsimp [z]; omega
   have hPair:=no_sum_saturated_pair hzNo hSat
     (x:=w) (y:=z+2) (mem_Icc.mpr ⟨by dsimp [z]; omega,by omega⟩)
     (mem_Icc.mpr ⟨by omega,by dsimp [z]; omega⟩) (by omega)
   have hz2A:=hPair.resolve_left (mem_Wset.mp hw).2.1
   exact beforeβ _ (by dsimp [z]; omega) (by dsimp [z]; omega) hz2A
 refine Or.inr ⟨a,by omega,by omega,?_⟩
 ext x
 simp only [mem_union,mem_Icc,Nat.zero_le,true_and,mem_insert,mem_singleton]
 constructor
 · intro hx
   have hxL:=H.bounded x hx
   by_cases hxa:x ≤ a
   · exact Or.inl (Or.inl hxa)
   by_cases hxmid:x<w/2
   · exact False.elim (hGap x (by omega) hxmid hx)
   by_cases hxw:x ≤ w
   · have hbound:x ≤ w-a-1:=by
       by_contra! hh
       have hp':=(H.pair hw (x:=x) (y:=w-x) (by omega) (by omega) (Or.inl (by omega))).2
         hx (hLow _ (by omega))
       omega
     exact Or.inl (Or.inr ⟨by omega,by omega⟩)
   · exact Or.inr (by omega)
 · rintro ((ha | ⟨hm,hn⟩) | (hl' | hl'))
   · exact hLow _ ha
   · by_cases hh:x=w/2
     · rwa [hh]
     · have hp':=(H.pair hw (x:=x) (y:=w-x) (by omega) (by omega) (Or.inl (by omega))).1
       exact hp'.resolve_right (hGap _ (by omega) (by omega))
   · rw [show x=l-1 by omega]; exact hl1
   · rw [show x=l by omega]; exact H.top
end InvEvenCtx
end OMA.FL
namespace OMA.FL
open Finset
def card_Icc_union_of_lt {s:Finset ℕ} {a b:ℕ} (h:∀ x ∈ s, b < x) :
   (Icc a b ∪ s).card = (b + 1 - a) + s.card:=by
 rw [card_union_of_disjoint (disjoint_left.2 fun x hx hs => by
   have:=h x hs; rw [mem_Icc] at hx; omega), Nat.card_Icc]
def add_mem_R {A:Finset ℕ} {a b:ℕ} (ha:a ∈ A) (hb:b ∈ A) (hab:a ≠ b):a + b ∈ R A :=
 mem_R.2 ⟨a, ha, b, hb, hab, rfl⟩
def inv_even_two_tail {A:Finset ℕ} {k:ℕ} (hk:8 ≤ k) (hcard:A.card = k) (hodd:k % 2 = 1)
   (hA:A = Icc 0 ((k - 5) / 2) ∪ Icc (k - 3) ((3 * k - 9) / 2) ∪ {2 * k - 5, 2 * k - 4})
   (hR:(R A).card = 3 * k - 7):A = {0, 1, 2, 6, 7, 8, 9, 13, 14}:=by
 obtain ⟨j, rfl⟩:∃ j, k = 2 * j + 1:=⟨k / 2, by omega⟩
 by_cases hj:j = 4
 · subst hj; rw [hA]; decide
 exfalso
 have hj5:5 ≤ j:=by omega
 have mem:∀ x, x ∈ A ↔ x ≤ j - 2 ∨ (2 * j - 2 ≤ x ∧ x ≤ 3 * j - 3) ∨ x = 4 * j - 3 ∨ x = 4 * j - 2:=by
   intro x; rw [hA]; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
 set T:Finset ℕ:=Icc 1 (2 * j - 5) ∪ (Icc (2 * j - 2) (4 * j - 5) ∪ (Icc (4 * j - 3) (6 * j - 7) ∪
   (Icc (6 * j - 5) (7 * j - 5) ∪ {8 * j - 5}))) with hT
 have hsub:T ⊆ R A:=by
   intro x hx
   simp only [hT, mem_union, mem_Icc, mem_singleton] at hx
   rcases hx with hx | hx | hx | hx | hx
   ·
     by_cases h:x ≤ j - 2
     · have:=add_mem_R ((mem 0).2 (by omega)) ((mem x).2 (by omega)) (by omega); simpa using this
     · have:=add_mem_R ((mem (x - (j - 2))).2 (by omega)) ((mem (j - 2)).2 (by omega)) (by omega)
       rwa [show x - (j - 2) + (j - 2) = x by omega] at this
   ·
     by_cases h:x - (2 * j - 2) ≤ j - 2
     · have:=add_mem_R ((mem (x - (2 * j - 2))).2 (by omega)) ((mem (2 * j - 2)).2 (by omega)) (by omega)
       rwa [show x - (2 * j - 2) + (2 * j - 2) = x by omega] at this
     · have:=add_mem_R ((mem (j - 2)).2 (by omega)) ((mem (x - (j - 2))).2 (by omega)) (by omega)
       rwa [show j - 2 + (x - (j - 2)) = x by omega] at this
   ·
     by_cases h:x - (2 * j - 2) ≤ 3 * j - 3
     · have:=add_mem_R ((mem (2 * j - 2)).2 (by omega)) ((mem (x - (2 * j - 2))).2 (by omega)) (by omega)
       rwa [show 2 * j - 2 + (x - (2 * j - 2)) = x by omega] at this
     · have:=add_mem_R ((mem (x - (3 * j - 3))).2 (by omega)) ((mem (3 * j - 3)).2 (by omega)) (by omega)
       rwa [show x - (3 * j - 3) + (3 * j - 3) = x by omega] at this
   ·
     by_cases h:x - (4 * j - 3) ≤ 3 * j - 3
     · have:=add_mem_R ((mem (x - (4 * j - 3))).2 (by omega)) ((mem (4 * j - 3)).2 (by omega)) (by omega)
       rwa [show x - (4 * j - 3) + (4 * j - 3) = x by omega] at this
     · have:=add_mem_R ((mem (x - (4 * j - 2))).2 (by omega)) ((mem (4 * j - 2)).2 (by omega)) (by omega)
       rwa [show x - (4 * j - 2) + (4 * j - 2) = x by omega] at this
   ·
     have:=add_mem_R ((mem (4 * j - 3)).2 (by omega)) ((mem (4 * j - 2)).2 (by omega)) (by omega)
     rwa [show 4 * j - 3 + (4 * j - 2) = x by omega] at this
 have hcardT:T.card = 7 * j - 8:=by
   rw [hT, card_Icc_union_of_lt, card_Icc_union_of_lt, card_Icc_union_of_lt, card_Icc_union_of_lt,
     card_singleton]
   · omega
   all_goals intro x hx; simp only [mem_union, mem_Icc, mem_singleton] at hx; omega
 have:=card_le_card hsub
 omega
def inv_even_one_tail {A:Finset ℕ} {k α:ℕ} (hk:8 ≤ k) (hcard:A.card = k) (hα:2 ≤ α)
   (hαk:α ≤ k - 5) (hA:A = Icc 0 α ∪ Icc (k - 3) (2 * k - 7 - α) ∪ {2 * k - 5, 2 * k - 4})
   (hR:(R A).card = 3 * k - 7) :
   A = {0, 1, 2, 5, 6, 7, 11, 12} ∨ A = {0, 1, 2, 3, 7, 8, 9, 10, 15, 16} ∨ A = {0, 1, 2, 6, 7, 8, 9, 13, 14}:=by
 by_cases hs:(k = 8 ∧ α = 2) ∨ (k = 10 ∧ α = 3) ∨ (k = 9 ∧ α = 2)
 · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hA] <;> decide
 exfalso
 have mem:∀ x, x ∈ A ↔ x ≤ α ∨ (k - 3 ≤ x ∧ x ≤ 2 * k - 7 - α) ∨ x = 2 * k - 5 ∨ x = 2 * k - 4:=by
   intro x; rw [hA]; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
 have sum:∀ a b x, a ∈ A → b ∈ A → a ≠ b → a + b = x → x ∈ R A:=fun a b x ha hb hab h =>
   h ▸ add_mem_R ha hb hab
 have bA:∀ x, 1 ≤ x → x ≤ 2 * α - 1 → x ∈ R A:=by
   intro x h1 h2
   by_cases h:x ≤ α
   · exact sum 0 x x ((mem 0).2 (by omega)) ((mem x).2 (by omega)) (by omega) (by omega)
   · exact sum (x - α) α x ((mem _).2 (by omega)) ((mem α).2 (by omega)) (by omega) (by omega)
 have bB:∀ x, k - 3 ≤ x → x ≤ 2 * k - 7 → x ∈ R A:=by
   intro x h1 h2
   by_cases h:x - (k - 3) ≤ α
   · exact sum (x - (k - 3)) (k - 3) x ((mem _).2 (by omega)) ((mem _).2 (by omega)) (by omega) (by omega)
   · exact sum α (x - α) x ((mem α).2 (by omega)) ((mem _).2 (by omega)) (by omega) (by omega)
 have bC1:∀ x, 2 * k - 5 ≤ x → x ≤ 4 * k - 15 - 2 * α → x ∈ R A:=by
   intro x h1 h2
   by_cases h:x - (k - 3) ≤ 2 * k - 7 - α
   · exact sum (k - 3) (x - (k - 3)) x ((mem _).2 (by omega)) ((mem _).2 (by omega)) (by omega) (by omega)
   · exact sum (x - (2 * k - 7 - α)) (2 * k - 7 - α) x ((mem _).2 (by omega)) ((mem _).2 (by omega))
       (by omega) (by omega)
 have bC2:∀ x, 2 * k - 5 ≤ x → x ≤ 2 * k - 4 + α → x ∈ R A:=by
   intro x h1 h2
   by_cases h:2 * k - 4 ≤ x
   · exact sum (x - (2 * k - 4)) (2 * k - 4) x ((mem _).2 (by omega)) ((mem _).2 (by omega)) (by omega)
       (by omega)
   · exact sum 0 (2 * k - 5) x ((mem 0).2 (by omega)) ((mem _).2 (by omega)) (by omega) (by omega)
 have bD:∀ x, 3 * k - 8 ≤ x → x ≤ 4 * k - 11 - α → x ∈ R A:=by
   intro x h1 h2
   by_cases h:x ≤ 4 * k - 12 - α
   · exact sum (x - (2 * k - 5)) (2 * k - 5) x ((mem _).2 (by omega)) ((mem _).2 (by omega)) (by omega)
       (by omega)
   · exact sum (x - (2 * k - 4)) (2 * k - 4) x ((mem _).2 (by omega)) ((mem _).2 (by omega)) (by omega)
       (by omega)
 have bP:4 * k - 9 ∈ R A :=
   sum (2 * k - 5) (2 * k - 4) _ ((mem _).2 (by omega)) ((mem _).2 (by omega)) (by omega) (by omega)
 obtain ⟨L, hLsub, hLcard, hLlt⟩:∃ L:Finset ℕ, L ⊆ R A ∧
     L.card = (if k - 3 ≤ 2 * α then 2 * k - 7 else (2 * α - 1) + (k - 3)) ∧ ∀ x ∈ L, x ≤ 2 * k - 7:=by
   by_cases hc:k - 3 ≤ 2 * α
   · refine ⟨Icc 1 (2 * k - 7), fun x hx => ?_, ?_, fun x hx => (mem_Icc.1 hx).2⟩
     · rw [mem_Icc] at hx
       by_cases h:x ≤ 2 * α - 1
       · exact bA x hx.1 h
       · exact bB x (by omega) hx.2
     · rw [if_pos hc, Nat.card_Icc]; omega
   · refine ⟨Icc 1 (2 * α - 1) ∪ Icc (k - 3) (2 * k - 7), fun x hx => ?_, ?_, fun x hx => ?_⟩
     · rcases mem_union.1 hx with hx | hx <;> rw [mem_Icc] at hx
       · exact bA x hx.1 hx.2
       · exact bB x hx.1 hx.2
     · rw [if_neg hc, card_Icc_union_of_lt (fun x hx => by rw [mem_Icc] at hx; omega), Nat.card_Icc]; omega
     · rcases mem_union.1 hx with hx | hx <;> rw [mem_Icc] at hx <;> omega
 obtain ⟨U, hUsub, hUcard, hUgt⟩:∃ U:Finset ℕ, U ⊆ R A ∧
     U.card = (if 2 * α + 6 ≤ k ∨ α = k - 5 then 2 * k - 5 - α
       else (max (4 * k - 15 - 2 * α) (2 * k - 4 + α) + 6 - 2 * k) + (k - 2 - α)) ∧
     ∀ x ∈ U, 2 * k - 5 ≤ x ∧ x ≤ 4 * k - 11 - α:=by
   by_cases hc:2 * α + 6 ≤ k ∨ α = k - 5
   · refine ⟨Icc (2 * k - 5) (4 * k - 11 - α), fun x hx => ?_, ?_, fun x hx => mem_Icc.1 hx⟩
     · rw [mem_Icc] at hx
       by_cases h1:x ≤ 4 * k - 15 - 2 * α
       · exact bC1 x hx.1 h1
       by_cases h2:x ≤ 2 * k - 4 + α
       · exact bC2 x hx.1 h2
       · exact bD x (by omega) hx.2
     · rw [if_pos hc, Nat.card_Icc]; omega
   · refine ⟨Icc (2 * k - 5) (max (4 * k - 15 - 2 * α) (2 * k - 4 + α)) ∪ Icc (3 * k - 8) (4 * k - 11 - α),
       fun x hx => ?_, ?_, fun x hx => ?_⟩
     · rcases mem_union.1 hx with hx | hx <;> rw [mem_Icc] at hx
       · by_cases h1:x ≤ 4 * k - 15 - 2 * α
         · exact bC1 x hx.1 h1
         · exact bC2 x hx.1 (by omega)
       · exact bD x hx.1 hx.2
     · rw [if_neg hc, card_Icc_union_of_lt (fun x hx => by rw [mem_Icc] at hx; omega)]
       simp only [Nat.card_Icc]; omega
     · rcases mem_union.1 hx with hx | hx <;> rw [mem_Icc] at hx <;> omega
 have hdisj1:Disjoint L U:=disjoint_left.2 fun x hL hU => by have:=hLlt x hL; have:=hUgt x hU; omega
 have hdisj2:Disjoint (L ∪ U) {4 * k - 9}:=disjoint_left.2 fun x hx hP => by
   rw [mem_singleton] at hP; subst hP
   rcases mem_union.1 hx with h | h
   · have:=hLlt _ h; omega
   · have:=hUgt _ h; omega
 have hsub:L ∪ U ∪ {4 * k - 9} ⊆ R A :=
   union_subset (union_subset hLsub hUsub) (singleton_subset_iff.2 bP)
 have hc:=card_le_card hsub
 rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hLcard, hUcard, card_singleton] at hc
 rcases le_total (4 * k - 15 - 2 * α) (2 * k - 4 + α) with hm | hm
 · rw [max_eq_right hm] at hc
   by_cases c1:k - 3 ≤ 2 * α <;> by_cases c2:2 * α + 6 ≤ k ∨ α = k - 5 <;>
     simp only [c1, c2, if_true, if_false] at hc <;> omega
 · rw [max_eq_left hm] at hc
   by_cases c1:k - 3 ≤ 2 * α <;> by_cases c2:2 * α + 6 ≤ k ∨ α = k - 5 <;>
     simp only [c1, c2, if_true, if_false] at hc <;> omega
end OMA.FL
namespace OMA.FL
open Finset B2
def inv_even_low {A:Finset ℕ} {l:ℕ} (H:InvEvenCtx A l) :
   (∃ a, 2 ≤ a ∧ a+3 ≤ A.card ∧ A=Icc 0 a ∪ Icc (a+A.card-2) l) ∨
   A={0,1,2,5,6,7,11,12} ∨ A={0,1,2,6,7,8,9,13,14} ∨ A={0,1,2,3,7,8,9,10,15,16}:=by
 have hge:=H.gap_card ∅ (by simp)
 simp only [card_empty,add_zero] at hge
 have hle:=H.gap_card_le
 by_cases hc:(Wset A l).card=1
 · obtain ⟨w,hw⟩:=card_pos.mp (by omega:0 < (Wset A l).card)
   rcases H.one_gap_shape hw hc with hr | ⟨a,ha,hak,hA⟩
   · exact Or.inl hr
   · rcases inv_even_one_tail H.big rfl ha hak hA H.eqR with h | h | h
     · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr (Or.inr h))
     · exact Or.inr (Or.inr (Or.inl h))
 · obtain ⟨u,v,hu,hv,hn⟩:=one_lt_card_iff.mp (by omega:1 < (Wset A l).card)
   have h:=if h:u<v then H.two_gaps_shape hu hv h else H.two_gaps_shape hv hu (by omega)
   exact Or.inr (Or.inr (Or.inl (inv_even_two_tail H.big rfl h.2 h.1 H.eqR)))
private def inv_reflect_card (A:Finset ℕ) (l:ℕ) (hA:∀ a ∈ A, a ≤ l) :
   (A.image (l-·)).card = A.card:=by
 apply card_image_of_injOn
 intro x hx y hy he
 have hxl:=hA x hx
 have hyl:=hA y hy
 dsimp only at he
 omega
private def inv_reflect_interval {l u v:ℕ} (huv:u ≤ v) (hv:v ≤ l) :
   (Icc u v).image (l-·) = Icc (l-v) (l-u):=by
 ext x
 simp only [mem_image,mem_Icc]
 constructor
 · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
   omega
 · intro hx
   exact ⟨l-x,⟨by omega,by omega⟩,by omega⟩
namespace S2
open OMA.FL
def inv_t7b:InvT7b:=by
 intro A hq h0 ⟨h2,h1,hTop,_,hbound,_⟩ hR
 let l:=2*A.card-4
 let B:=A.image (l-·)
 have hl:l+4=2*A.card:=by dsimp [l]; omega
 have hbnd:∀ a ∈ A,a ≤ l:=hbound
 have hTop':l ∈ A:=hTop
 have hBc:B.card=A.card:=inv_reflect_card A l hbnd
 have hBack:B.image (l-·) = A:=by
   dsimp [B]
   rw [image_image]
   ext x
   simp only [mem_image,Function.comp_apply]
   constructor
   · rintro ⟨a,ha,rfl⟩
     rwa [show l-(l-a)=a by have:=hbnd a ha; omega]
   · intro hx
     exact ⟨x,hx,by have:=hbnd x hx; omega⟩
 have hB:InvEvenCtx B l:=by
   refine ⟨by omega,by omega,?_,?_,?_,?_,?_,?_⟩
   · exact mem_image.mpr ⟨l,hTop',by omega⟩
   · exact mem_image.mpr ⟨2*A.card-5,h1,by omega⟩
   · exact mem_image.mpr ⟨2*A.card-6,h2,by omega⟩
   · exact mem_image.mpr ⟨0,h0,by omega⟩
   · intro x hx
     obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
     exact Nat.sub_le ..
   · rw [show R B = R (A.image (l-·)) by rfl, card_R_reflect A l hbnd,hBc,hR]
 rcases inv_even_low hB with ⟨a,ha,hak,he⟩ | h | h | h
 · left
   let b:=A.card-2-a
   refine ⟨b,by omega,by omega,?_⟩
   have hs:(Icc 0 a).image (l-·) = Icc (l-a) l:=by
     simpa using inv_reflect_interval (l:=l) (u:=0) (v:=a) (by omega) (by omega)
   have ht:(Icc (a+B.card-2) l).image (l-·) = range (b+1):=by
     rw [inv_reflect_interval (by omega) le_rfl]
     ext x
     simp only [mem_Icc,mem_range]
     omega
   rw [he,image_union,hs,ht,union_comm] at hBack
   calc
     A = range (b+1) ∪ Icc (l-a) l:=hBack.symm
     _ = _:=by rw [show l-a=b+A.card-2 by omega]
 · right
   have hcard:A.card=8:=by
     rw [← hBc,h]
     decide
   have hL:l=12:=by omega
   rw [h,hL] at hBack
   rw [← hBack]
   decide
 · right
   have hcard:A.card=9:=by
     rw [← hBc,h]
     decide
   have hL:l=14:=by omega
   rw [h,hL] at hBack
   rw [← hBack]
   decide
 · right
   have hcard:A.card=10:=by
     rw [← hBc,h]
     decide
   have hL:l=16:=by omega
   rw [h,hL] at hBack
   rw [← hBack]
   decide
end S2
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
def dvd_gcd_of_shift {A:Finset ℕ} {a₁ d:ℕ} (hS:∀ x ∈ A.erase 0, a₁ ≤ x)
   (hd:∀ x ∈ A.erase 0, d ∣ x - a₁) (h1:d ∣ a₁):d ∣ A.gcd id:=by
 apply Finset.dvd_gcd
 intro x hx
 by_cases hx0:x = 0
 · simp [hx0]
 · have hxe:x ∈ A.erase 0:=mem_erase.2 ⟨hx0, hx⟩
   have:=(Nat.dvd_add_right h1).2 (hd x hxe)
   rwa [Nat.add_sub_cancel' (hS x hxe)] at this
def p12:P12:=by
 classical
 intro hG A l a₁ a₂ hk ⟨h0, hl, hle, hgcd⟩ ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩
 have hSa:∀ x ∈ A.erase 0, a₁ ≤ x :=
   fun x hx => hmin1 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
 have hl0:l ≠ 0:=by intro h; have:=hle a₁ ha1; omega
 have ha1l:a₁ ≤ l:=hle a₁ ha1
 refine ⟨fun hlarge hsmall => ?_, fun hdiv => ?_⟩
 ·
   set As:=A.image (l - ·) with hAs
   have hinj:Set.InjOn (l - ·) ↑A:=by
     intro x hx y hy h; have:=hle x hx; have:=hle y hy; simp only at h; omega
   have hcard:As.card = A.card:=card_image_of_injOn hinj
   have hR:=card_R_reflect A l hle
   have hgs:As.gcd id = 1:=by
     apply Nat.dvd_one.1
     rw [← hgcd]
     apply Finset.dvd_gcd
     intro a ha
     have h1:As.gcd id ∣ l - 0:=gcd_dvd (mem_image.2 ⟨0, h0, rfl⟩)
     have h2:As.gcd id ∣ l - a:=gcd_dvd (mem_image.2 ⟨a, ha, rfl⟩)
     have:=Nat.dvd_sub h1 h2
     rwa [Nat.sub_zero, Nat.sub_sub_self (hle a ha)] at this
   have hsec:∀ b ∈ As, b ≠ l → b + 4 < 2 * As.card:=by
     intro b hb hbl
     obtain ⟨a, ha, rfl⟩:=mem_image.1 hb
     have ha0:a ≠ 0:=by intro h; apply hbl; simp [h]
     have:=hmin1 a ha ha0; rw [hcard]; omega
   have:=hG As l (by omega) ⟨mem_image.2 ⟨l, hl, by simp⟩, mem_image.2 ⟨0, h0, by simp⟩,
     fun b hb => by obtain ⟨a, -, rfl⟩:=mem_image.1 hb; omega, hgs⟩ (by omega) hsec
   rw [hcard, hR] at this; exact this
 · rcases hdiv with hdiv | hdiv
   ·
     set d:=((A.erase 0).image (· - a₁)).gcd id with hd
     have hdx:∀ x ∈ A.erase 0, d ∣ x - a₁:=fun x hx => gcd_dvd (mem_image.2 ⟨x, hx, rfl⟩)
     set X:=(A.erase 0).erase a₁ with hX
     set Y:=X.erase l with hY
     have hXmem:∀ x ∈ X, a₂ ≤ x:=fun x hx =>
       hmin2 x (mem_of_mem_erase (mem_of_mem_erase hx)) (ne_of_mem_erase (mem_of_mem_erase hx))
         (ne_of_mem_erase hx)
     have hdisj1:Disjoint (A.erase 0) (X.image (a₁ + ·)):=by
       rw [disjoint_left]
       intro a ha hax
       obtain ⟨x, hx, rfl⟩:=mem_image.1 hax
       have hxe:x ∈ A.erase 0:=mem_of_mem_erase hx
       have hdvd1:=hdx _ ha
       have hdvd2:=hdx _ hxe
       rw [Nat.add_sub_cancel_left] at hdvd1
       have hd1:d ∣ a₁:=by
         have:=Nat.dvd_sub hdvd1 hdvd2
         rwa [Nat.sub_sub_self (hSa x hxe)] at this
       have:=dvd_gcd_of_shift hSa hdx hd1
       rw [hgcd] at this
       have:d = 1:=Nat.dvd_one.1 this
       omega
     have hdisj2:Disjoint (A.erase 0 ∪ X.image (a₁ + ·)) (Y.image (l + ·)):=by
       rw [disjoint_left]
       intro a ha hay
       obtain ⟨y, hy, rfl⟩:=mem_image.1 hay
       have hyX:=mem_of_mem_erase hy
       have:=hXmem y hyX
       rcases mem_union.1 ha with h | h
       · have:=hle _ (mem_of_mem_erase h); omega
       · obtain ⟨x, hx, hxe⟩:=mem_image.1 h
         have:=hle x (mem_of_mem_erase (mem_of_mem_erase hx))
         have hyl:=ne_of_mem_erase hy
         have:=hle y (mem_of_mem_erase (mem_of_mem_erase hyX))
         omega
     have hsub:(A.erase 0 ∪ X.image (a₁ + ·)) ∪ Y.image (l + ·) ⊆ R A:=by
       intro s hs
       rcases mem_union.1 hs with h | h
       · rcases mem_union.1 h with h | h
         · exact mem_R.2 ⟨0, h0, s, mem_of_mem_erase h, (ne_of_mem_erase h).symm, by omega⟩
         · obtain ⟨x, hx, rfl⟩:=mem_image.1 h
           exact mem_R.2 ⟨a₁, ha1, x, mem_of_mem_erase (mem_of_mem_erase hx),
             (ne_of_mem_erase hx).symm, rfl⟩
       · obtain ⟨y, hy, rfl⟩:=mem_image.1 h
         exact mem_R.2 ⟨l, hl, y, mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hy)),
           (ne_of_mem_erase hy).symm, rfl⟩
     have h1:=card_le_card hsub
     rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
       card_image_of_injective _ (add_right_injective a₁),
       card_image_of_injective _ (add_right_injective l)] at h1
     have hla2:=hle a₂ ha2
     have hlX:l ∈ X:=mem_erase.2 ⟨by omega, mem_erase.2 ⟨hl0, hl⟩⟩
     have hcX:X.card = A.card - 2:=by
       rw [hX, card_erase_of_mem (mem_erase.2 ⟨by omega, ha1⟩), card_erase_of_mem h0]; omega
     rw [hY, card_erase_of_mem hlX, hcX, card_erase_of_mem h0] at h1
     omega
   ·
     set d:=(A.erase l).gcd id with hd
     have hdisj:Disjoint (R (A.erase l)) ((A.erase l).image (l + ·)):=by
       rw [disjoint_left]
       intro s hs hsl
       obtain ⟨u, hu, v, hv, -, rfl⟩:=mem_R.1 hs
       obtain ⟨y, hy, hyl⟩:=mem_image.1 hsl
       have hdl:d ∣ l:=by
         have h1:d ∣ u + v:=dvd_add (gcd_dvd hu) (gcd_dvd hv)
         have h2:d ∣ y:=gcd_dvd hy
         rw [← hyl] at h1
         exact (Nat.dvd_add_left h2).1 h1
       have:d ∣ A.gcd id:=by
         apply Finset.dvd_gcd
         intro a ha
         by_cases hal:a = l
         · rw [hal]; exact hdl
         · exact gcd_dvd (mem_erase.2 ⟨hal, ha⟩)
       rw [hgcd] at this; have:=Nat.dvd_one.1 this; omega
     have hsub:R (A.erase l) ∪ (A.erase l).image (l + ·) ⊆ R A:=by
       intro s hs
       rcases mem_union.1 hs with h | h
       · exact R_mono (erase_subset l A) h
       · obtain ⟨y, hy, rfl⟩:=mem_image.1 h
         exact mem_R.2 ⟨l, hl, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm, rfl⟩
     have h1:=card_le_card hsub
     rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective l),
       card_erase_of_mem hl] at h1
     have h2:=card_R_ge (A.erase l) (by rw [card_erase_of_mem hl]; omega)
     rw [card_erase_of_mem hl] at h2
     omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL OMA.S_arxiv_2402_01471
def case3c :
 ∀ (A:Finset ℕ) (l:ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
   2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
   (∀ (B:Finset ℕ) (m:ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B →
     (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) →
   (∀ (A:Finset ℕ) (l:ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
     (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) →
   (∀ (A:Finset ℕ) (l:ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
     2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
     3 * A.card - 7 ≤ (restrictedSumset A).card) →
   (∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
     A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨
       (A.card = 7 ∧ ∃ p q:ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
         A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) →
   (∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
     (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 →
     3 * A.card - 7 ≤ (restrictedSumset A).card ∧
     ((restrictedSumset A).card = 3 * A.card - 7 →
       (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪
         (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
       (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪
         (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) →
   ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) →
   ¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) →
   (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card + z ≤ l + 8) →
   ¬ (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 * A.card + y ≤ z + 8) →
   3 * A.card - 7 ≤ (restrictedSumset A).card:=by
 intro A l hk h0 hl hle hg hlarge hsec hBF hcrit hG hBC hF np1 nq2 hq3 hrgn
 haveI:Fact CritS:=⟨hcrit⟩
 have hF':F:=fun B m h3 hN hLD => hF B m h3 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 hLD.1 hLD.2
 have hG':G:=fun B m h7 hN h2 hs => hG B m h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2 hs
 have hBC':BC:=fun B m h3 h9 hN h2 => hBC B m h3 h9 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2
 have hFact:FactA:=factA hF' hG' p12 p6_30
 have hBF':BF A.card:=fun B m h3 hlt h7 hN h2 =>
   hBF B m h3 hlt h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2
 rcases case_ctx6 hG' p12 hk ⟨h0,hl,hle,hg⟩ hlarge hsec hBF' np1 nq2 with
     hdone | ⟨a,b,hctx⟩
 · exact hdone
 have hC2:Claim2:=claim2 hG' p12 hFact p6_30
   (p10 (p4 hF') (p2_1 inv_t2) (p7 inv_t7a inv_t7b) p6)
 rcases hC2 A l a b _ _ hctx with hdone | hnf
 · exact hdone
 have h12:=hctx.1.2.2.2.2.1
 obtain ⟨z,hz,hzl,hz8⟩:=hnf.2.2.2.2.1
 exact (hrgn ⟨a,h12.2.2.1,b,h12.2.2.2.1,z,hz,h12.1,h12.2.1,hzl,hz8⟩).elim
end OMA.FL.S2
theorem sub_H1:OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1.H1:=OMA.FL.S2.case3c
end
section
namespace OMA.S_arxiv_2402_01471
end OMA.S_arxiv_2402_01471
namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def P16:Prop :=
 ∀ (A:Finset ℕ) (l:ℕ), 7 ≤ A.card → Normal A l → LD A l →
   A.filter (· ≤ 5) = {0, 1, 3, 5} → ¬ (A.filter (· ≤ 8) = {0, 1, 3, 5, 6, 8}) →
   3 * A.card - 5 ≤ (R A).card
end OMA.FL.S2
namespace OMA.FL
open Finset
def card_subset_card {A:Finset ℕ} {x y:ℕ} (h:x ≤ y) :
   (A.filter (· < x)).card ≤ (A.filter (· ≤ y)).card :=
 card_le_card (fun _ hm => mem_filter.mpr
   ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.le.trans h⟩)
def DensePrefix (A:Finset ℕ):Prop :=
 ∀ i, 1 ≤ i → i + 1 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card
def densePrefix_erase {A:Finset ℕ} {l:ℕ} (hl:l ∈ A)
   (hlarge:2 * A.card ≤ l + 2) (hd:LocallyDense A) :
   DensePrefix (A.erase l):=by
 intro i hi hic
 rw [card_erase_of_mem hl] at hic
 have hcount:=hd i hi (by omega)
 have heq:(A.erase l).filter (· < 2 * i) = A.filter (· < 2 * i):=by
   ext x
   simp only [mem_filter, mem_erase]
   constructor
   · rintro ⟨⟨_, ha⟩, hx⟩
     exact ⟨ha, hx⟩
   · rintro ⟨ha, hx⟩
     exact ⟨⟨by omega, ha⟩, hx⟩
 rwa [heq]
def missing_even {A:Finset ℕ} (hd:DensePrefix A) {b:ℕ} (hb:b ∉ R A)
   (htop:b + 2 ≤ 2 * A.card):b % 2 = 0:=by
 by_contra hodd
 have hc:=hd (b / 2 + 1) (by omega) (by omega)
 have heq:A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b):=by
   have he:2 * (b / 2 + 1) = b + 1:=by omega
   simp only [he, Nat.lt_succ_iff]
 rw [heq] at hc
 have hupper:=card_le_half_of_missing hb
 omega
def missing_card_eq {A:Finset ℕ} (hd:DensePrefix A) {b:ℕ}
   (hb:b ∉ R A) (hpos:0 < b) (htop:b + 2 ≤ 2 * A.card) :
   (A.filter (· ≤ b)).card = b / 2 + 1:=by
 have hEven:=missing_even hd hb htop
 have hcount:=hd (b / 2) (by omega) (by omega)
 have hle:2 * (b / 2) ≤ b:=by omega
 exact le_antisymm (card_le_half_of_missing hb)
   (hcount.trans (card_subset_card (A:=A) hle))
def missing_fold_image {A:Finset ℕ} (hd:DensePrefix A) {b:ℕ}
   (hb:b ∉ R A) (hpos:0 < b) (htop:b + 2 ≤ 2 * A.card) :
   (A.filter (· ≤ b)).image (foldAt b) = range (b / 2 + 1):=by
 apply eq_of_subset_of_card_le
 · intro x hx
   obtain ⟨y, hy, rfl⟩:=mem_image.mp hx
   exact mem_range.mpr (by have:=foldAt_le_half (mem_filter.mp hy).2; omega)
 · rw [card_range, card_image_of_injOn (foldAt_injOn (A:=A) hb),
     missing_card_eq hd hb hpos htop]
def missing_pair_hit {A:Finset ℕ} (hd:DensePrefix A) {b x:ℕ}
   (hb:b ∉ R A) (hpos:0 < b) (htop:b + 2 ≤ 2 * A.card)
   (hx:x ≤ b):x ∈ A ∨ b - x ∈ A:=by
 have hm:foldAt b x ∈ range (b / 2 + 1) :=
   mem_range.mpr (by have:=foldAt_le_half hx; omega)
 rw [← missing_fold_image hd hb hpos htop] at hm
 obtain ⟨y, hy, heq⟩:=mem_image.mp hm
 have hya:=mem_filter.mp hy
 rcases foldAt_eq_or_sum hx hya.2 heq.symm with h | h
 · exact Or.inl (h ▸ hya.1)
 · have:b - x = y:=by omega
   exact Or.inr (this ▸ hya.1)
def missing_pair_iff {A:Finset ℕ} (hd:DensePrefix A) {b x:ℕ}
   (hb:b ∉ R A) (hpos:0 < b) (htop:b + 2 ≤ 2 * A.card)
   (hx:x ≤ b) (hne:2 * x ≠ b):x ∈ A ↔ b - x ∉ A:=by
 constructor
 · intro hxa hba
   apply hb
   exact mem_R.mpr ⟨x, hxa, b - x, hba, by omega, by omega⟩
 · intro h
   exact (missing_pair_hit hd hb hpos htop hx).resolve_right h
def missing_half_mem {A:Finset ℕ} (hd:DensePrefix A) {b:ℕ}
   (hb:b ∉ R A) (hpos:0 < b) (htop:b + 2 ≤ 2 * A.card) :
   b / 2 ∈ A:=by
 have he:=missing_even hd hb htop
 have hh:b - b / 2 = b / 2:=by omega
 simpa [hh] using missing_pair_hit hd hb hpos htop (x:=b / 2) (by omega)
def missing_succ_mem {A:Finset ℕ} (hd:DensePrefix A) {b:ℕ}
   (hb:b ∉ R A) (hpos:0 < b) (htop:b + 4 ≤ 2 * A.card) :
   b + 1 ∈ A:=by
 by_contra h
 have he:=missing_even hd hb (by omega)
 have hcount:=hd (b / 2 + 1) (by omega) (by omega)
 have heq:A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b):=by
   ext x
   simp only [mem_filter]
   by_cases hh:x = b + 1
   · subst x
     simp [h]
   · exact and_congr_right (fun _ => by omega)
 rw [heq, missing_card_eq hd hb hpos (by omega)] at hcount
 omega
def missing_gap {A:Finset ℕ} (hd:DensePrefix A) {b c:ℕ}
   (hb:b ∉ R A) (hc:c ∉ R A) (hb0:0 < b)
   (hbc:b < c) (htop:c + 2 ≤ 2 * A.card) :
   2 * b + 2 ≤ c:=by
 have hbe:=missing_even hd hb (by omega)
 have hce:=missing_even hd hc htop
 by_contra hh
 have hmid:c / 2 ≤ b:=by omega
 have hcm:=missing_half_mem hd hc (by omega) htop
 let holes:=(range (b + 1)).filter (· ∉ A)
 have hholes:holes.card = b / 2:=by
   have hsplit:=card_filter_add_card_filter_not (s:=range (b + 1)) (p:=(· ∈ A))
   have heq:(range (b + 1)).filter (· ∈ A) = A.filter (· ≤ b):=by
     ext x
     simp only [mem_filter, mem_range, Nat.lt_succ_iff]
     exact and_comm
   rw [heq, missing_card_eq hd hb hb0 (by omega), card_range] at hsplit
   change b / 2 + 1 + holes.card = b + 1 at hsplit
   omega
 let right:=(A.filter (· ≤ c)).filter (c - b ≤ ·)
 have himage:(insert (c / 2) holes).image (c - ·) = right:=by
   ext x
   simp only [mem_image, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff, holes, right]
   constructor
   · rintro ⟨y, hy | ⟨hy, hyn⟩, rfl⟩
     · subst y
       have heq:c - c / 2 = c / 2:=by omega
       change (c - c / 2 ∈ A ∧ c - c / 2 ≤ c) ∧ c - b ≤ c - c / 2
       rw [heq]
       exact ⟨⟨hcm, by omega⟩, by omega⟩
     · have hneq:2 * (c - y) ≠ c:=by
         intro he
         exact hyn (show y ∈ A from (show y = c / 2 by omega) ▸ hcm)
       have hmem:=(missing_pair_iff hd hc (by omega) htop (x:=c - y)
         (by omega) hneq).mpr (by simpa [Nat.sub_sub_self (show y ≤ c by omega)] using hyn)
       change (c - y ∈ A ∧ c - y ≤ c) ∧ c - b ≤ c - y
       exact ⟨⟨hmem, by omega⟩, by omega⟩
   · rintro ⟨⟨hx, hxc⟩, hxlow⟩
     refine ⟨c - x, ?_, Nat.sub_sub_self hxc⟩
     by_cases h:2 * x = c
     · exact Or.inl (by omega)
     · exact Or.inr ⟨by omega, (missing_pair_iff hd hc (by omega) htop hxc h).mp hx⟩
 have hinj:Set.InjOn (c - ·) (↑(insert (c / 2) holes):Set ℕ):=by
   intro x hx y hy he
   change c - x = c - y at he
   change x ∈ insert (c / 2) holes at hx
   change y ∈ insert (c / 2) holes at hy
   simp only [mem_insert, holes, mem_filter, mem_range] at hx hy
   rcases hx with rfl | ⟨hx, _⟩ <;> rcases hy with rfl | ⟨hy, _⟩ <;> omega
 have hright:right.card = b / 2 + 1:=by
   rw [← himage, card_image_of_injOn hinj, card_insert_of_notMem, hholes]
   simp [holes, hcm]
 have hsplit:=card_filter_add_card_filter_not (s:=A.filter (· ≤ c)) (p:=(c - b ≤ ·))
 have hleft:(A.filter (· ≤ c)).filter (fun x => ¬ c - b ≤ x) =
     A.filter (· < c - b):=by
   ext x
   simp only [mem_filter, not_le]
   constructor
   · rintro ⟨⟨hx, _⟩, hxl⟩
     exact ⟨hx, hxl⟩
   · rintro ⟨hx, hxl⟩
     exact ⟨⟨hx, by omega⟩, hxl⟩
 rw [hleft, missing_card_eq hd hc (by omega) htop] at hsplit
 change right.card + (A.filter (· < c - b)).card = c / 2 + 1 at hsplit
 rw [hright] at hsplit
 have hstrict:=hd ((c - b) / 2) (by omega) (by omega)
 have he:2 * ((c - b) / 2) = c - b:=by omega
 rw [he] at hstrict
 omega
end OMA.FL
namespace OMA.FL.S2
open Finset
def local_dense_of_LD {A:Finset ℕ} {l:ℕ} (hA:Normal A l) (hd:LD A l) :
   LocallyDense A:=by
 intro i hi hk
 let j:Fin A.card:=⟨i,by omega⟩
 have ha:=entry_mem A j
 have hc:=card_below_entry A j
 have hcu:=card_above_entry A j
 have hnon0:entry A j≠0:=by
   intro he
   simp [he,j] at hc
   omega
 have hnmax:entry A j≠l:=by
   intro he
   have hnone:A.filter (l<·)=∅:=by
     ext x
     simp only [mem_filter,notMem_empty,iff_false]
     intro ⟨hx,hx'⟩
     exact (not_lt_of_ge (hA.2.2.1 x hx)) hx'
   rw [he,hnone,card_empty] at hcu
   dsimp [j] at hcu
   omega
 have hh:=hd.1 (entry A j) ha hnon0 hnmax
 rw [hc] at hh
 dsimp [j] at hh hc
 have hsub:insert (entry A j) (A.filter (· < entry A j)) ⊆ A.filter (·<2*i):=by
   intro x hx
   rcases mem_insert.mp hx with rfl | hx
   · exact mem_filter.mpr ⟨ha,hh⟩
   · obtain ⟨hx,hx'⟩:=mem_filter.mp hx
     exact mem_filter.mpr ⟨hx,hx'.trans hh⟩
 have hcard:=card_le_card hsub
 rwa [card_insert_of_notMem (by simp),hc] at hcard
def dense_data {A:Finset ℕ} {l:ℕ} (hk:3≤A.card) (hA:Normal A l) (hd:LD A l) :
   DensePrefix (A.erase l) ∧ 0∈A.erase l ∧ 2*(A.erase l).card≤l ∧
     (∀ x∈A.erase l, x<2*(A.erase l).card-2):=by
 have hden:=densePrefix_erase hA.2.1 hd.2 (local_dense_of_LD hA hd)
 have hc:=card_erase_of_mem hA.2.1
 have hpos:2≤(A.erase l).card:=by omega
 refine ⟨hden,mem_erase.mpr ⟨by have:=hd.2; omega,hA.1⟩,by have:=hd.2; omega,?_⟩
 intro x hx
 have hcnt:=hden ((A.erase l).card-1) (by omega) (by omega)
 have he:(A.erase l).filter (· < 2*((A.erase l).card-1))=A.erase l :=
   eq_of_subset_of_card_le (filter_subset _ _) (by omega)
 have hh:=(mem_filter.mp (show x∈(A.erase l).filter (· < 2*((A.erase l).card-1)) by rwa [he])).2
 omega
end OMA.FL.S2
namespace OMA.FL
open Finset
def middle (A:Finset ℕ) (b c:ℕ):Finset ℕ :=
 A.filter (fun x => b < x ∧ x + b < c)
def foldAt_middle_image {A:Finset ℕ} {b c:ℕ}
   (hd:DensePrefix A) (hb:b ∉ R A) (hc:c ∉ R A)
   (hb0:0 < b) (hbtop:b + 2 ≤ 2 * A.card)
   (hbc:2 * b + 2 ≤ c) (hctop:c + 2 ≤ 2 * A.card + b) :
   (middle A b c).image (foldAt c) = Icc (b + 1) (c / 2):=by
 have hbe:=missing_even hd hb hbtop
 have hcardb:=missing_card_eq hd hb hb0 hbtop
 have hsub:(middle A b c).image (foldAt c) ⊆ Icc (b + 1) (c / 2):=by
   intro y hy
   obtain ⟨x, hx, rfl⟩:=mem_image.mp hy
   obtain ⟨_, hx₁, hx₂⟩:=mem_filter.mp hx
   exact mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
     foldAt_le_half (by omega)⟩
 have hinj:Set.InjOn (foldAt c) (↑(middle A b c):Set ℕ):=by
   apply (foldAt_injOn hc).mono
   intro x hx
   obtain ⟨hxa, _, hx₂⟩:=mem_filter.mp (show x ∈ middle A b c from hx)
   exact mem_filter.mpr ⟨hxa, by omega⟩
 have hs:=card_filter_add_card_filter_not (s:=A.filter (fun x => x < c - b))
   (p:=(· ≤ b))
 have hleft:(A.filter (fun x => x < c - b)).filter (· ≤ b) = A.filter (· ≤ b):=by
   ext x
   simp only [mem_filter]
   constructor
   · rintro ⟨⟨hx, _⟩, hxb⟩
     exact ⟨hx, hxb⟩
   · rintro ⟨hx, hxb⟩
     exact ⟨⟨hx, by omega⟩, hxb⟩
 have hright:(A.filter (fun x => x < c - b)).filter (fun x => ¬ x ≤ b) =
     middle A b c:=by
   ext x
   simp only [middle, mem_filter, not_le]
   constructor
   · rintro ⟨⟨hx, hxc⟩, hxb⟩
     exact ⟨hx,hxb,by omega⟩
   · rintro ⟨hx,hxb,hxc⟩
     exact ⟨⟨hx,by omega⟩,hxb⟩
 rw [hleft, hright, hcardb] at hs
 have hdensity:=hd ((c - b) / 2) (by omega) (by omega)
 have hbound:(A.filter (fun x => x < 2 * ((c - b) / 2))).card ≤
     (A.filter (fun x => x < c - b)).card:=by
   apply card_le_card
   intro x hx
   exact mem_filter.mpr ⟨(mem_filter.mp hx).1, by have:=(mem_filter.mp hx).2; omega⟩
 apply eq_of_subset_of_card_le hsub
 rw [Nat.card_Icc, card_image_of_injOn hinj]
 omega
def missing_middle_pair_hit {A:Finset ℕ} {b c x:ℕ}
   (hd:DensePrefix A) (hb:b ∉ R A) (hc:c ∉ R A)
   (hb0:0 < b) (hbtop:b + 2 ≤ 2 * A.card)
   (hbc:2 * b + 2 ≤ c) (hctop:c + 2 ≤ 2 * A.card + b)
   (hx₁:b < x) (hx₂:x + b < c):x ∈ A ∨ c - x ∈ A:=by
 have hmem:foldAt c x ∈ Icc (b + 1) (c / 2) :=
   mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
     foldAt_le_half (by omega)⟩
 rw [← foldAt_middle_image hd hb hc hb0 hbtop hbc hctop] at hmem
 obtain ⟨y, hy, he⟩:=mem_image.mp hmem
 obtain ⟨hya, _, hyc⟩:=mem_filter.mp hy
 rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with h | h
 · exact Or.inl (h ▸ hya)
 · have:c - x = y:=by omega
   exact Or.inr (this ▸ hya)
def missing_middle_pair_iff {A:Finset ℕ} {b c x:ℕ}
   (hd:DensePrefix A) (hb:b ∉ R A) (hc:c ∉ R A)
   (hb0:0 < b) (hbtop:b + 2 ≤ 2 * A.card)
   (hbc:2 * b + 2 ≤ c) (hctop:c + 2 ≤ 2 * A.card + b)
   (hx₁:b < x) (hx₂:x + b < c) (hne:2 * x ≠ c) :
   x ∈ A ↔ c - x ∉ A:=by
 constructor
 · intro hx hc'
   exact hc (mem_R.mpr ⟨x,hx,c-x,hc',by omega,by omega⟩)
 · intro h
   exact (missing_middle_pair_hit hd hb hc hb0 hbtop hbc hctop hx₁ hx₂).resolve_right h
end OMA.FL
namespace OMA.FL
open Finset
def R_insert_eq (A:Finset ℕ) (l:ℕ) (hl:l ∉ A) :
   R (insert l A) = R A ∪ A.image (l + ·):=by
 ext s
 constructor
 · rintro hs
   obtain ⟨a,ha,b,hb,hab,rfl⟩:=mem_R.mp hs
   rcases mem_insert.mp ha with h | ha
   · subst a
     have hba:=(mem_insert.mp hb).resolve_left (Ne.symm hab)
     exact mem_union_right _ (mem_image.mpr ⟨b,hba,rfl⟩)
   · rcases mem_insert.mp hb with h | hb
     · subst b
       exact mem_union_right _ (mem_image.mpr ⟨a,ha,Nat.add_comm l a⟩)
     · exact mem_union_left _ (mem_R.mpr ⟨a,ha,b,hb,hab,rfl⟩)
 · intro hs
   rcases mem_union.mp hs with hs | hs
   · exact R_mono (subset_insert _ _) hs
   · obtain ⟨a,ha,rfl⟩:=mem_image.mp hs
     exact mem_R.mpr ⟨l, mem_insert_self _ _, a, mem_insert_of_mem ha,
       fun h => hl (h ▸ ha), rfl⟩
def lowSums (A:Finset ℕ):Finset ℕ:=(Icc 1 (2 * A.card - 2)) ∩ R A
def lowMissing (A:Finset ℕ):Finset ℕ:=(Icc 1 (2 * A.card - 2)) \ R A
def lowSums_card_add_missing (A:Finset ℕ) :
   (lowSums A).card + (lowMissing A).card = 2 * A.card - 2:=by
 have h:=card_filter_add_card_filter_not (s:=Icc 1 (2 * A.card - 2)) (p:=(· ∈ R A))
 simp only [filter_mem_eq_inter, filter_notMem_eq_sdiff, Nat.card_Icc] at h
 simpa [lowSums, lowMissing] using h
def low_disjoint_top {A:Finset ℕ} {l:ℕ} (hl:2 * A.card ≤ l) :
   Disjoint (lowSums A) (A.image (l + ·)):=by
 apply disjoint_left.mpr
 intro x hx hy
 have hlo:1 ≤ x:=(mem_Icc.mp (mem_inter.mp hx).1).1
 have hlow:x ≤ 2 * A.card - 2:=(mem_Icc.mp (mem_inter.mp hx).1).2
 obtain ⟨y, _, hxy⟩:=mem_image.mp hy
 change l + y = x at hxy
 omega
instance (A:Finset ℕ):Decidable (localEqualityShape A):=by
 unfold localEqualityShape
 infer_instance
end OMA.FL
namespace OMA.FL
open Finset
def highOffsets (A:Finset ℕ) (b:ℕ):Finset ℕ :=
 (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∈ R A)
def missingOffsets (A:Finset ℕ) (b:ℕ):Finset ℕ :=
 (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∉ R A)
def missing_middle_step {A:Finset ℕ} {b c d x:ℕ}
   (hd:DensePrefix A) (hb:b ∉ R A) (hc:c ∉ R A) (hd':c+d ∉ R A)
   (hb0:0 < b) (hbtop:b+2 ≤ 2*A.card)
   (hbc:2*b+2 ≤ c) (hctop:c+d+2 ≤ 2*A.card+b)
   (hx₁:b < x) (hx₂:x+b < c) (hn₁:2*x ≠ c) (hn₂:2*x+d ≠ c) :
   x ∈ A ↔ x+d ∈ A:=by
 have h₁:=missing_middle_pair_iff hd hb hc hb0 hbtop hbc (by omega) hx₁ hx₂ hn₁
 have h₂:=missing_middle_pair_iff hd hb hd' hb0 hbtop (by omega) hctop
   (x:=x+d) (by omega) (by omega) (by omega)
 have heq:c+d-(x+d) = c-x:=by omega
 rw [heq] at h₂
 exact h₁.trans h₂.symm
end OMA.FL
namespace OMA.FL
open Finset
def period_two {P:ℕ → Prop} {a z:ℕ}
   (h:∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2))) {x:ℕ}
   (ha:a ≤ x) (hz:x ≤ z):P x ↔ P (a+(x-a)%2):=by
 induction x using Nat.strong_induction_on with
 | h x ih =>
   by_cases hx:x < a+2
   · have hm:a+(x-a)%2=x:=by omega
     rw [hm]
   · have he:(x-2)+2=x:=by omega
     have hh:=h (x-2) (by omega) (by omega)
     rw [he] at hh
     have hh':=ih (x-2) (by omega) (by omega) (by omega)
     have hm:(x-2-a)%2=(x-a)%2:=by omega
     rw [hm] at hh'
     exact hh.symm.trans hh'
def parity_of_period_two {P:ℕ → Prop} {a z:ℕ}
   (h:∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2)))
   (hP:P a) (hnot:∃ y, a ≤ y ∧ y ≤ z ∧ ¬P y) :
   ∀ x, a ≤ x → x ≤ z → (P x ↔ x%2=a%2):=by
 obtain ⟨y,hy₁,hy₂,hyn⟩:=hnot
 have hp:=period_two h hy₁ hy₂
 have hyo:(y-a)%2=1:=by
   by_contra hn
   have he:a+(y-a)%2=a:=by omega
   rw [he] at hp
   exact hyn (hp.mpr hP)
 have hnext:¬P (a+1):=by
   rw [hyo] at hp
   exact fun hP' => hyn (hp.mpr hP')
 intro x hx₁ hx₂
 have hp:=period_two h hx₁ hx₂
 by_cases hmod:(x-a)%2=0
 · have he:a+(x-a)%2=a:=by omega
   rw [he] at hp
   exact ⟨fun _ => by omega,fun _ => hp.mpr hP⟩
 · have he:a+(x-a)%2=a+1:=by omega
   rw [he] at hp
   exact ⟨fun h => (hnext (hp.mp h)).elim,fun h => by omega⟩
def high_missing_no_gap_two {A:Finset ℕ} {b r c:ℕ}
   (hd:DensePrefix A) (h0:0 ∈ A) (hb:b ∉ R A) (hr:r ∉ R A)
   (hb0:0 < b) (hbr:b < r) (hrtop:r+2 ≤ 2*A.card)
   (hcmin:2*A.card-1 ≤ c) (hcmax:c+4 ≤ 2*A.card+b)
   (hc:c ∉ R A) (hc':c+2 ∉ R A):False:=by
 have hrt:2*b+2 ≤ r:=missing_gap hd hb hr hb0 hbr hrtop
 have hbe:=missing_even hd hb (by omega)
 have hre:=missing_even hd hr hrtop
 have hs:=missing_succ_mem hd hb hb0 (by omega)
 have hrh:=missing_half_mem hd hr (by omega) hrtop
 let z:=if c%2=0 then c/2 else c-b-1
 have hstep:∀ x, b+1 ≤ x → x+2 ≤ z → (x ∈ A ↔ x+2 ∈ A):=by
   intro x hx₁ hx₂
   have hbtop:b+2 ≤ 2*A.card:=by omega
   by_cases hce:c%2=0
   · have hxx:x+2 ≤ c/2:=by simpa [z,hce] using hx₂
     exact missing_middle_step (d:=2) hd hb hc hc' hb0 hbtop
       (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
   · have hxx:x+2 ≤ c-b-1:=by simpa [z,hce] using hx₂
     exact missing_middle_step (d:=2) hd hb hc hc' hb0 hbtop
       (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
 have hnP:∃ y, b+1 ≤ y ∧ y ≤ z ∧ y ∉ A:=by
   by_cases hce:c%2=0
   · have he:(c+2)/2 = c/2+1:=by omega
     have hmid:=missing_middle_pair_hit (x:=c/2+1) hd hb hc' hb0
       (by omega) (by omega) hcmax (by omega) (by omega)
     have hm':c+2-(c/2+1)=c/2+1:=by omega
     rw [hm'] at hmid
     refine ⟨c/2-1,by omega,by simp [z,hce],?_⟩
     intro hy
     exact hc (mem_R.mpr ⟨c/2-1,hy,c/2+1,hmid.elim id id,by omega,by omega⟩)
   · refine ⟨c-b-1,by omega,by simp [z,hce],?_⟩
     intro hy
     exact hc (mem_R.mpr ⟨b+1,hs,c-b-1,hy,by omega,by omega⟩)
 have hp:=parity_of_period_two hstep hs hnP
 have hzh:r/2 ≤ z:=by
   dsimp [z]
   split <;> omega
 have hrpar:=(hp (r/2) (by omega) hzh).mp hrh
 by_cases hreq:r/2=b+1
 · have hm:=missing_pair_hit (x:=b) hd hr (by omega) hrtop (by omega)
   have hbnot:b ∉ A:=by
     intro h
     exact hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
   have hnext:b+2 ∈ A:=by
     have he:r-b=b+2:=by omega
     rw [he] at hm
     exact hm.resolve_left hbnot
   have hz':b+2 ≤ z:=by
     dsimp [z]
     split <;> omega
   have:=(hp (b+2) (by omega) hz').mp hnext
   omega
 · have hright:r/2+2 ≤ z:=by
     dsimp [z]
     split
     · rename_i he
       have hq:=missing_middle_pair_hit (x:=c/2) hd hb hc hb0
         (by omega) (by omega) (by omega) (by omega) (by omega)
       have hh:c-c/2=c/2:=by omega
       rw [hh] at hq
       have hcpar:=(hp (c/2) (by omega) (by simp [z,he])).mp (hq.elim id id)
       omega
     · omega
   have h₁:=(hp (r/2-2) (by omega) (by omega)).mpr (by omega)
   have h₂:=(hp (r/2+2) (by omega) hright).mpr (by omega)
   exact hr (mem_R.mpr ⟨r/2-2,h₁,r/2+2,h₂,by omega,by omega⟩)
end OMA.FL
namespace OMA.FL
open Finset
def middle_card {A:Finset ℕ} {b c:ℕ}
   (hd:DensePrefix A) (hb:b ∉ R A) (hc:c ∉ R A)
   (hb0:0 < b) (hbtop:b + 2 ≤ 2 * A.card)
   (hbc:2 * b + 2 ≤ c) (hctop:c + 2 ≤ 2 * A.card + b) :
   (middle A b c).card = c/2-b:=by
 have hinj:Set.InjOn (foldAt c) (↑(middle A b c):Set ℕ):=by
   apply (foldAt_injOn hc).mono
   intro x hx
   obtain ⟨hxa,_,hxc⟩:=mem_filter.mp (show x ∈ middle A b c from hx)
   exact mem_filter.mpr ⟨hxa,by omega⟩
 have h:=congrArg Finset.card (foldAt_middle_image hd hb hc hb0 hbtop hbc hctop)
 rw [card_image_of_injOn hinj,Nat.card_Icc] at h
 omega
def high_missing_gap_one_shape {A:Finset ℕ} {b r c:ℕ}
   (hd:DensePrefix A) (h0:0 ∈ A) (hb:b ∉ R A) (hr:r ∉ R A)
   (hb0:0 < b) (hbr:b < r) (hrtop:r+2 ≤ 2*A.card)
   (hcmin:2*A.card-1 ≤ c) (hcmax:c+3 ≤ 2*A.card+b)
   (hc:c ∉ R A) (hc':c+1 ∉ R A) :
   r=2*b+2 ∧ c=3*b+2 ∧ (∀ x ≤ b, x ∈ A ↔ x ≤ b/2) ∧
     ∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A:=by
 have hrt:2*b+2 ≤ r:=missing_gap hd hb hr hb0 hbr hrtop
 have hbe:=missing_even hd hb (by omega)
 have hre:=missing_even hd hr hrtop
 have hs:=missing_succ_mem hd hb hb0 (by omega)
 have hrh:=missing_half_mem hd hr (by omega) hrtop
 have hnotR:r ∉ A:=fun h => hr (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
 have hce:c%2=0:=by
   by_contra hh
   have hcard:=middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
   have hcard':=middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
   have hbound:c-b ∈ A:=by
     by_contra hn
     have he:middle A b c = middle A b (c+1):=by
       ext x
       simp only [middle,mem_filter]
       constructor
       · rintro ⟨hx,hxb,hxc⟩
         exact ⟨hx,hxb,by omega⟩
       · rintro ⟨hx,hxb,hxc⟩
         have hne:x ≠ c-b:=fun h => hn (h ▸ hx)
         exact ⟨hx,hxb,by omega⟩
     rw [he,hcard'] at hcard
     omega
   exact hc' (mem_R.mpr ⟨b+1,hs,c-b,hbound,by omega,by omega⟩)
 have hlo:∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A:=by
   intro x hx hxc
   induction x using Nat.strong_induction_on with
   | h x ih =>
     by_cases he:x=b+1
     · exact he ▸ hs
     · have hprev:=ih (x-1) (by omega) (by omega) (by omega)
       have hstep:=missing_middle_step (x:=x-1) (d:=1) hd hb hc hc' hb0
         (by omega) (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
       have he':x-1+1=x:=by omega
       rw [he'] at hstep
       exact hstep.mp hprev
 have hhi:∀ x, c/2 < x → x ≤ c-b → x ∉ A:=by
   intro x hx hxc hm
   have hy:=hlo (c+1-x) (by omega) (by omega)
   exact hc' (mem_R.mpr ⟨x,hm,c+1-x,hy,by omega,by omega⟩)
 have hr₀:r=2*b+2:=by
   by_contra h
   have hx:=hlo (r/2-1) (by omega) (by omega)
   have hy:=hlo (r/2+1) (by omega) (by omega)
   exact hr (mem_R.mpr ⟨r/2-1,hx,r/2+1,hy,by omega,by omega⟩)
 have hrc:c-b ≤ r:=by
   by_contra! h
   have hq:c/2 < r:=by
     by_contra! hn
     exact hnotR (hlo r (by omega) hn)
   have hnext:=missing_succ_mem hd hr (by omega) (by omega)
   exact hhi (r+1) (by omega) (by omega) hnext
 let d:=r-(c-b)
 have hdlim:d ≤ b:=by dsimp [d]; omega
 have hdform:d+c=r+b:=by dsimp [d]; omega
 have hdu:∀ x, d ≤ x → x ≤ b → (x ∈ A ↔ x < r-c/2):=by
   intro x hx hxb
   have hm:=missing_pair_iff (x:=x) hd hr (by omega) hrtop (by omega) (by omega)
   constructor
   · intro h
     by_contra! hn
     exact hm.mp h (hlo (r-x) (by omega) (by omega))
   · intro h
     exact hm.mpr (hhi (r-x) (by omega) (by omega))
 have hd₀:d=0:=by
   by_contra hdz
   have hpart:=card_filter_add_card_filter_not (s:=A.filter (· ≤ b)) (p:=(· < d))
   have he₁:(A.filter (· ≤ b)).filter (· < d) = A.filter (· < d):=by
     ext x
     simp only [mem_filter]
     constructor
     · rintro ⟨⟨hx,_⟩,hxd⟩
       exact ⟨hx,hxd⟩
     · rintro ⟨hx,hxd⟩
       exact ⟨⟨hx,by omega⟩,hxd⟩
   have he₂:(A.filter (· ≤ b)).filter (fun x => ¬ x < d) =
       Ico d (r-c/2):=by
     ext x
     simp only [mem_filter,not_lt,mem_Ico]
     constructor
     · rintro ⟨⟨hx,hxb⟩,hxd⟩
       exact ⟨hxd,(hdu x hxd hxb).mp hx⟩
     · rintro ⟨hxd,hxu⟩
       have hxb:x ≤ b:=by omega
       exact ⟨⟨(hdu x hxd hxb).mpr hxu,hxb⟩,hxd⟩
   rw [he₁,he₂,Nat.card_Ico,missing_card_eq hd hb hb0 (by omega)] at hpart
   have hstrict:=hd (d/2) (by omega) (by omega)
   have hdf:2*(d/2)=d:=by omega
   rw [hdf] at hstrict
   omega
 refine ⟨hr₀,by omega,?_,hlo⟩
 intro x hx
 have h:=hdu x (by omega) hx
 have he:r-c/2=b/2+1:=by omega
 rw [he] at h
 exact h.trans Nat.lt_succ_iff
end OMA.FL
namespace OMA.FL
open Finset
def local_count_extra {A:Finset ℕ} {l x:ℕ}
   (hlarge:2*A.card ≤ l) (hn:l ∉ A)
   (hx:x ∈ R A) (hx₁:2*A.card-2 < x) (hx₂:x < l) :
   (lowSums A).card + A.card + 1 ≤ (R (insert l A)).card:=by
 let U:=lowSums A ∪ A.image (l+·)
 have hsub:insert x U ⊆ R (insert l A):=by
   rw [R_insert_eq A l hn]
   exact insert_subset (mem_union_left _ hx) (union_subset_union inter_subset_right (Subset.refl _))
 have hnx:x ∉ U:=by
   intro h
   rcases mem_union.mp h with h | h
   · have hhi:x ≤ 2*A.card-2:=(mem_Icc.mp (mem_inter.mp h).1).2
     omega
   · obtain ⟨a,_,ha⟩:=mem_image.mp h
     change l+a=x at ha
     omega
 have h:=card_le_card hsub
 rw [card_insert_of_notMem hnx] at h
 dsimp [U] at h
 rw [card_union_of_disjoint (low_disjoint_top hlarge),
   card_image_of_injective A (show Function.Injective (l+·) from fun _ _ he => Nat.add_left_cancel he)] at h
 omega
def local_two_strict_of_extra {A:Finset ℕ} {l x:ℕ}
   (hA:2 ≤ A.card) (hl:2*A.card ≤ l) (hn:l ∉ A)
   (hm:(lowMissing A).card ≤ 2)
   (hx:x ∈ R A) (hx₁:2*A.card-2 < x) (hx₂:x < l) :
   3 * (insert l A).card - 6 ≤ (R (insert l A)).card:=by
 have h:=local_count_extra hl hn hx hx₁ hx₂
 have hpart:=lowSums_card_add_missing A
 rw [card_insert_of_notMem hn]
 omega
def local_count_high {A:Finset ℕ} {l b:ℕ}
   (hd:DensePrefix A) (hb:b ∉ R A) (hb₀:0 < b)
   (hbtop:b+2 ≤ 2*A.card) (hl:2*A.card ≤ l) (hn:l ∉ A)
   {E:Finset ℕ} (hE:E ⊆ R A)
   (hElo:∀ e ∈ E, 2*A.card-2+b < e)
   (hEhi:∀ e ∈ E, e ≤ 2*A.card+b) :
   (lowSums A).card + (highOffsets A b).card + E.card + (A.card-(b/2+1)) ≤
     (R (insert l A)).card:=by
 let H:=(highOffsets A b).image (2*A.card-2+·)
 let L:=lowSums A
 let T:=(A.filter (b < ·)).image (l+·)
 have hLi:∀ e ∈ L, e ≤ 2*A.card-2 :=
   fun _ h => (mem_Icc.mp (mem_inter.mp h).1).2
 have hHi:∀ e ∈ H, 2*A.card-2 < e ∧ e ≤ 2*A.card-2+b:=by
   intro e he
   obtain ⟨x,hx,hex⟩:=mem_image.mp he
   have hx':1 ≤ x ∧ x ≤ b:=mem_Icc.mp (mem_filter.mp hx).1
   change 2*A.card-2+x=e at hex
   omega
 have hTi:∀ e ∈ T, 2*A.card+b < e:=by
   intro e he
   obtain ⟨x,hx,hex⟩:=mem_image.mp he
   have hx':b < x:=(mem_filter.mp hx).2
   change l+x=e at hex
   omega
 have hdLH:Disjoint L H:=by
   apply disjoint_left.mpr
   intro e he hf
   have hi:=hLi e he
   have hj:=(hHi e hf).1
   omega
 have hdE:Disjoint (L ∪ H) E:=by
   apply disjoint_left.mpr
   intro e he hf
   have h₃:=hElo e hf
   rcases mem_union.mp he with h | h
   · have:=hLi e h
     omega
   · have:=(hHi e h).2
     omega
 have hdT:Disjoint (L ∪ H ∪ E) T:=by
   apply disjoint_left.mpr
   intro e he hf
   have ht:=hTi e hf
   rcases mem_union.mp he with h | h
   · rcases mem_union.mp h with h | h
     · have:=hLi e h
       omega
     · have:=(hHi e h).2
       omega
   · exact Nat.not_lt_of_ge (hEhi e h) ht
 have hsubset:L ∪ H ∪ E ∪ T ⊆ R (insert l A):=by
   rw [R_insert_eq A l hn]
   apply union_subset
   · intro e he
     apply mem_union_left
     apply (union_subset (union_subset inter_subset_right ?_) hE) he
     intro x hx
     obtain ⟨d,hd',rfl⟩:=mem_image.mp hx
     exact (mem_filter.mp hd').2
   · intro e he
     obtain ⟨x,hx,rfl⟩:=mem_image.mp he
     exact mem_union_right _ (mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩)
 have h:=card_le_card hsubset
 rw [card_union_of_disjoint hdT, card_union_of_disjoint hdE, card_union_of_disjoint hdLH] at h
 have htcard:T.card = A.card-(b/2+1):=by
   dsimp [T]
   rw [card_image_of_injective _ (show Function.Injective (l+·) from
     fun _ _ he => Nat.add_left_cancel he)]
   have ht':=card_filter_add_card_filter_not (s:=A) (p:=(· ≤ b))
   rw [missing_card_eq hd hb hb₀ hbtop] at ht'
   simp only [not_le] at ht'
   omega
 have hhcard:H.card = (highOffsets A b).card:=by
   dsimp [H]
   exact card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)
 rwa [htcard,hhcard] at h
end OMA.FL
namespace OMA.FL
open Finset
def lowMissing_facts {A:Finset ℕ} {b:ℕ} (hb:b ∈ lowMissing A) :
   0 < b ∧ b+2 ≤ 2*A.card ∧ b ∉ R A:=by
 obtain ⟨h,hb⟩:=mem_sdiff.mp hb
 obtain ⟨hl,hh⟩:=mem_Icc.mp h
 exact ⟨by omega,by omega,hb⟩
def missingOffsets_facts {A:Finset ℕ} {b x:ℕ} (hx:x ∈ missingOffsets A b) :
   0 < x ∧ x ≤ b ∧ 2*A.card-2+x ∉ R A:=by
 obtain ⟨hx,h⟩:=mem_filter.mp hx
 obtain ⟨h₁,h₂⟩:=mem_Icc.mp hx
 exact ⟨by omega,h₂,h⟩
end OMA.FL
namespace OMA.FL
open Finset
def high_missing_gap_three_even {A:Finset ℕ} {b r c:ℕ}
   (hd:DensePrefix A) (h0:0 ∈ A) (hb:b ∉ R A) (hr:r ∉ R A)
   (hb0:0 < b) (hbr:b < r) (hrtop:r+2 ≤ 2*A.card)
   (hcmin:2*A.card-1 ≤ c) (hcmax:c+5 ≤ 2*A.card+b)
   (hc:c ∉ R A) (hc':c+3 ∉ R A):c%2=0:=by
 have hrt:2*b+2 ≤ r:=missing_gap hd hb hr hb0 hbr hrtop
 have hbe:=missing_even hd hb (by omega)
 have hs:=missing_succ_mem hd hb hb0 (by omega)
 by_contra hco
 have hcc:=middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
 have hcc':=middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
 have ht:c-b+2 ∉ A:=by
   intro h
   exact hc' (mem_R.mpr ⟨b+1,hs,c-b+2,h,by omega,by omega⟩)
 have hcut:middle A b (c+3) =
     middle A b c ∪ (({c-b,c-b+1}:Finset ℕ).filter (· ∈ A)):=by
   ext x
   simp only [middle,mem_filter,mem_union,mem_insert,mem_singleton]
   constructor
   · rintro ⟨hx,hxb,hxc⟩
     have hne:x ≠ c-b+2:=fun e => ht (e ▸ hx)
     by_cases h:x+b<c
     · exact Or.inl ⟨hx,hxb,h⟩
     · exact Or.inr ⟨by omega,hx⟩
   · rintro (⟨hx,hxb,hxc⟩ | ⟨hx | hx, hm⟩)
     · exact ⟨hx,hxb,by omega⟩
     · exact ⟨hm,by omega,by omega⟩
     · exact ⟨hm,by omega,by omega⟩
 have hdis:Disjoint (middle A b c) (({c-b,c-b+1}:Finset ℕ).filter (· ∈ A)):=by
   apply disjoint_left.mpr
   intro x hx hy
   obtain ⟨_,_,hxc⟩:=mem_filter.mp hx
   simp only [mem_filter,mem_insert,mem_singleton] at hy
   omega
 rw [hcut,card_union_of_disjoint hdis,hcc] at hcc'
 have hcrit:(({c-b,c-b+1}:Finset ℕ).filter (· ∈ A)).card = 2:=by
   omega
 have heq:({c-b,c-b+1}:Finset ℕ).filter (· ∈ A) = {c-b,c-b+1}:=by
   apply eq_of_subset_of_card_le (filter_subset _ _)
   rw [card_pair (by omega),hcrit]
 have hx:c-b ∈ A:=(mem_filter.mp (show c-b ∈
   ({c-b,c-b+1}:Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
 have hy:c-b+1 ∈ A:=(mem_filter.mp (show c-b+1 ∈
   ({c-b,c-b+1}:Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
 have hn2:b+2 ∉ A:=by
   intro hz
   exact hc' (mem_R.mpr ⟨b+2,hz,c-b+1,hy,by omega,by omega⟩)
 by_cases he:c=2*b+3
 · have hre:r=2*b+2:=by omega
   have hbn:b ∉ A:=fun h => hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
   have hp:=missing_pair_hit (x:=b) hd hr (by omega) hrtop (by omega)
   have hrb:r-b=b+2:=by omega
   rw [hrb] at hp
   exact hn2 (hp.resolve_left hbn)
 · have hn3:b+3 ∉ A:=by
     intro hz
     exact hc' (mem_R.mpr ⟨b+3,hz,c-b,hx,by omega,by omega⟩)
   have hcount:=hd (b/2+2) (by omega) (by omega)
   have hsub:A.filter (· < 2*(b/2+2)) ⊆ insert (b+1) (A.filter (· ≤ b)):=by
     intro x hx
     obtain ⟨hxm,hxl⟩:=mem_filter.mp hx
     have hne₂:x ≠ b+2:=fun e => hn2 (e ▸ hxm)
     have hne₃:x ≠ b+3:=fun e => hn3 (e ▸ hxm)
     by_cases h:x = b+1
     · exact mem_insert.mpr (Or.inl h)
     · exact mem_insert_of_mem (mem_filter.mpr ⟨hxm,by omega⟩)
   have hbcard:=missing_card_eq hd hb hb0 (by omega)
   have htotal:=(card_le_card hsub).trans (card_insert_le _ _)
   omega
end OMA.FL
namespace OMA.FL
open Finset
def low_missing_offsets_gap {A:Finset ℕ} {b r:ℕ}
   (hd:DensePrefix A) (h0:0∈A)
   (hb:b∈lowMissing A) (hr:r∈lowMissing A) (hbr:b<r)
   (hnoc:∀ x∈missingOffsets A b, x+1∉missingOffsets A b) :
   (∀ x∈missingOffsets A b, ∀ y∈missingOffsets A b, x<y → x+3≤y) ∧
   (∀ x∈missingOffsets A b, x+3∈missingOffsets A b → x%2=0):=by
 obtain ⟨hb₀,_,hbn⟩:=lowMissing_facts hb
 obtain ⟨_,hrt,hrn⟩:=lowMissing_facts hr
 constructor
 · intro x hx y hy hxy
   by_contra! h
   have he:y=x+1 ∨ y=x+2:=by omega
   rcases he with rfl | rfl
   · exact hnoc x hx hy
   · obtain ⟨hxl,hxt,hxn⟩:=missingOffsets_facts hx
     obtain ⟨_,hyt,hyn⟩:=missingOffsets_facts hy
     exact high_missing_no_gap_two hd h0 hbn hrn hb₀ hbr hrt
       (c:=2*A.card-2+x) (by omega) (by omega) hxn (by
         rwa [show 2*A.card-2+x+2=2*A.card-2+(x+2) by omega])
 · intro x hx hy
   obtain ⟨hxl,hxt,hxn⟩:=missingOffsets_facts hx
   obtain ⟨_,hyt,hyn⟩:=missingOffsets_facts hy
   have he:=high_missing_gap_three_even hd h0 hbn hrn hb₀ hbr hrt
     (c:=2*A.card-2+x) (by omega) (by omega) hxn (by
       rwa [show 2*A.card-2+x+3=2*A.card-2+(x+3) by omega])
   omega
def offset_complement_card {A:Finset ℕ} {b:ℕ} :
   (highOffsets A b).card + (missingOffsets A b).card = b:=by
 have h:=card_filter_add_card_filter_not (s:=Icc 1 b)
   (fun d => 2*A.card-2+d ∈ R A)
 rw [Nat.card_Icc] at h
 change (highOffsets A b).card+(missingOffsets A b).card=b+1-1 at h
 omega
end OMA.FL
namespace OMA.FL
open Finset
def initial_interval_of_pred {P:ℕ → Prop} {a q:ℕ}
   (h:∀ x, a ≤ x → x < q → P (x+1) → P x) {x y:ℕ}
   (hxa:a ≤ x) (hxy:x ≤ y) (hyq:y ≤ q) (hy:P y):P x:=by
 induction y using Nat.strong_induction_on with
 | h y ih =>
   by_cases he:x=y
   · exact he ▸ hy
   · have hdec:y-1+1=y:=by omega
     apply ih (y-1) (by omega) (by omega) (by omega)
     exact h (y-1) (by omega) (by omega) (hdec.symm ▸ hy)
def endpoint_tail_shape {P:Finset ℕ} {b c:ℕ}
   (hd:DensePrefix P) (hb:b ∉ R P) (hb₀:0<b) (hbtop:b+4≤2*P.card)
   (hcb:c=2*P.card-1+b) (hbound:∀ x∈P, x<2*P.card-2)
   (hc:c∉R P) (hc':c+1∉R P) :
   ∃ j, b+1≤j ∧ j≤c/2 ∧
     ∀ x, b+1≤x → x≤2*P.card-2 →
       (x∈P ↔ x≤j ∨ c/2<x ∧ x≤c-j-1):=by
 have hbe:=missing_even hd hb (by omega)
 have hhead:=missing_succ_mem hd hb hb₀ hbtop
 have hq:c%2=1:=by omega
 let F:=P.filter (b<·)
 have hF:F.card=P.card-(b/2+1):=by
   have h:=card_filter_add_card_filter_not (s:=P) (p:=(·≤b))
   rw [missing_card_eq hd hb hb₀ (by omega)] at h
   simp only [not_le] at h
   change b/2+1+F.card=P.card at h
   omega
 have hloc:∀ x∈F, x∈P ∧ b+1≤x ∧ x≤c-b-1:=by
   intro x hx
   obtain ⟨hm,hxl⟩:=mem_filter.mp hx
   have:=hbound x hm
   exact ⟨hm,by omega,by omega⟩
 have hinj:Set.InjOn (foldAt c) (F:Set ℕ):=by
   apply (foldAt_injOn hc).mono
   intro x hx
   obtain ⟨hm,_,hhigh⟩:=hloc x hx
   exact mem_filter.mpr ⟨hm,by omega⟩
 have hsurj:F.image (foldAt c) = Icc (b+1) (c/2):=by
   apply eq_of_subset_of_card_le
   · intro x hx
     obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
     obtain ⟨_,hy₁,hy₂⟩:=hloc y hy
     exact mem_Icc.mpr ⟨le_min hy₁ (by omega),foldAt_le_half (by omega)⟩
   · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
     omega
 have hflip:∀ x, b+1≤x → x≤2*P.card-2 → (x∈P ↔ c-x∉P):=by
   intro x hx₁ hx₂
   constructor
   · intro hx hy
     exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by omega,by omega⟩)
   · intro hn
     have hx:foldAt c x ∈ Icc (b+1) (c/2) :=
       mem_Icc.mpr ⟨le_min hx₁ (by omega),foldAt_le_half (by omega)⟩
     rw [← hsurj] at hx
     obtain ⟨y,hy,he⟩:=mem_image.mp hx
     obtain ⟨hyP,hy₁,hy₂⟩:=hloc y hy
     rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with hp | hp
     · exact hp ▸ hyP
     · exact (hn ((show c-x=y by omega) ▸ hyP)).elim
 have hd₀:∀ x, b+1≤x → x<c/2 → x+1∈P → x∈P:=by
   intro x hx₁ hx₂ hp
   apply (hflip x hx₁ (by omega)).mpr
   intro hrefl
   exact hc' (mem_R.mpr ⟨x+1,hp,c-x,hrefl,by omega,by omega⟩)
 let C:=P.filter (fun x => b+1≤x ∧ x≤c/2)
 have hCne:C.Nonempty:=⟨b+1,mem_filter.mpr ⟨hhead,by omega,by omega⟩⟩
 let j:=C.max' hCne
 obtain ⟨hj,hjlo,hjhi⟩:=mem_filter.mp (max'_mem C hCne)
 have Hlow:∀ x, b+1≤x → x≤c/2 → (x∈P ↔ x≤j):=by
   intro x hxl hxu
   constructor
   · intro hx
     exact le_max' C x (mem_filter.mpr ⟨hx,hxl,hxu⟩)
   · intro hx
     exact initial_interval_of_pred hd₀ hxl hx hjhi hj
 refine ⟨j,hjlo,hjhi,?_⟩
 intro x hx₁ hx₂
 by_cases hxc:x≤c/2
 · rw [Hlow x hx₁ hxc]
   omega
 · rw [hflip x hx₁ hx₂,Hlow (c-x) (by omega) (by omega)]
   omega
def endpoint_both_strict {P:Finset ℕ} {l b r:ℕ}
   (hd:DensePrefix P) (h0:0∈P) (hl:2*P.card≤l) (hn:l∉P)
   (hmax:∀ x∈P, x<2*P.card-2)
   (hb:b∈lowMissing P) (hr:r∈lowMissing P) (hbr:b<r)
   (hpen:∀ x∈lowMissing P, b<x → x=r)
   (he₁:2*P.card-1+b∉R P) (he₂:2*P.card+b∉R P) :
   (lowMissing P).card=2 ∧ 3*(insert l P).card-6 ≤ (R (insert l P)).card:=by
 obtain ⟨hb₀,hbtop,hbn⟩:=lowMissing_facts hb
 obtain ⟨hr₀,hrtop,hrn⟩:=lowMissing_facts hr
 have hbe:=missing_even hd hbn hbtop
 have hre:=missing_even hd hrn hrtop
 have hgap:=missing_gap hd hbn hrn hb₀ hbr hrtop
 let L:=2*P.card-2
 let c:=2*P.card-1+b
 let q:=c/2
 let t:=r/2
 have hL:L+2=2*P.card:=by dsimp [L]; omega
 have hc:c=L+b+1:=by dsimp [c,L]; omega
 have hq:2*q+1=c:=by dsimp [q,c]; omega
 have ht:r=2*t:=by dsimp [t]; omega
 have htq:t≤q:=by omega
 have hnotB:b∉P:=fun h => hbn (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
 have hnotR:r∉P:=fun h => hrn (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
 have htP:t∈P:=missing_half_mem hd hrn hr₀ hrtop
 have he₂':c+1∉R P:=by rwa [show c+1=2*P.card+b by omega]
 obtain ⟨j,hjl,hjq,hshape⟩:=endpoint_tail_shape hd hbn hb₀ (by omega)
   (c:=c) rfl hmax he₁ he₂'
 change j≤q at hjq
 change ∀ x, b+1≤x → x≤L → (x∈P ↔ x≤j ∨ q<x ∧ x≤c-j-1) at hshape
 have htj:t≤j:=by
   rcases (hshape t (by omega) (by omega)).mp htP with h | ⟨h,_⟩ <;> omega
 have hlast:t=b+1 ∨ j=t:=by
   by_contra! h
   have hf:t-1∈P:=(hshape (t-1) (by omega) (by omega)).mpr (Or.inl (by omega))
   have hf':t+1∈P:=(hshape (t+1) (by omega) (by omega)).mpr (Or.inl (by omega))
   exact hrn (mem_R.mpr ⟨t-1,hf,t+1,hf',by omega,by omega⟩)
 have hreflect:∀ x, x≤b → (x∈P ↔ r-x∉P):=by
   intro x hx
   exact missing_pair_iff hd hrn hr₀ hrtop (by omega) (by omega)
 suffices H:(∀ x≤b, x∈P ↔ x≤b/2) ∧ L+1∈R P by
   have hsub:lowMissing P ⊆ {b,r}:=by
     intro x hx
     obtain ⟨hxp,_,hxn⟩:=lowMissing_facts hx
     by_cases hxb:x<b
     · exact (hxn (interval_sums (a:=0) (b:=b/2)
         (fun y _ hy => (H.1 y (by omega)).mpr hy) (by omega) (by omega))).elim
     · by_cases he:x=b
       · exact mem_insert.mpr (Or.inl he)
       · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hpen x hx (by omega))))
   have hrev:({b,r}:Finset ℕ) ⊆ lowMissing P:=by
     intro x hx
     rcases mem_insert.mp hx with h | h
     · exact h ▸ hb
     · exact (mem_singleton.mp h) ▸ hr
   have heq:lowMissing P={b,r}:=Subset.antisymm hsub hrev
   have h₂:(lowMissing P).card=2:=by rw [heq,card_pair (by omega)]
   exact ⟨h₂,local_two_strict_of_extra (by omega) hl hn (by omega) H.2
     (by omega) (by omega)⟩
 by_cases hrL:r=L
 · by_cases htb:t=b+1
   · have hjform:j=q:=by
       by_contra! h
       let p:=j-b
       have hp:1≤p:=by dsimp [p]; omega
       have hp₂:p≤b/2:=by dsimp [p]; omega
       have ha:p-1∈P:=(hreflect (p-1) (by omega)).mpr (by
         intro hh
         rcases (hshape (r-(p-1)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
         · dsimp [p] at *; omega
         · dsimp [p] at *; omega)
       have hb':b+1-p∈P:=(hreflect (b+1-p) (by omega)).mpr (by
         intro hh
         rcases (hshape (r-(b+1-p)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
         · dsimp [p] at *; omega
         · dsimp [p] at *; omega)
       exact hbn (mem_R.mpr ⟨p-1,ha,b+1-p,hb',by omega,by omega⟩)
     refine ⟨?_,?_⟩
     · intro x hx
       rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
       omega
     · have ha:=(hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
       have ha':=(hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
       exact mem_R.mpr ⟨b+1,ha,b+2,ha',by omega,by omega⟩
   · have hjt:=hlast.resolve_left htb
     have hp:∀ x≤b, (x∈P ↔ ¬ (t-b≤x ∧ x<t-b/2)):=by
       intro x hx
       rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
       omega
     have hbmem:t-b≤b ∧ b<t-b/2:=by
       by_contra h
       exact hnotB ((hp b (by omega)).mpr h)
     have hI:(range (b+1)).filter (·∉P) = Icc (t-b) b:=by
       ext x
       simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc]
       constructor
       · rintro ⟨hx,hnx⟩
         exact ⟨by
           by_contra! h
           exact hnx ((hp x hx).mpr (by omega)),hx⟩
       · rintro ⟨hx₁,hx₂⟩
         exact ⟨hx₂,fun h => (hp x hx₂).mp h ⟨hx₁,by omega⟩⟩
     have hfilter:(range (b+1)).filter (·∈P) = P.filter (·≤b):=by
       ext x
       simp only [mem_filter,mem_range,Nat.lt_succ_iff]
       exact and_comm
     have hcards:=card_filter_add_card_filter_not (s:=range (b+1)) (p:=(·∈P))
     rw [hfilter,hI,missing_card_eq hd hbn hb₀ hbtop,card_range,Nat.card_Icc] at hcards
     have htf:t=b+b/2+1:=by omega
     refine ⟨?_,?_⟩
     · intro x hx
       rw [hp x hx]
       omega
     · have ha:=(hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
       have ha':=(hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
       exact mem_R.mpr ⟨b+1,ha,q+1,ha',by omega,by omega⟩
 · have hnext:=missing_succ_mem hd hrn hr₀ (by omega)
   have hqr:r=q:=by
     have h₁:=(hshape (r+1) (by omega) (by omega)).mp hnext
     have h₂:¬(r≤j ∨ q<r ∧ r≤c-j-1):=fun h => hnotR
       ((hshape r (by omega) (by omega)).mpr h)
     omega
   have htb:t=b+1:=by
     by_contra h
     have hjt:=hlast.resolve_left h
     exact hnotB ((hreflect b (by omega)).mpr (by
       intro h
       have hf:=(hshape (r-b) (by omega) (by omega)).mp h
       omega))
   have hp:∀ x≤b, (x∈P ↔ x<r-j):=by
     intro x hx
     rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
     omega
   have hI:P.filter (·≤b) = range (r-j):=by
     ext x
     simp only [mem_filter,mem_range]
     constructor
     · rintro ⟨h,hx⟩
       exact (hp x hx).mp h
     · intro hx
       have hxb:x≤b:=by
         have hn:¬ b<r-j:=fun h => hnotB ((hp b (by omega)).mpr h)
         omega
       exact ⟨(hp x hxb).mpr hx,hxb⟩
   have hcard:=missing_card_eq hd hbn hb₀ hbtop
   rw [hI,card_range] at hcard
   refine ⟨?_,?_⟩
   · intro x hx
     rw [hp x hx]
     omega
   · have ha:=(hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
     have ha':=(hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
     exact mem_R.mpr ⟨b+2,ha,q+1,ha',by omega,by omega⟩
end OMA.FL
namespace OMA.FL.S2
open Finset
def high_offsets_quarters {A:Finset ℕ} {b:ℕ}
   (hgap:∀ x∈missingOffsets A b, ∀ y∈missingOffsets A b, x<y → x+3≤y)
   (hpar:∀ x∈missingOffsets A b, x+3∈missingOffsets A b → x%2=0) :
   b-(b+3)/4 ≤ (highOffsets A b).card:=by
 have hin:Set.InjOn (fun x:ℕ => (x-1)/4) (missingOffsets A b:Set ℕ):=by
   have ltImpossible (x y:ℕ) (hx:x∈missingOffsets A b) (hy:y∈missingOffsets A b)
       (he:(x-1)/4=(y-1)/4) (hlt:x<y):False:=by
     have hx':=(missingOffsets_facts hx).1
     have hy':=(missingOffsets_facts hy).1
     have hg:=hgap x hx y hy hlt
     have hyEq:y=x+3:=by omega
     have hp:=hpar x hx (hyEq ▸ hy)
     omega
   intro x hx y hy eq
   change x∈missingOffsets A b at hx
   change y∈missingOffsets A b at hy
   rcases lt_trichotomy x y with h | h | h
   · exact (ltImpossible x y hx hy eq h).elim
   · exact h
   · exact (ltImpossible y x hy hx eq.symm h).elim
 have hs:(missingOffsets A b).image (fun x => (x-1)/4) ⊆ range ((b+3)/4):=by
   intro x hx
   obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
   have ⟨hp,hb,_⟩:=missingOffsets_facts hy
   exact mem_range.mpr (by omega)
 have hc:=card_le_card hs
 rw [card_image_of_injOn hin,card_range] at hc
 have he:=offset_complement_card (A:=A) (b:=b)
 omega
def local_strong_of_penultimate {P:Finset ℕ} {l b r:ℕ}
   (hd:DensePrefix P) (h0:0∈P) (hl:2*P.card≤l) (hn:l∉P)
   (hb:b∈lowMissing P) (hr:r∈lowMissing P) (hbr:b<r)
   (hpen:∀ x∈lowMissing P, b<x → x=r)
   (hmax:∀ x∈P, x<2*P.card-2)
   (hm:3≤(lowMissing P).card) (hbig:4*(lowMissing P).card≤b) :
   3*(insert l P).card-5≤(R (insert l P)).card:=by
 obtain ⟨hb₀,hbt,hbn⟩:=lowMissing_facts hb
 obtain ⟨_,hrt,hrn⟩:=lowMissing_facts hr
 have heven:=missing_even hd hbn hbt
 have hnoc:∀ x∈missingOffsets P b, x+1∉missingOffsets P b:=by
   intro x hx hx'
   have ⟨hx₀,hxt,hxn⟩:=missingOffsets_facts hx
   have ⟨_,hxt',hxn'⟩:=missingOffsets_facts hx'
   obtain ⟨_,_,hlo,_⟩:=high_missing_gap_one_shape hd h0 hbn hrn
     hb₀ hbr hrt (c:=2*P.card-2+x) (by omega) (by omega) hxn
     (by rwa [show 2*P.card-2+x+1=2*P.card-2+(x+1) by omega])
   have hsmall:lowMissing P ⊆ {b,r}:=by
     intro z hz
     obtain ⟨hz₀,_,hzn⟩:=lowMissing_facts hz
     by_cases he:z=b
     · simp [he]
     by_cases he':b<z
     · simp [hpen z hz he']
     exfalso
     exact hzn (interval_sums (a:=0) (b:=b/2) (s:=z)
       (fun y _ hy => (hlo y (by omega)).mpr hy) (by omega) (by omega))
   have hcc:=(card_le_card hsmall).trans card_le_two
   omega
 obtain ⟨hgap,hpar⟩:=low_missing_offsets_gap hd h0 hb hr hbr hnoc
 have hquarters:=high_offsets_quarters hgap hpar
 have hhits:b/2+(lowMissing P).card ≤ (highOffsets P b).card:=by omega
 have he:∃ e, 2*P.card-2+b<e ∧ e≤2*P.card+b ∧ e∈R P:=by
   by_cases h₁:2*P.card-1+b∈R P
   · exact ⟨_,by omega,by omega,h₁⟩
   by_cases h₂:2*P.card+b∈R P
   · exact ⟨_,by omega,by omega,h₂⟩
   have hc:=(endpoint_both_strict hd h0 hl hn hmax
     hb hr hbr hpen h₁ h₂).1
   omega
 obtain ⟨e,he₁,he₂,heR⟩:=he
 have hcount:=local_count_high hd hbn hb₀ hbt hl hn (E:={e})
   (by simpa using heR) (by simpa using he₁) (by simpa using he₂)
 have hlow:=lowSums_card_add_missing P
 have hcard:(insert l P).card=P.card+1:=card_insert_of_notMem hn
 simp only [card_singleton] at hcount
 omega
def local_strong_threshold {P:Finset ℕ} {l c:ℕ}
   (hd:DensePrefix P) (h0:0∈P) (hl:2*P.card≤l) (hn:l∉P)
   (hmax:∀ x∈P, x<2*P.card-2)
   (hc:c∈lowMissing P) (hsecond:((lowMissing P).filter (·<c)).card=1)
   (hthreshold:(3≤(lowMissing P).card ∧ 12≤c) ∨
     (4≤(lowMissing P).card ∧ 10≤c)) :
   3*(insert l P).card-5≤(R (insert l P)).card:=by
 let M:=lowMissing P
 change (3≤M.card ∧ 12≤c) ∨ (4≤M.card ∧ 10≤c) at hthreshold
 have hm:3≤M.card:=by rcases hthreshold with h | h <;> omega
 have hc₁₀:10≤c:=by rcases hthreshold with h | h <;> omega
 have hmne:M.Nonempty:=card_pos.mp (by omega)
 let r:=M.max' hmne
 have hr:r∈M:=max'_mem _ _
 have hE:(M.erase r).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hr]; omega)
 let b:=(M.erase r).max' hE
 have hbE:b∈M.erase r:=max'_mem _ _
 have hb:=mem_of_mem_erase hbE
 have hbr:b<r:=lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbE)
 have hpen:∀ x∈M,b<x → x=r:=by
   intro x hx hxb
   by_contra hne
   have:=le_max' (M.erase r) x (mem_erase.mpr ⟨hne,hx⟩)
   omega
 have htailEq:((M.erase r).filter (c≤·)).card=M.card-2:=by
   have hlow:(M.filter (·<c)).card=1:=hsecond
   have hcE:c≤r:=le_max' _ _ hc
   have hsub:M.filter (·<c) ⊆ M.erase r:=by
     intro x hx
     obtain ⟨hx,hxc⟩:=mem_filter.mp hx
     exact mem_erase.mpr ⟨by omega,hx⟩
   have heq:(M.erase r).filter (fun x => ¬c≤x)=M.filter (·<c):=by
     ext x
     constructor
     · intro hx
       obtain ⟨hx,hx'⟩:=mem_filter.mp hx
       exact mem_filter.mpr ⟨mem_of_mem_erase hx,by omega⟩
     · intro hx
       exact mem_filter.mpr ⟨hsub hx,by have:=(mem_filter.mp hx).2; omega⟩
   have hh:=card_filter_add_card_filter_not (s:=M.erase r) (c≤·)
   rw [heq,hlow,card_erase_of_mem hr] at hh
   omega
 have hbc:c≤b:=by
   obtain ⟨x,hx⟩:=card_pos.mp (show 0<((M.erase r).filter (c≤·)).card by omega)
   obtain ⟨hx,hcx⟩:=mem_filter.mp hx
   have:=le_max' (M.erase r) x hx
   omega
 have hin:Set.InjOn (fun x:ℕ => (x-c)/6) (↑((M.erase r).filter (c≤·)):Set ℕ):=by
   have nosame (x y:ℕ) (hx:x∈(M.erase r).filter (c≤·))
       (hy:y∈(M.erase r).filter (c≤·)) (hlt:x<y)
       (heq:(x-c)/6=(y-c)/6):False:=by
     obtain ⟨hx,hxc⟩:=mem_filter.mp hx
     obtain ⟨hy,hyc⟩:=mem_filter.mp hy
     obtain ⟨hxp,_,hxn⟩:=lowMissing_facts (mem_of_mem_erase hx)
     obtain ⟨_,hyt,hyn⟩:=lowMissing_facts (mem_of_mem_erase hy)
     have hg:=missing_gap hd hxn hyn hxp hlt hyt
     omega
   intro x hx y hy heq
   change x∈(M.erase r).filter (c≤·) at hx
   change y∈(M.erase r).filter (c≤·) at hy
   rcases lt_trichotomy x y with h | h | h
   · exact (nosame x y hx hy h heq).elim
   · exact h
   · exact (nosame y x hy hx h heq.symm).elim
 have hbound:M.card-2≤(b-c)/6+1:=by
   have hsub:((M.erase r).filter (c≤·)).image (fun x => (x-c)/6) ⊆ range ((b-c)/6+1):=by
     intro y hy
     obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
     have hx':=le_max' (M.erase r) x (mem_filter.mp hx).1
     exact mem_range.mpr (by omega)
   have hh:=card_le_card hsub
   rwa [card_image_of_injOn hin,htailEq,card_range] at hh
 have hbig:4*M.card≤b:=by
   rcases hthreshold with h | h <;> omega
 exact local_strong_of_penultimate hd h0 hl hn hb hr hbr hpen hmax hm hbig
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def failedTranslations (P Q:Finset ℕ) (d:ℕ):Finset ℕ :=
 Q.filter (fun x => x+d∉P)
def local_translation_count {P Q E:Finset ℕ} {l n:ℕ}
   (hl:2*P.card≤l) (hn:l<n) (hmax:∀ x∈P,x<l)
   (hrep:∀ x∈Q,n+x∈R (insert l P))
   (hE:∀ e∈E, 2*P.card-2<e ∧ e<n ∧ e∈R (insert l P) ∧ ∀ p∈P,e≠l+p) :
   (lowSums P).card+P.card+(failedTranslations P Q (n-l)).card+E.card ≤
     (R (insert l P)).card:=by
 let B:=lowSums P
 let T:=P.image (l+·)
 let F:=(failedTranslations P Q (n-l)).image (n+·)
 have hB:B⊆R (insert l P):=fun _ hx =>
   R_mono (subset_insert l P) (mem_inter.mp hx).2
 have hT:T⊆R (insert l P):=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
   exact mem_R.mpr ⟨l,mem_insert_self _ _,x,mem_insert_of_mem hx,by have:=hmax x hx; omega,rfl⟩
 have hF:F⊆R (insert l P):=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
   exact hrep _ (mem_filter.mp hx).1
 have hE':E⊆R (insert l P):=fun _ he => (hE _ he).2.2.1
 have hBT:Disjoint B T:=by
   rw [disjoint_left]
   intro x hx hy
   change x ∈ Icc 1 (2*P.card-2) ∩ R P at hx
   have hh:x≤2*P.card-2:=(mem_Icc.mp (mem_inter.mp hx).1).2
   have hh₀:1≤x:=(mem_Icc.mp (mem_inter.mp hx).1).1
   obtain ⟨z,_,he⟩:=mem_image.mp hy
   change l+z=x at he
   omega
 have hBTF:Disjoint (B∪T) F:=by
   rw [disjoint_left]
   intro y hy hf
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hf
   rcases mem_union.mp hy with hb | ht
   · change _ ∈ Icc 1 (2*P.card-2) ∩ R P at hb
     have hh:n+x≤2*P.card-2:=(mem_Icc.mp (mem_inter.mp hb).1).2
     omega
   · obtain ⟨p,hp,he⟩:=mem_image.mp ht
     have heq:x+(n-l)=p:=by omega
     exact (mem_filter.mp hx).2 (heq.symm ▸ hp)
 have hBTFE:Disjoint (B∪T∪F) E:=by
   rw [disjoint_left]
   intro y hy he
   obtain ⟨he₁,he₂,_,he₄⟩:=hE _ he
   rcases mem_union.mp hy with hy | hf
   · rcases mem_union.mp hy with hb | ht
     · change _ ∈ Icc 1 (2*P.card-2) ∩ R P at hb
       have h:y≤2*P.card-2:=(mem_Icc.mp (mem_inter.mp hb).1).2
       omega
     · obtain ⟨p,hp,rfl⟩:=mem_image.mp ht
       exact he₄ _ hp rfl
   · obtain ⟨x,_,rfl⟩:=mem_image.mp hf
     omega
 have hsub:=card_le_card (union_subset (union_subset (union_subset hB hT) hF) hE')
 rwa [card_union_of_disjoint hBTFE,card_union_of_disjoint hBTF,card_union_of_disjoint hBT,
   card_image_of_injective _ (add_right_injective _),
   card_image_of_injective _ (add_right_injective _)] at hsub
def local_translation_enough {P Q E:Finset ℕ} {l n:ℕ}
   (hl:2*P.card≤l) (hn:l<n) (hmax:∀ x∈P,x<l)
   (hrep:∀ x∈Q,n+x∈R (insert l P))
   (hE:∀ e∈E, 2*P.card-2<e ∧ e<n ∧ e∈R (insert l P) ∧ ∀ p∈P,e≠l+p)
   (hEnough:(lowMissing P).card≤(failedTranslations P Q (n-l)).card+E.card) :
   3*(insert l P).card-5≤(R (insert l P)).card:=by
 have h:=local_translation_count hl hn hmax hrep hE
 have hc:=lowSums_card_add_missing P
 have hnot:l∉P:=fun mem => (lt_irrefl l) (hmax l mem)
 rw [card_insert_of_notMem hnot]
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
end OMA.FL.S2
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL
open Finset
def high_odd_flip_full {P:Finset ℕ} (hP:3 ≤ P.card) (h0:0 ∈ P) (h1:1 ∈ P)
   (hmax:∀ x ∈ P, x < 2*P.card-2) (hc:2*P.card-1 ∉ R P) :
   ∀ x, 2 ≤ x → x ≤ 2*P.card-3 → (x ∈ P ↔ 2*P.card-1-x ∉ P):=by
 let c:=2*P.card-1
 let F:=P.erase 0 |>.erase 1
 have hF:F.card=P.card-2:=by
   dsimp [F]
   rw [card_erase_of_mem (mem_erase.mpr ⟨by decide,h1⟩),card_erase_of_mem h0]
   omega
 have hloc:∀ y ∈ F, y∈P ∧ 2≤y ∧ y≤c-2:=by
   intro y hy
   change y ∈ (P.erase 0).erase 1 at hy
   obtain ⟨hyn1,hy⟩:=mem_erase.mp hy
   obtain ⟨hyn0,hy⟩:=mem_erase.mp hy
   have hm:=hmax y hy
   exact ⟨hy,by omega,by dsimp [c]; omega⟩
 have hinj:Set.InjOn (foldAt c) (F:Set ℕ):=by
   apply (foldAt_injOn hc).mono
   intro x hx
   obtain ⟨hm,_,hhi⟩:=hloc x hx
   exact mem_filter.mpr ⟨hm,by omega⟩
 have heq:F.image (foldAt c) = Icc 2 (c/2):=by
   apply eq_of_subset_of_card_le
   · intro x hx
     obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
     obtain ⟨_,hl,hhi⟩:=hloc y hy
     exact mem_Icc.mpr ⟨le_min hl (by omega),foldAt_le_half (by omega)⟩
   · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
     dsimp [c]
     omega
 intro x hxl hxh
 have hp:x ∈ P ∨ c-x ∈ P:=by
   have hxm:foldAt c x ∈ Icc 2 (c/2) :=
     mem_Icc.mpr ⟨le_min hxl (by dsimp [c]; omega),foldAt_le_half (by dsimp [c]; omega)⟩
   rw [← heq] at hxm
   obtain ⟨y,hy,he⟩:=mem_image.mp hxm
   obtain ⟨hyP,_,hh⟩:=hloc y hy
   rcases foldAt_eq_or_sum (by dsimp [c]; omega) (by omega) he.symm with hi | hi
   · exact Or.inl (hi ▸ hyP)
   · exact Or.inr ((show c-x=y by dsimp [c] at *; omega) ▸ hyP)
 constructor
 · intro hx hy
   exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by dsimp [c]; omega,by dsimp [c]; omega⟩)
 · exact hp.resolve_right
end OMA.FL
namespace OMA.FL.S2
open Finset
end OMA.FL.S2
namespace OMA.FL.B2
open Finset OMA.FL
section
variable {A:Finset ℕ} {l:ℕ}
end
end OMA.FL.B2
namespace OMA.FL.B2
open Finset OMA.FL
section
variable {A:Finset ℕ} {l:ℕ}
end
end OMA.FL.B2
namespace OMA.FL
open Finset B2
end OMA.FL
namespace OMA.FL
open Finset B2
namespace InvEvenCtx
variable {A:Finset ℕ} {l:ℕ} (H:InvEvenCtx A l)
end InvEvenCtx
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
def only_two_low_of_even_double_missing {P:Finset ℕ}
   (hp:8 ≤ P.card) (hm:∀ x ∈ P, x < 2*P.card-2)
   (hhead:P.filter (· ≤ 5)={0,1,3,5}) (h79:7 ∈ P ∨ 9 ∈ P)
   (hM:2*P.card+2 ∉ R P) (hM2:2*P.card+4 ∉ R P) :
   lowMissing P ⊆ {2}:=by
 let k:=P.card+1
 have hk:9 ≤ k:=by omega
 have hB (x:ℕ) (hx:x ∈ P):x ≤ 2*k-5:=by
   have:=hm x hx
   omega
 have hsmall (x:ℕ) (hx:x ∈ ({0,1,3,5}:Finset ℕ)):x ∈ P:=by
   rw [← hhead] at hx
   exact (mem_filter.mp hx).1
 have hlo:({0,1,3}:Finset ℕ)⊆P:=by
   intro x hx
   apply hsmall
   simp only [mem_insert,mem_singleton] at hx ⊢
   omega
 have h0:=hsmall 0 (by decide)
 have h1:=hsmall 1 (by decide)
 have h3:=hsmall 3 (by decide)
 have h5:=hsmall 5 (by decide)
 have hset:P ∩ Icc 5 (2*k-5) = P \ ({0,1,3}:Finset ℕ):=by
   ext x
   simp only [mem_inter,mem_Icc,mem_sdiff,mem_insert,mem_singleton,not_or]
   constructor
   · rintro ⟨hx,hx5,hxL⟩
     exact ⟨hx,by omega,by omega,by omega⟩
   · rintro ⟨hx,hx0,hx1,hx3⟩
     refine ⟨hx,?_,hB x hx⟩
     by_contra! h
     have hmem:x ∈ P.filter (· ≤ 5):=mem_filter.mpr ⟨hx,by omega⟩
     rw [hhead] at hmem
     simp only [mem_insert,mem_singleton] at hmem
     omega
 have hcard:(P ∩ Icc 5 (2*k-5)).card=k-4:=by
   rw [hset,card_sdiff_of_subset hlo,show ({0,1,3}:Finset ℕ).card=3 by decide]
   omega
 have hforbid:5+(2*k-5) ∉ R P:=by
   rw [show 5+(2*k-5)=2*P.card+2 by omega]
   exact hM
 have hpairs (x y:ℕ) (hx:5 ≤ x ∧ x ≤ 2*k-5) (hy:5 ≤ y ∧ y ≤ 2*k-5)
     (hs:x+y=2*k):x ∈ P ∨ y ∈ P :=
   no_sum_saturated_pair hforbid (by omega) (mem_Icc.mpr hx) (mem_Icc.mpr hy) (by omega)
 have hmemb:k ∈ P:=(hpairs k k (by omega) (by omega) (by omega)).elim id id
 have hd (j:ℕ) (hj:5 ≤ k-2*j):k-2*j ∈ P:=by
   induction j with
   | zero => simpa using hmemb
   | succ j ih =>
     let x:=k-2*j
     let y:=2*k+2-x
     have hx:x ∈ P:=ih (by omega)
     have hy:y ∉ P:=by
       intro hm'
       exact hM2 (mem_R.mpr ⟨x,hx,y,hm',by dsimp [x,y]; omega,by dsimp [x,y]; omega⟩)
     have hxy:=hpairs (k-2*(j+1)) y (by omega) (by dsimp [x,y]; omega) (by dsimp [x,y]; omega)
     exact hxy.resolve_right hy
 have hr (x:ℕ) (hx:5 ≤ x) (hx':x ≤ k) (hpar:x%2=k%2):x ∈ P:=by
   have h:=hd ((k-x)/2) (by omega)
   rwa [show k-2*((k-x)/2)=x by omega] at h
 have hnear:k-1 ∈ P ∨ k+1 ∈ P:=hpairs (k-1) (k+1) (by omega) (by omega) (by omega)
 obtain ⟨e,he,heP⟩:∃ e, (e=k-1 ∨ e=k+1) ∧ e ∈ P:=by
   rcases hnear with h | h
   · exact ⟨_,Or.inl rfl,h⟩
   · exact ⟨_,Or.inr rfl,h⟩
 intro s hs
 simp only [lowMissing,mem_sdiff,mem_Icc,mem_singleton] at hs ⊢
 obtain ⟨⟨hs1,hsL⟩,hsR⟩:=hs
 by_contra hne
 apply hsR
 have hsum (x y:ℕ) (hx:x ∈ P) (hy:y ∈ P) (hxy:x≠y) (hh:x+y=s):s ∈ R P :=
   mem_R.mpr ⟨x,hx,y,hy,hxy,hh⟩
 by_cases hkodd:k%2=1
 · have ho (x:ℕ) (hxo:x%2=1) (hxK:x ≤ k):x ∈ P:=by
     by_cases h5':5 ≤ x
     · exact hr x h5' hxK (by omega)
     · have h:x=1 ∨ x=3:=by omega
       rcases h with rfl | rfl <;> assumption
   by_cases hsOdd:s%2=1
   · by_cases hsK:s ≤ k
     · exact hsum 0 s h0 (ho s hsOdd hsK) (by omega) (by omega)
     · exact hsum e (s-e) heP (ho _ (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega))
         (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega)
   · by_cases hsK:s ≤ k+1
     · exact hsum 1 (s-1) h1 (ho _ (by omega) (by omega)) (by omega) (by omega)
     · exact hsum k (s-k) hmemb (ho _ (by omega) (by omega)) (by omega) (by omega)
 · have hk10:10 ≤ k:=by omega
   have heven (x:ℕ) (hx:6 ≤ x) (hx':x ≤ k) (hpar:x%2=0):x ∈ P :=
     hr x (by omega) hx' (by omega)
   by_cases hsOdd:s%2=1
   · by_cases hs5:s ≤ 5
     · have h:s=1 ∨ s=3 ∨ s=5:=by omega
       rcases h with rfl | rfl | rfl
       · exact hsum 0 1 h0 h1 (by decide) rfl
       · exact hsum 0 3 h0 h3 (by decide) rfl
       · exact hsum 0 5 h0 h5 (by decide) rfl
     · by_cases hsK:s ≤ k+1
       · exact hsum 1 (s-1) h1 (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)
       · by_cases hsK':s ≤ k+5
         · exact hsum 5 (s-5) h5 (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)
         · exact hsum e (s-e) heP (heven _ (by rcases he with h|h <;> omega)
             (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega))
             (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega)
   · by_cases hs12:s ≤ 12
     · have h:s=4 ∨ s=6 ∨ s=8 ∨ s=10 ∨ s=12:=by omega
       rcases h with rfl | rfl | rfl | rfl | rfl
       · exact hsum 1 3 h1 h3 (by decide) rfl
       · exact hsum 1 5 h1 h5 (by decide) rfl
       · exact hsum 3 5 h3 h5 (by decide) rfl
       · exact hsum 0 10 h0 (heven _ (by omega) (by omega) (by omega)) (by decide) rfl
       · rcases h79 with h | h
         · exact hsum 5 7 h5 h (by decide) rfl
         · exact hsum 3 9 h3 h (by decide) rfl
     · by_cases hh:s ≤ k+6
       · exact hsum 6 (s-6) (heven _ (by omega) (by omega) (by omega))
           (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)
       · exact hsum k (s-k) hmemb (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
private def odd_prefix_low {P:Finset ℕ} (hp:8  ≤  P.card) (h0:0  ∈  P)
   (hmax:∀ x  ∈  P, x < 2*P.card-2)
   (hodd:∀ x  ∈  P, 0 < x → x%2=1):lowMissing P⊆{2}:=by
 let T:=(range (P.card-1)).image (fun i => 2*i+1)
 have ht (x:ℕ):x ∈ T ↔ ∃ i<P.card-1,x=2*i+1:=by simp [T,eq_comm]
 have hsub:P⊆insert 0 T:=by
   intro x hx
   by_cases h:x=0
   · exact mem_insert.mpr (Or.inl h)
   have hm:=hmax x hx
   have he:=hodd x hx (by omega)
   exact mem_insert_of_mem ((ht x).mpr ⟨x/2,by omega,by omega⟩)
 have hc:T.card=P.card-1:=by
   dsimp [T]
   rw [card_image_of_injective _ (show Function.Injective (fun i:ℕ => 2*i+1) from by
     intro a b h
     change 2*a+1=2*b+1 at h
     omega),card_range]
 have h0T:0∉T:=by
   intro hx
   obtain ⟨i,_,hi⟩:=(ht _).mp hx
   omega
 have heq:insert 0 T=P:=(eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem h0T,hc]; omega)).symm
 have odd_mem (x:ℕ) (hxp:0<x) (hxu:x ≤ 2*P.card-3) (hx:x%2=1):x ∈ P:=by
   rw [←heq]
   exact mem_insert_of_mem ((ht x).mpr ⟨x/2,by omega,by omega⟩)
 intro x hx
 by_contra he
 have hne:x≠2:=by simpa using he
 obtain ⟨hxp,hxu,hxn⟩:=lowMissing_facts hx
 apply hxn
 by_cases ho:x%2=1
 · exact mem_R.mpr ⟨0,h0,x,odd_mem x hxp (by omega) ho,by omega,by omega⟩
 exact mem_R.mpr ⟨1,odd_mem _ (by decide) (by omega) (by decide),
   x-1,odd_mem _ (by omega) (by omega) (by omega),by omega,by omega⟩
private def some_four_pair {P:Finset ℕ} (hp:8 ≤ P.card)
   (hmax:∀ x ∈ P,x<2*P.card-2) (hhead:P.filter (· ≤ 5)={0,1,3,5})
   (hn:2*P.card ∉ R P):2*P.card-4 ∈ P:=by
 have h4n:4∉P:=fun h => (by decide:(4:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
 have h0:0 ∈ P:=(mem_filter.mp (hhead.symm ▸ (by decide:(0:ℕ) ∈ {0,1,3,5}))).1
 have h1:1 ∈ P:=(mem_filter.mp (hhead.symm ▸ (by decide:(1:ℕ) ∈ {0,1,3,5}))).1
 have h2n:2∉P:=fun h => (by decide:(2:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
 let v:=2*P.card-3
 have he:P∩Icc 3 v=(P.erase 0).erase 1:=by
   ext x
   simp only [mem_inter,mem_Icc,mem_erase]
   constructor
   · rintro ⟨hx,hx₁,hx₂⟩
     exact ⟨by omega,by omega,hx⟩
   · rintro ⟨hx₁,hx₀,hx⟩
     have hn2:x≠2:=fun he => h2n (he ▸ hx)
     have hxu:=hmax x hx
     exact ⟨hx,by omega,by dsimp [v]; omega⟩
 have hc:(P∩Icc 3 v).card=P.card-2:=by
   rw [he,card_erase_of_mem (mem_erase.mpr ⟨by decide,h1⟩),card_erase_of_mem h0]
   omega
 have hh:=no_sum_saturated_pair (u:=3) (v:=v) (x:=4) (y:=2*P.card-4)
   (A:=P) (by simpa only [show 3+v=2*P.card by dsimp [v]; omega] using hn)
   (by rw [hc]; dsimp [v]; omega)
   (mem_Icc.mpr ⟨by decide,by dsimp [v]; omega⟩)
   (mem_Icc.mpr ⟨by omega,by dsimp [v]; omega⟩) (by dsimp [v]; omega)
 exact hh.resolve_left h4n
def local_P16_large {P:Finset ℕ} {l:ℕ} (hp:8 ≤ P.card)
   (hmax:∀ x ∈ P,x<2*P.card-2) (hden:DensePrefix P) (hl:2*P.card ≤ l)
   (hhead:P.filter (· ≤ 5)={0,1,3,5}) (h79:7 ∈ P ∨ 9 ∈ P) :
   3*(insert l P).card-5 ≤ (R (insert l P)).card:=by
 have hp':∀ a ∈ P,a<l:=fun a ha => by have:=hmax a ha; omega
 have hlP:l∉P:=fun h => (lt_irrefl l) (hp' _ h)
 have head_mem {x:ℕ} (hx:x ∈ ({0,1,3,5}:Finset ℕ)):x ∈ P :=
   (mem_filter.mp (hhead.symm ▸ hx)).1
 have h0:=head_mem (x:=0) (by decide)
 have h1:=head_mem (x:=1) (by decide)
 have h3:=head_mem (x:=3) (by decide)
 have h5:=head_mem (x:=5) (by decide)
 have h2n:2∉P:=fun h => (by decide:(2:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
 have h4n:4∉P:=fun h => (by decide:(4:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
 let p:=P.card
 let M:=lowMissing P
 have h2m:2 ∈ M:=by
   apply mem_sdiff.mpr
   refine ⟨mem_Icc.mpr ⟨by decide,by omega⟩,?_⟩
   intro he
   obtain ⟨a,ha,b,hb,hne,hs⟩:=mem_R.mp he
   have hna:a≠2:=fun e => h2n (e ▸ ha)
   have hnb:b≠2:=fun e => h2n (e ▸ hb)
   omega
 have low (x:ℕ) (hx:x ∈ M) (hne:x≠2):14 ≤ x:=by
   obtain ⟨hxp,hxu,hxn⟩:=lowMissing_facts hx
   have he:=missing_even hden hxn hxu
   by_contra! h
   have hc:x=4 ∨ x=6 ∨ x=8 ∨ x=10 ∨ x=12:=by omega
   apply hxn
   rcases hc with rfl | rfl | rfl | rfl | rfl
   · exact mem_R.mpr ⟨1,h1,3,h3,by decide,by decide⟩
   · exact mem_R.mpr ⟨1,h1,5,h5,by decide,by decide⟩
   · exact mem_R.mpr ⟨3,h3,5,h5,by decide,by decide⟩
   · rcases h79 with h7 | h9
     · exact mem_R.mpr ⟨3,h3,7,h7,by decide,by decide⟩
     · exact mem_R.mpr ⟨1,h1,9,h9,by decide,by decide⟩
   · rcases h79 with h7 | h9
     · exact mem_R.mpr ⟨5,h5,7,h7,by decide,by decide⟩
     · exact mem_R.mpr ⟨3,h3,9,h9,by decide,by decide⟩
 by_cases hbig:3 ≤ M.card
 · have he:(M.erase 2).Nonempty:=card_pos.mp (by rw [card_erase_of_mem h2m]; omega)
   let c:=(M.erase 2).min' he
   have hcE:c ∈ M.erase 2:=min'_mem _ _
   have hc:=mem_of_mem_erase hcE
   have hc₁₄:=low c hc (ne_of_mem_erase hcE)
   have hsec:(M.filter (·<c)).card=1:=by
     have hs:M.filter (·<c)={2}:=by
       ext x
       simp only [mem_filter,mem_singleton]
       constructor
       · rintro ⟨hx,hxc⟩
         by_contra h
         exact (not_lt_of_ge (min'_le (M.erase 2) x (mem_erase.mpr ⟨h,hx⟩))) hxc
       · rintro rfl
         exact ⟨h2m,by omega⟩
     rw [hs,card_singleton]
   exact local_strong_threshold hden h0 hl hlP hmax hc hsec (Or.inl ⟨hbig,by omega⟩)
 have extra (E:Finset ℕ) (hcard:M.card ≤ E.card)
     (hE:∀ e ∈ E,2*p-2<e ∧ e ∈ R P ∧ ∀ x ∈ P,e≠l+x) :
     3*(insert l P).card-5 ≤ (R (insert l P)).card:=by
   have hn:=(insert l E).max'_mem (by simp)
   let n:=(insert l E).max' (by simp)+1
   have hnl:l<n:=by
     have hle:=le_max' (insert l E) l (mem_insert_self _ _)
     dsimp [n]
     omega
   apply local_translation_enough (E:=E) (Q:=∅) hl hnl hp' (by simp)
   · intro e he
     obtain ⟨hlo,hrep,hneq⟩:=hE e he
     have hle:=le_max' (insert l E) e (mem_insert_of_mem he)
     exact ⟨hlo,by dsimp [n]; omega,R_mono (subset_insert _ _) hrep,hneq⟩
   · have hempty:failedTranslations P ∅ (n-l)=∅:=by simp [failedTranslations]
     simpa [hempty] using hcard
 have only (e:ℕ) (hm:M.card ≤ 1) (he:2*p-2<e) (hr:e ∈ R P)
     (hneq:∀ x ∈ P,e≠l+x):3*(insert l P).card-5 ≤ (R (insert l P)).card:=by
   apply extra {e} (by rwa [card_singleton])
   intro x hx
   rw [mem_singleton.mp hx]
   exact ⟨he,hr,hneq⟩
 have two (e f:ℕ) (hne:e≠f)
     (he:2*p-2<e) (hE:e ∈ R P) (he':∀ x ∈ P,e≠l+x)
     (hf:2*p-2<f) (hF:f ∈ R P) (hf':∀ x ∈ P,f≠l+x) :
     3*(insert l P).card-5 ≤ (R (insert l P)).card:=by
   apply extra {e,f} (by rw [card_pair hne]; omega)
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl
   · exact ⟨he,hE,he'⟩
   · exact ⟨hf,hF,hf'⟩
 have no_shift₂ {e:ℕ} (he:e=l+2):∀ x ∈ P,e≠l+x:=by
   intro x hx h
   exact h2n (by rwa [show 2=x by omega])
 have no_shift₄ {e:ℕ} (he:e=l+4):∀ x ∈ P,e≠l+x:=by
   intro x hx h
   exact h4n (by rwa [show 4=x by omega])
 have before {e:ℕ} (he:e<l):∀ x ∈ P,e≠l+x:=by intros; omega
 by_cases hc:2*p-1 ∈ R P
 · by_cases hms:M.card ≤ 1
   · exact only _ hms (by omega) hc (before (by omega))
   by_cases hl0:l=2*p
   · by_cases hR₂:2*p+2 ∈ R P
     · exact two _ _ (by omega) (by omega) hc (before (by omega))
         (by omega) hR₂ (no_shift₂ (by omega))
     by_cases hR₄:2*p+4 ∈ R P
     · exact two _ _ (by omega) (by omega) hc (before (by omega))
         (by omega) hR₄ (no_shift₄ (by omega))
     have hsub:=only_two_low_of_even_double_missing hp hmax hhead h79 hR₂ hR₄
     have hcc:=card_le_card hsub
     change M.card ≤ ({2}:Finset ℕ).card at hcc
     rw [card_singleton] at hcc
     omega
   by_cases hr:2*p ∈ R P
   · exact two _ _ (by omega) (by omega) hc (before (by omega))
       (by omega) hr (before (by omega))
   have hv:2*p-4 ∈ P:=some_four_pair hp hmax hhead hr
   by_cases hl1:l=2*p+1
   · rcases h79 with h7 | h9
     · have hE:2*p+3 ∈ R P:=mem_R.mpr ⟨2*p-4,hv,7,h7,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
       exact two _ _ (by omega) (by omega) hc (before (by omega)) (by omega) hE (no_shift₂ (by omega))
     · have hE:2*p+5 ∈ R P:=mem_R.mpr ⟨2*p-4,hv,9,h9,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
       exact two _ _ (by omega) (by omega) hc (before (by omega)) (by omega) hE (no_shift₄ (by omega))
   have hE:2*p+1 ∈ R P:=mem_R.mpr ⟨2*p-4,hv,5,h5,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
   exact two _ _ (by omega) (by omega) hc (before (by omega)) (by omega) hE (before (by omega))
 have hflip:=high_odd_flip_full (by omega) h0 h1 hmax hc
 have hv:2*p-3 ∈ P:=by
   rw [show 2*p-3=2*p-1-2 by omega]
   apply (hflip _ (by omega) (by dsimp [p] at *; omega)).2
   change 2*p-1-(2*p-1-2)∉P
   rwa [show 2*p-1-(2*p-1-2)=2 by dsimp [p] at *; omega]
 have hu:2*p-5 ∈ P:=by
   rw [show 2*p-5=2*p-1-4 by omega]
   apply (hflip _ (by dsimp [p] at *; omega) (by dsimp [p] at *; omega)).2
   change 2*p-1-(2*p-1-4)∉P
   rwa [show 2*p-1-(2*p-1-4)=4 by dsimp [p] at *; omega]
 have hr₀:2*p ∈ R P:=mem_R.mpr ⟨2*p-5,hu,5,h5,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
 have hr₂:2*p+2 ∈ R P:=mem_R.mpr ⟨2*p-3,hv,5,h5,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
 have hr₄:2*p+4 ∈ R P:=by
   rcases h79 with h7 | h9
   · exact mem_R.mpr ⟨2*p-3,hv,7,h7,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
   · exact mem_R.mpr ⟨2*p-5,hu,9,h9,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
 by_cases hl3:2*p+3 ≤ l
 · exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hr₂ (before (by omega))
 by_cases hl2:l=2*p+2
 · exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hr₄ (no_shift₂ (by omega))
 by_cases hl0:l=2*p
 · exact two _ _ (by omega) (by omega) hr₂ (no_shift₂ (by omega)) (by omega) hr₄ (no_shift₄ (by omega))
 have hLe:l=2*p+1:=by omega
 by_cases h6:6 ∈ P
 · have hE:2*p+3 ∈ R P:=mem_R.mpr ⟨2*p-3,hv,6,h6,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
   exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hE (no_shift₂ (by omega))
 by_cases h8:8 ∈ P
 · have hE:2*p+3 ∈ R P:=mem_R.mpr ⟨2*p-5,hu,8,h8,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
   exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hE (no_shift₂ (by omega))
 let E:=P.filter (fun x => 0<x ∧ x%2=0)
 by_cases hEN:E.Nonempty
 · let e:=E.min' hEN
   have heE:e ∈ E:=min'_mem _ _
   obtain ⟨heP,hep,heeven⟩:=mem_filter.mp heE
   have he10:10 ≤ e:=by
     by_contra! h
     have hc:e=2 ∨ e=4 ∨ e=6 ∨ e=8:=by omega
     rcases hc with h | h | h | h
     · exact h2n (h ▸ heP)
     · exact h4n (h ▸ heP)
     · exact h6 (h ▸ heP)
     · exact h8 (h ▸ heP)
   have hEn:e-4∉P:=by
     intro h
     have hm:e-4 ∈ E:=mem_filter.mpr ⟨h,by omega,by omega⟩
     have:=min'_le E (e-4) hm
     omega
   have heR:2*p-3+e ∈ R P:=mem_R.mpr ⟨2*p-3,hv,e,heP,by
     intro h
     have:=heeven
     dsimp [p] at *
     omega,rfl⟩
   apply two (2*p) (2*p-3+e) (by dsimp [p] at *; omega) (by omega) hr₀ (before (by omega))
     (by dsimp [p] at *; omega) heR
   intro x hx he
   exact hEn (by rwa [show e-4=x by dsimp [p] at *; omega])
 have hodd:∀ x ∈ P,0<x → x%2=1:=by
   intro x hx hxp
   by_contra! h
   exact hEN ⟨x,mem_filter.mpr ⟨hx,hxp,by omega⟩⟩
 have hsub:=odd_prefix_low hp h0 hmax hodd
 have hcc:=card_le_card hsub
 change M.card ≤ ({2}:Finset ℕ).card at hcc
 rw [card_singleton] at hcc
 exact only _ hcc (by omega) hr₀ (before (by omega))
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
private def p16Base:Finset ℕ:={0,1,3,5}
private def p16_small_rows₆ :
   ∀ B ∈ powersetCard 2 (Icc 6 9), 7 ∈ B ∨ 9 ∈ B →
   (R (p16Base∪B)).card≥10 ∧
   ∀ l ∈ Icc 12 17, 16 ≤ (R (insert l (p16Base∪B))).card:=by decide +kernel
private def p16_small_rows₇ :
   ∀ B ∈ powersetCard 3 (Icc 6 11), 7 ∈ B ∨ 9 ∈ B →
   (R (p16Base∪B)).card≥12 ∧
   ∀ l ∈ Icc 14 21, 19 ≤ (R (insert l (p16Base∪B))).card:=by decide +kernel
private def many_above {P:Finset ℕ} {l b:ℕ}
   (hmax:∀ x ∈ P,x ≤ b) (hl:b<l) (hlR:2*b-1<l) :
   (R P).card+P.card ≤ (R (insert l P)).card:=by
 let T:=P.image (l+·)
 have hT:T⊆R (insert l P):=by
   intro x hx
   obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
   exact mem_R.mpr ⟨l,mem_insert_self _ _,a,mem_insert_of_mem ha,by have:=hmax a ha; omega,rfl⟩
 have hTcard:T.card=P.card:=card_image_of_injective _ (add_right_injective _)
 have hd:Disjoint (R P) T:=by
   rw [disjoint_left]
   intro x hx ht
   obtain ⟨a,ha,b',hb',hne,hx⟩:=mem_R.mp hx
   have ha':=hmax a ha
   have hb'':=hmax b' hb'
   obtain ⟨z,hz,he⟩:=mem_image.mp ht
   change l+z=x at he
   omega
 have hh:=card_le_card (union_subset (R_mono (subset_insert l P)) hT)
 rwa [card_union_of_disjoint hd,hTcard] at hh
private def local_p16_small {P:Finset ℕ} {l:ℕ}
   (hp:P.card=6 ∨ P.card=7) (hmax:∀ x ∈ P,x<2*P.card-2)
   (hl:2*P.card ≤ l) (hhead:P.filter (· ≤ 5)=p16Base) (h79:7 ∈ P ∨ 9 ∈ P) :
   3*(insert l P).card-5 ≤ (R (insert l P)).card:=by
 let B:=P.filter (6 ≤ ·)
 have hBcard:B.card=P.card-4:=by
   have hC:=card_filter_add_card_filter_not (s:=P) (· ≤ 5)
   have he:P.filter (fun x => ¬x ≤ 5)=B:=by
     ext x
     simp only [B,mem_filter]
     exact and_congr_right (fun _ => by omega)
   rw [hhead,he,show p16Base.card=4 by decide] at hC
   omega
 have hEq:p16Base∪B=P:=by
   rw [←hhead]
   ext x
   simp only [B,mem_union,mem_filter]
   constructor
   · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
   · intro hx
     by_cases hb:x ≤ 5
     · exact Or.inl ⟨hx,hb⟩
     · exact Or.inr ⟨hx,by omega⟩
 have hB79:7 ∈ B ∨ 9 ∈ B:=by
   rcases h79 with h7 | h9
   · exact Or.inl (mem_filter.mpr ⟨h7,by decide⟩)
   · exact Or.inr (mem_filter.mpr ⟨h9,by decide⟩)
 have hb:B⊆Icc 6 (2*P.card-3):=by
   intro x hx
   obtain ⟨hx,hx'⟩:=mem_filter.mp hx
   exact mem_Icc.mpr ⟨hx',by have:=hmax x hx; omega⟩
 have hlP:l∉P:=fun h => by have:=hmax l h; omega
 have hcount:=card_insert_of_notMem hlP
 by_cases hlarge:l>4*P.card-7
 · have hR:2*P.card-2 ≤ (R P).card:=by
     rcases hp with h6 | h7
     · have hB:B ∈ powersetCard 2 (Icc 6 9):=mem_powersetCard.mpr
         ⟨by simpa only [h6] using hb,by omega⟩
       have h:=(p16_small_rows₆ B hB hB79).1
       rw [hEq] at h
       omega
     · have hB:B ∈ powersetCard 3 (Icc 6 11):=mem_powersetCard.mpr
         ⟨by simpa only [h7] using hb,by omega⟩
       have h:=(p16_small_rows₇ B hB hB79).1
       rw [hEq] at h
       omega
   have h:=many_above (P:=P) (b:=2*P.card-3) (l:=l) (by
     intro x hx
     have:=hmax x hx
     omega) (by omega) (by omega)
   omega
 rcases hp with h6 | h7
 · have hB:B ∈ powersetCard 2 (Icc 6 9):=mem_powersetCard.mpr
     ⟨by simpa only [h6] using hb,by omega⟩
   have h:=(p16_small_rows₆ B hB hB79).2 l (mem_Icc.mpr ⟨by omega,by omega⟩)
   rw [hEq] at h
   omega
 · have hB:B ∈ powersetCard 3 (Icc 6 11):=mem_powersetCard.mpr
     ⟨by simpa only [h7] using hb,by omega⟩
   have h:=(p16_small_rows₇ B hB hB79).2 l (mem_Icc.mpr ⟨by omega,by omega⟩)
   rw [hEq] at h
   omega
def p16:P16:=by
 intro A l hk hA hd hh hn
 let P:=A.erase l
 obtain ⟨hden,h0,hl,hmax⟩:=dense_data (by omega) hA hd
 change DensePrefix P at hden
 change 2*P.card ≤ l at hl
 have hc:P.card+1=A.card:=by dsimp [P]; rw [card_erase_of_mem hA.2.1]; omega
 have hl₁:12 ≤ l:=by omega
 have hphead:P.filter (· ≤ 5)={0,1,3,5}:=by
   rw [←hh]
   ext x
   simp only [P,mem_filter,mem_erase]
   constructor
   · rintro ⟨⟨_,hx⟩,hxu⟩
     exact ⟨hx,hxu⟩
   · rintro ⟨hx,hxu⟩
     exact ⟨⟨by omega,hx⟩,hxu⟩
 have h79:7 ∈ P ∨ 9 ∈ P:=by
   by_contra! hn' 
   obtain ⟨h7n,h9n⟩:=hn'
   let T:Finset ℕ:={0,1,3,5,6,8}
   have hT:(P.filter (·<10))⊆T:=by
     intro x hx
     obtain ⟨hx,hxu⟩:=mem_filter.mp hx
     by_cases h5:x ≤ 5
     · have ht:x ∈ P.filter (· ≤ 5):=mem_filter.mpr ⟨hx,h5⟩
       rw [hphead] at ht
       simp only [T,mem_insert,mem_singleton] at ht ⊢
       omega
     have hx7:x≠7:=fun e => h7n (e ▸ hx)
     have hx9:x≠9:=fun e => h9n (e ▸ hx)
     simp only [T,mem_insert,mem_singleton]
     omega
   have hTcard:T.card=6:=by decide
   have hPe:P.filter (·<10)=T:=eq_of_subset_of_card_le hT (by
     rw [hTcard]
     exact hden 5 (by decide) (by omega))
   have hfinal:A.filter (· ≤ 8)=T:=by
     ext x
     constructor
     · intro hx
       obtain ⟨hx,hxu⟩:=mem_filter.mp hx
       rw [←hPe]
       exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,hx⟩,by omega⟩
     · intro hx
       have hxu:x ≤ 8:=by simp only [T,mem_insert,mem_singleton] at hx; omega
       have hy:=(mem_filter.mp (hPe.symm ▸ hx)).1
       exact mem_filter.mpr ⟨mem_of_mem_erase hy,hxu⟩
   exact hn hfinal
 rw [←insert_erase hA.2.1]
 change 3*(insert l P).card-5 ≤ (R (insert l P)).card
 by_cases hbig:8 ≤ P.card
 · exact local_P16_large hbig hmax hden hl hphead h79
 exact local_p16_small (by omega) hmax hl hphead h79
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.S_arxiv_2402_01471
def case3cHH2:(∀ (B:Finset ℕ) (m:ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 →
     (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 →
     B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → 3 * B.card - 5 ≤ (restrictedSumset B).card):=by
 intro B m hk h0 hm hmax hg hd hdiam h5 h8
 exact p16 B m hk ⟨h0,hm,hmax,hg⟩ ⟨hd,hdiam⟩ h5 h8
end OMA.FL.S2
theorem sub_H2:OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1.H2:=OMA.FL.S2.case3cHH2
end
section
namespace OMA.S_arxiv_2402_01471
end OMA.S_arxiv_2402_01471
namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def Gen5 (X:Finset ℕ):Prop:=∀ x ∈ X, 4 ≤ (X.filter (· < x)).card → x ∈ R (X.erase 0)
def P6_31:Prop :=
 ∀ (A:Finset ℕ) (l a₁ a₂ a₃ a₄ a₆:ℕ), 8 ≤ A.card → Normal A l → A12 A a₁ a₂ →
   a₃ ∈ A → (A.filter (· < a₃)).card = 3 → a₄ ∈ A → (A.filter (· < a₄)).card = 4 →
   a₆ ∈ A → (A.filter (· < a₆)).card = 6 → (2 ≤ a₁ ∨ a₁ = 1 ∧ 4 ≤ a₂) →
   a₃ = a₁ + a₂ → a₄ = a₁ + a₃ → Gen5 A → Gen5 ((A.erase 0).image (· - a₁)) →
   Gen5 (((A.erase 0).erase a₁).image (· - a₂)) →
   (a₆ = 3 * a₁ + a₂ ∧ A.filter (fun x => a₁ ≤ x ∧ x ≤ a₆) = {2, 3, 5, 7, 8, 9}) ∨
     (a₆ = 2 * a₁ + 2 * a₂ ∧ 3 * A.card - 7 ≤ (R A).card)
def Claim3:Prop :=
 ∀ (A:Finset ℕ) (l a₁ a₂ a₃ a₄:ℕ), Ctx6 A l a₁ a₂ a₃ a₄ → NF A l a₁ a₂ a₃ a₄ →
   2 * A.card + a₃ ≤ l + 8 → 3 * A.card - 7 ≤ (R A).card
end OMA.FL.S2
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL.S2
open Finset
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def atRank_strict {A:Finset ℕ} {i j:ℕ} (hj:j<A.card) (hij:i<j) :
   atRank A i<atRank A j:=by
 rw [atRank_eq (hij.trans hj),atRank_eq hj]
 exact (entry A).strictMono hij
def exists_atRank {A:Finset ℕ} {x:ℕ} (hx:x ∈ A) :
   ∃ i<A.card, atRank A i=x:=by
 obtain ⟨i,hi⟩:=exists_entry hx
 exact ⟨i.val,i.isLt,by simpa only [atRank_eq i.isLt] using hi⟩
namespace ReflectedCut
variable {A:Finset ℕ} (c:ReflectedCut A)
end ReflectedCut
end OMA.FL.S2
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL
open Finset
def shifted_back_eq {S:Finset ℕ} {u:ℕ} (hu:∀ s ∈ S, u ≤ s) :
   (S.image (· - u)).image (· + u) = S:=by
 ext s
 simp only [image_image, mem_image, Function.comp_apply]
 constructor
 · rintro ⟨x,hx,rfl⟩
   simpa [Nat.sub_add_cancel (hu x hx)] using hx
 · intro hx
   exact ⟨s,hx,Nat.sub_add_cancel (hu s hx)⟩
def translated_sum_card {S:Finset ℕ} {u:ℕ} (hu:∀ s ∈ S, u ≤ s) :
   (R S).card = (R (S.image (· - u))).card:=by
 conv_lhs => rw [← shifted_back_eq hu, R_add_const]
 exact card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
end OMA.FL
namespace OMA.FL.S2
open Finset
def atRank_zero_of_mem {A:Finset ℕ} (h0:0 ∈ A):atRank A 0=0:=by
 obtain ⟨i,hi,he⟩:=exists_atRank h0
 by_cases hiz:i=0
 · simpa only [hiz] using he
 have hlt:=atRank_strict hi (show 0 < i by omega)
 omega
def atRank_max_of_mem {A:Finset ℕ} {L:ℕ} (hL:L ∈ A)
   (hmax:∀ a ∈ A,a ≤ L):atRank A (A.card-1)=L:=by
 obtain ⟨i,hi,he⟩:=exists_atRank hL
 have hk:0 < A.card:=card_pos.mpr ⟨L,hL⟩
 by_cases hij:i=A.card-1
 · simpa only [hij] using he
 have hl:=atRank_strict (A:=A) (show A.card-1 < A.card by omega) (show i < A.card-1 by omega)
 have hu:=hmax _ (atRank_mem (show A.card-1 < A.card by omega))
 omega
def atRank_le_of_le {A:Finset ℕ} {i j:ℕ} (hj:j < A.card) (hij:i ≤ j) :
   atRank A i ≤ atRank A j:=by
 rcases lt_or_eq_of_le hij with h | rfl
 · exact (atRank_strict hj h).le
 · exact le_rfl
def A12_atRank {A:Finset ℕ} (hk:3 ≤ A.card) (h0:0 ∈ A) :
   A12 A (atRank A 1) (atRank A 2):=by
 have hz:=atRank_zero_of_mem h0
 have hp:=atRank_strict (A:=A) (by omega:1 < A.card) (by decide:0<1)
 refine ⟨by omega,atRank_strict (by omega) (by decide),atRank_mem (by omega),atRank_mem (by omega),?_,?_⟩
 · intro x hx hn
   obtain ⟨i,hi,rfl⟩:=exists_atRank hx
   have hip:1 ≤ i:=by
     by_contra! h
     have he:i=0:=by omega
     exact hn (by simpa only [he] using hz)
   exact atRank_le_of_le hi hip
 · intro x hx hn hn₁
   obtain ⟨i,hi,rfl⟩:=exists_atRank hx
   have hip:2 ≤ i:=by
     by_contra! h
     have he:i=0 ∨ i=1:=by omega
     rcases he with he | he
     · exact hn (by simpa only [he] using hz)
     · exact hn₁ (by rw [he])
   exact atRank_le_of_le hi hip
def A12_eq_atRank {A:Finset ℕ} {a₁ a₂:ℕ} (hk:3 ≤ A.card) (h0:0 ∈ A)
   (h:A12 A a₁ a₂):a₁=atRank A 1 ∧ a₂=atRank A 2:=by
 have h':=A12_atRank hk h0
 have h₁:=h.2.2.2.2.1 _ h'.2.2.1 (by have:=h'.1; omega)
 have h₁':=h'.2.2.2.2.1 _ h.2.2.1 (by have:=h.1; omega)
 have he:a₁=atRank A 1:=by omega
 have h₂:=h.2.2.2.2.2 _ h'.2.2.2.1 (by have:=h'.2.1; have:=h'.1; omega)
   (by have:=h'.2.1; omega)
 have h₂':=h'.2.2.2.2.2 _ h.2.2.2.1 (by have:=h.2.1; have:=h.1; omega)
   (by have:=h.2.1; omega)
 exact ⟨he,by omega⟩
namespace ReflectedCut
variable {A:Finset ℕ} (c:ReflectedCut A)
end ReflectedCut
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def atRank_next_gap {A:Finset ℕ} {i x:ℕ} (hi:i+1 < A.card) (hx:x ∈ A)
   (h₁:atRank A i < x) (h₂:x < atRank A (i+1)):False:=by
 obtain ⟨j,hj,rfl⟩:=exists_atRank hx
 by_cases h:j ≤ i
 · exact (not_le_of_gt h₁) (atRank_le_of_le (by omega) h)
 exact (not_le_of_gt h₂) (atRank_le_of_le hj (by omega))
def atRank_high_cover {A:Finset ℕ} {i x:ℕ} (hx:x ∈ A) (hi:i < A.card)
   (hL:∀ j, i < j → j < A.card → x≠atRank A j) :
   x ≤ atRank A i:=by
 obtain ⟨j,hj,rfl⟩:=exists_atRank hx
 by_cases he:j ≤ i
 · exact atRank_le_of_le hi he
 exact (hL j (by omega) hj rfl).elim
def max_pair_data {A:Finset ℕ} {L a:ℕ} (hN:Normal A L) (hk:3 ≤ A.card)
   (h:∃ x ∈ A,x≠L ∧ a ≤ x) :
   let m:=atRank A (A.card-2)
   m ∈ A ∧ m < L ∧ a ≤ m ∧ ∀ x ∈ A,x≠L → x ≤ m:=by
 dsimp only
 have hL:=atRank_max_of_mem hN.2.1 hN.2.2.1
 have hlt:=atRank_strict (A:=A) (show A.card-1 < A.card by omega) (show A.card-2 < A.card-1 by omega)
 have hcover (x:ℕ) (hx:x ∈ A) (hn:x≠L):x ≤ atRank A (A.card-2) :=
   atRank_high_cover hx (by omega) (fun j hj hj' he => hn (by rwa [show j=A.card-1 by omega,hL] at he))
 obtain ⟨x,hx,hxn,hxa⟩:=h
 exact ⟨atRank_mem (by omega),by omega,hxa.trans (hcover x hx hxn),hcover⟩
def factA_small_head (hFact:FactA) (hP12:P12) (hG:G)
   {A:Finset ℕ} {L a₁ a₂:ℕ} (hctx:EngineCtx A L a₁ a₂) (hBF:BF A.card)
   (h₁:a₁=1) (h₂:a₂<4):3*A.card-7 ≤ (R A).card:=by
 subst a₁
 obtain ⟨hk,hN,hl,hcover,ha,hgen,hmax⟩:=hctx
 have hfact:=hP12 hG A L 1 a₂ (by omega) hN ha
 let B:=(A.erase 0).image (·-1)
 let P:=A.erase L
 by_cases hg:2 ≤ B.gcd id ∨ 2 ≤ P.gcd id
 · have h:=hfact.2 hg
   omega
 push Not at hg
 have hB:B.gcd id=1:=by
   have hmem:a₂-1 ∈ B:=mem_image.mpr ⟨a₂,mem_erase.mpr ⟨by have:=ha.2.1; omega,ha.2.2.2.1⟩,rfl⟩
   have hdiv:B.gcd id ∣ a₂-1:=gcd_dvd (f:=id) hmem
   have hp:0 < a₂-1:=by have:=ha.2.1; omega
   have hpos:B.gcd id≠0:=fun he => by rw [he,zero_dvd_iff] at hdiv; omega
   omega
 have hP:P.gcd id=1:=by
   have hmem:1 ∈ P:=mem_erase.mpr ⟨by omega,ha.2.2.1⟩
   exact Nat.dvd_one.mp (gcd_dvd (f:=id) hmem)
 exact hFact A L a₂ ⟨hk,hN,hl,hcover,ha,hgen,hmax⟩ hBF (by omega) hB hP h₂
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def prefix_suffix_R_inter {A:Finset ℕ} {x y:ℕ}
   (hxy:x ≤ y) :
   R (A.filter (· ≤ y)) ∩ R (A.filter (x ≤ ·)) ⊆
     R (A.filter (fun a => x ≤ a ∧ a ≤ y)):=by
 intro z hz
 obtain ⟨hP,hS⟩:=mem_inter.mp hz
 obtain ⟨p,hp,q,hq,hpq,hpz⟩:=mem_R.mp hP
 obtain ⟨s,hs,t,ht,hst,hsz⟩:=mem_R.mp hS
 obtain ⟨hpA,hpy⟩:=mem_filter.mp hp
 obtain ⟨hqA,hqy⟩:=mem_filter.mp hq
 obtain ⟨hsA,hxs⟩:=mem_filter.mp hs
 obtain ⟨htA,hxt⟩:=mem_filter.mp ht
 by_cases hL:x ≤ p ∧ x ≤ q
 · exact mem_R.mpr ⟨p,mem_filter.mpr ⟨hpA,hL.1,hpy⟩,
     q,mem_filter.mpr ⟨hqA,hL.2,hqy⟩,hpq,hpz⟩
 · have hR:s ≤ y ∧ t ≤ y:=by omega
   exact mem_R.mpr ⟨s,mem_filter.mpr ⟨hsA,hxs,hR.1⟩,
     t,mem_filter.mpr ⟨htA,hxt,hR.2⟩,hst,hsz⟩
private def claim3_card_R_le_choose (A:Finset ℕ):(R A).card ≤ A.card.choose 2:=by
 classical
 let f (s:Finset ℕ):=∑ i ∈ s, i
 have hs:R A ⊆ (A.powersetCard 2).image f:=by
   intro z hz
   obtain ⟨x,hx,y,hy,hne,he⟩:=mem_R.mp hz
   refine mem_image.mpr ⟨{x,y},mem_powersetCard.mpr ⟨?_,by simp [hne]⟩,?_⟩
   · intro a ha
     simp only [mem_insert,mem_singleton] at ha
     rcases ha with rfl | rfl <;> assumption
   · simpa [f,hne] using he
 calc
   (R A).card ≤ ((A.powersetCard 2).image f).card:=card_le_card hs
   _ ≤ (A.powersetCard 2).card:=card_image_le
   _ = A.card.choose 2:=card_powersetCard 2 A
def prefix_suffix_R_join {A:Finset ℕ} {x y:ℕ} (hxy:x ≤ y) :
   (R (A.filter (· ≤ y))).card + (R (A.filter (x ≤ ·))).card ≤
     (R A).card + (A.filter (fun a => x ≤ a ∧ a ≤ y)).card.choose 2:=by
 rw [←card_union_add_card_inter]
 exact Nat.add_le_add
   (card_le_card (union_subset (R_mono (filter_subset _ _)) (R_mono (filter_subset _ _))))
   ((card_le_card (prefix_suffix_R_inter hxy)).trans (claim3_card_R_le_choose _))
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def suffix_normal_of_HMax {A:Finset ℕ} {L x:ℕ}
   (hN:Normal A L) (hH:HMax A L) (hx:x ∈ A)
   (hcount:3 ≤ (A.filter (x ≤ ·)).card) :
   Normal ((A.filter (x ≤ ·)).image (·-x)) (L-x):=by
 let S:=(A.filter (x ≤ ·)).image (·-x)
 have hxL:=hN.2.2.1 x hx
 have hLS:L-x ∈ S:=mem_image_of_mem _ (mem_filter.mpr ⟨hN.2.1,hxL⟩)
 refine ⟨?_,hLS,?_,?_⟩
 · simpa using (mem_image_of_mem (·-x) (mem_filter.mpr ⟨hx, le_rfl⟩):x-x ∈ S)
 · intro a ha
   obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
   exact Nat.sub_le_sub_right (hN.2.2.1 _ (mem_filter.mp hb).1) _
 let d:=S.gcd id
 have hmod (y:ℕ) (hy:y ∈ A) (hxy:x ≤ y):x ≡ y [MOD d] :=
   (Nat.modEq_iff_dvd' hxy).mpr (gcd_dvd (f:=id) (mem_image_of_mem _ (mem_filter.mpr ⟨hy,hxy⟩)))
 have hmodL:=hmod L hN.2.1 hxL
 have hAll:∀ y ∈ A, x ≡ y [MOD d]:=by
   by_contra! hh
   let T:=A.filter (fun z => ¬ x ≡ z [MOD d])
   obtain ⟨a,ha,han⟩:=hh
   have hT:T.Nonempty:=⟨a,mem_filter.mpr ⟨ha,han⟩⟩
   let z:=T.max' hT
   obtain ⟨hz,hzn⟩:=mem_filter.mp (T.max'_mem hT)
   have hzx:z < x:=by
     by_contra! h
     exact hzn (hmod z hz h)
   have hsup (y:ℕ) (hy:y ∈ A) (hzy:z < y):x ≡ y [MOD d]:=by
     by_contra hn
     exact (not_le_of_gt hzy) (T.le_max' y (mem_filter.mpr ⟨hy,hn⟩))
   have hsz:3 ≤ (A.filter (z < ·)).card:=hcount.trans (card_le_card (by
     intro b hb
     obtain ⟨hba,hxb⟩:=mem_filter.mp hb
     exact mem_filter.mpr ⟨hba,by omega⟩))
   obtain ⟨u,hu,v,hv,_,huv⟩:=mem_R.mp (hH z hz hsz)
   obtain ⟨hun,huA⟩:=mem_erase.mp hu
   obtain ⟨hvn,hvA⟩:=mem_erase.mp hv
   have huL:=hN.2.2.1 u huA
   have hvL:=hN.2.2.1 v hvA
   have heq:x+x ≡ L+z [MOD d]:=by
     rw [←huv]
     exact (hsup u huA (by omega)).add (hsup v hvA (by omega))
   exact hzn (hmodL.add_left_cancel heq)
 have hx0:x ≡ 0 [MOD d]:=hAll 0 hN.1
 have hd:d ∣ A.gcd id:=dvd_gcd (fun y hy =>
   Nat.modEq_zero_iff_dvd.mp ((hAll y hy).symm.trans hx0))
 rw [hN.2.2.2] at hd
 exact Nat.dvd_one.mp hd
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def card_rank_prefix {A:Finset ℕ} {i:ℕ} (hi:i<A.card) :
   (A.filter (· ≤ atRank A i)).card=i+1:=by
 have h:=card_filter_add_card_filter_not (s:=A) (atRank A i < ·)
 rw [atRank_above hi] at h
 simp only [not_lt] at h
 omega
def card_rank_suffix {A:Finset ℕ} {i:ℕ} (hi:i<A.card) :
   (A.filter (atRank A i ≤ ·)).card=A.card-i:=by
 have h:=card_filter_add_card_filter_not (s:=A) (· < atRank A i)
 rw [atRank_rank hi] at h
 simp only [not_lt] at h
 omega
def card_rank_band {A:Finset ℕ} {i j:ℕ} (hj:j<A.card) (hij:i≤j) :
   (A.filter (fun a => atRank A i ≤ a ∧ a ≤ atRank A j)).card=j+1-i:=by
 let P:=A.filter (·≤atRank A j)
 have h:=card_filter_add_card_filter_not (s:=P) (· < atRank A i)
 have he:P.filter (·<atRank A i)=A.filter (·<atRank A i):=by
   ext a
   have hle:=atRank_le_of_le hj hij
   simp only [P,mem_filter]
   exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
 rw [he,atRank_rank (by omega:i<A.card)] at h
 simp only [not_lt] at h
 have he':P.filter (atRank A i ≤ ·)=
     A.filter (fun a => atRank A i ≤ a ∧ a ≤ atRank A j):=by
   ext a
   simp only [P,mem_filter]
   tauto
 rw [he',card_rank_prefix hj] at h
 omega
def suffix_shift_card {A:Finset ℕ} {x:ℕ} :
   ((A.filter (x≤·)).image (·-x)).card = (A.filter (x≤·)).card:=by
 apply card_image_of_injOn
 intro a ha b hb he
 have hax:=(mem_filter.mp ha).2
 have hbx:=(mem_filter.mp hb).2
 dsimp only at he
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def suffix_shift_count {A:Finset ℕ} {x:ℕ} (p:ℕ → Prop) [DecidablePred p] :
   (((A.filter (x≤·)).image (·-x)).filter p).card =
     (A.filter (fun a => x≤a ∧ p (a-x))).card:=by
 rw [show ((A.filter (x≤·)).image (·-x)).filter p =
     (A.filter (fun a => x≤a ∧ p (a-x))).image (·-x) by
   ext a
   simp only [mem_filter,mem_image]
   constructor
   · rintro ⟨⟨b,⟨hb,hbx⟩,rfl⟩,hp⟩
     exact ⟨b,⟨hb,hbx,hp⟩,rfl⟩
   · rintro ⟨b,⟨hb,hbx,hp⟩,rfl⟩
     exact ⟨⟨b,⟨hb,hbx⟩,rfl⟩,hp⟩]
 apply card_image_of_injOn
 intro a ha b hb he
 have hxa:=(mem_filter.mp ha).2.1
 have hxb:=(mem_filter.mp hb).2.1
 dsimp only at he
 omega
def suffix_shift_HMax {A:Finset ℕ} {L x:ℕ} (hN:Normal A L)
   (hH:HMax A L) (hxL:x≤L) :
   HMax ((A.filter (x≤·)).image (·-x)) (L-x):=by
 intro y hy hcount
 obtain ⟨a,ha,rfl⟩:=mem_image.mp hy
 obtain ⟨haA,hxa⟩:=mem_filter.mp ha
 rw [suffix_shift_count] at hcount
 have hcount':3 ≤ (A.filter (a<·)).card:=hcount.trans (card_le_card (by
   intro b hb
   obtain ⟨hbA,hxb,hlt⟩:=mem_filter.mp hb
   exact mem_filter.mpr ⟨hbA,by omega⟩))
 obtain ⟨u,hu,v,hv,hne,huv⟩:=mem_R.mp (hH a haA hcount')
 obtain ⟨hun,huA⟩:=mem_erase.mp hu
 obtain ⟨hvn,hvA⟩:=mem_erase.mp hv
 have huL:=hN.2.2.1 u huA
 have hvL:=hN.2.2.1 v hvA
 exact mem_R.mpr ⟨u-x,mem_erase.mpr ⟨by omega,mem_image_of_mem _ (mem_filter.mpr ⟨huA,by omega⟩)⟩,
   v-x,mem_erase.mpr ⟨by omega,mem_image_of_mem _ (mem_filter.mpr ⟨hvA,by omega⟩)⟩,
   by omega,by omega⟩
def suffix_shift_atRank {A:Finset ℕ} {i j:ℕ} (hj:j<A.card) (hij:i≤j) :
   atRank ((A.filter (atRank A i≤·)).image (·-atRank A i)) (j-i) =
     atRank A j-atRank A i:=by
 let x:=atRank A i
 let y:=atRank A j
 let B:=(A.filter (x≤·)).image (·-x)
 have hxy:x≤y:=atRank_le_of_le hj hij
 have hyB:y-x∈B:=mem_image_of_mem _ (mem_filter.mpr ⟨atRank_mem hj,hxy⟩)
 obtain ⟨r,hr,he⟩:=exists_atRank hyB
 have hc:=atRank_rank (A:=B) hr
 rw [he,suffix_shift_count] at hc
 have hfilter:A.filter (fun a => x≤a ∧ a-x<y-x) =
     A.filter (fun a => x≤a ∧ a<y):=by
   ext a
   simp only [mem_filter]
   refine and_congr_right' ⟨?_,?_⟩
   · intro h; exact ⟨h.1,by omega⟩
   · intro h; exact ⟨h.1,by omega⟩
 rw [hfilter] at hc
 have hsplit:=card_filter_add_card_filter_not (s:=A.filter (·<y)) (·<x)
 have hsmall:(A.filter (·<y)).filter (·<x)=A.filter (·<x):=by
   ext a
   simp only [mem_filter]
   exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
 have hband:(A.filter (·<y)).filter (fun a => ¬ a<x) =
     A.filter (fun a => x≤a ∧ a<y):=by
   ext a
   simp only [mem_filter,not_lt]
   tauto
 rw [hsmall,hband,atRank_rank (A:=A) (i:=i) (by omega),atRank_rank hj] at hsplit
 change _ = r at hc
 have hr':r=j-i:=by omega
 exact hr' ▸ he
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def claim3_dense_join (hP16:P16) {B:Finset ℕ} {M K:ℕ}
   (hN:Normal B M) (hH:HMax B M) (hK:B.card+1=K) (hk:10 ≤ K)
   (hBF:BF K) (hl:2*K ≤ M+4)
   (hbefore:2*K-6 ≤ atRank B (K-3))
   (hhead:B.filter (·≤7)={0,1,3,5,6,7})
   (hdense:∀ j ∈ Icc 1 5, atRank B j<2*j) :
   3*K-9 ≤ (R B).card:=by
 let T:=(Icc 1 (K-3)).filter (fun j => 2*j≤atRank B j)
 have hm:K-3∈T:=mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,by omega⟩
 have hT:T.Nonempty:=⟨_,hm⟩
 let t:=T.min' hT
 obtain ⟨htI,hbad⟩:=mem_filter.mp (T.min'_mem hT)
 obtain ⟨ht₁,ht₂⟩:=mem_Icc.mp htI
 change 2*t≤atRank B t at hbad
 change 1≤t at ht₁
 change t≤K-3 at ht₂
 have ht6:6≤t:=by
   by_contra! hn
   have:=hdense t (mem_Icc.mpr ⟨ht₁,by omega⟩)
   omega
 have hearly (j:ℕ) (hj₁:1≤j) (hj₂:j<t):atRank B j<2*j:=by
   by_contra! h
   have hj:j∈T:=mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₁,by omega⟩,h⟩
   exact (not_le_of_gt hj₂) (T.min'_le _ hj)
 have htB:t<B.card:=by omega
 let y:=atRank B t
 let P:=B.filter (·≤y)
 have hpC:P.card=t+1:=card_rank_prefix htB
 have h7y:7≤y:=by dsimp [y]; omega
 have hsubset:B.filter (·≤7)⊆P:=by
   intro a ha
   obtain ⟨haB,h7⟩:=mem_filter.mp ha
   exact mem_filter.mpr ⟨haB,h7.trans h7y⟩
 have hmem (a:ℕ) (ha:a∈({0,1,3,5,6,7}:Finset ℕ)):a∈P :=
   hsubset (by rwa [hhead])
 have hPnorm:Normal P y:=by
   refine ⟨hmem 0 (by decide),mem_filter.mpr ⟨atRank_mem htB,le_rfl⟩,
     fun a ha => (mem_filter.mp ha).2,Nat.dvd_one.mp (gcd_dvd (f:=id) (hmem 1 (by decide)))⟩
 have hPdense:LD P y:=by
   refine ⟨?_,by rw [hpC]; dsimp [y]; omega⟩
   intro a ha h0 hn
   obtain ⟨haB,hay⟩:=mem_filter.mp ha
   obtain ⟨j,hj,hja⟩:=exists_atRank haB
   have hj₀:1≤j:=by
     by_contra! h
     have hjz:j=0:=by omega
     exact h0 (hja.symm.trans (hjz ▸ atRank_zero_of_mem hN.1))
   have hjt:j<t:=by
     by_contra! h
     have:=atRank_le_of_le hj h
     exact hn (by dsimp [y] at *; omega)
   have hfilter:P.filter (·<a)=B.filter (·<a):=by
     ext b
     simp only [P,mem_filter]
     exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
   rw [hfilter,←hja,atRank_rank hj]
   exact hearly j hj₀ hjt
 have hP5:P.filter (·≤5)={0,1,3,5}:=by
   have he:P.filter (·≤5)=(B.filter (·≤7)).filter (·≤5):=by
     ext a
     simp only [P,mem_filter]
     constructor <;> intro h <;> exact ⟨⟨h.1.1,by omega⟩,h.2⟩
   rw [he,hhead]
   decide
 have hP8:P.filter (·≤8)≠{0,1,3,5,6,8}:=by
   intro h
   have hm:7∈P.filter (·≤8):=mem_filter.mpr ⟨hmem 7 (by decide),by decide⟩
   rw [h] at hm
   exact (by decide:7∉({0,1,3,5,6,8}:Finset ℕ)) hm
 have hP:=hP16 P y (by omega) hPnorm hPdense hP5 hP8
 let j:=if t=K-6 then t-3 else t-2
 have hj₁:1≤j:=by dsimp [j]; split <;> omega
 have hjt:j<t:=by dsimp [j]; split <;> omega
 have hjB:j<B.card:=by omega
 let x:=atRank B j
 let S:=B.filter (x≤·)
 let U:=S.image (·-x)
 have hC:U.card=B.card-j:=suffix_shift_card.trans (card_rank_suffix hjB)
 have hU7:U.card≠7:=by
   intro h
   dsimp [j] at hC
   split at hC <;> omega
 have hUN:Normal U (M-x):=suffix_normal_of_HMax hN hH (atRank_mem hjB)
   (by rw [card_rank_suffix hjB]; omega)
 have hxM:=hN.2.2.1 x (atRank_mem hjB)
 have hxsmall:x<2*j:=hearly j hj₁ hjt
 have hU:=hBF U (M-x) (by omega) (by omega) hU7 hUN (by omega)
 have htCard:(R S).card=(R U).card :=
   translated_sum_card (S:=S) (fun a ha => (mem_filter.mp ha).2)
 have hjoin:=prefix_suffix_R_join (A:=B) (atRank_le_of_le htB hjt.le)
 rw [card_rank_band htB hjt.le] at hjoin
 change (R P).card+(R S).card≤(R B).card+(t+1-j).choose 2 at hjoin
 rw [htCard] at hjoin
 by_cases ht:t=K-6
 · have he:t+1-j=4:=by simp [j,ht]; omega
   rw [he,show Nat.choose 4 2=6 by decide] at hjoin
   simp [j,ht] at hC
   omega
 · have he:t+1-j=3:=by simp [j,ht]; omega
   rw [he,show Nat.choose 3 2=3 by decide] at hjoin
   simp [j,ht] at hC
   omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def fifth_rank_of_chain {A:Finset ℕ} {x u v w y z:ℕ}
   (hx:u<v ∧ v<w ∧ w<y ∧ y<z ∧ z<x)
   (hmem:u∈A ∧ v∈A ∧ w∈A ∧ y∈A ∧ z∈A) :
   5 ≤ (A.filter (·<x)).card:=by
 have hs:({u,v,w,y,z}:Finset ℕ) ⊆ A.filter (·<x):=by
   intro a ha
   simp only [mem_insert,mem_singleton] at ha
   rcases ha with rfl | rfl | rfl | rfl | rfl <;> refine mem_filter.mpr ⟨by tauto,by omega⟩
 simpa [show u≠v by omega,show u≠w by omega,show u≠y by omega,show u≠z by omega,
   show v≠w by omega,show v≠y by omega,show v≠z by omega,
   show w≠y by omega,show w≠z by omega,show y≠z by omega] using card_le_card hs
set_option maxHeartbeats 4000000 in
def claim3_seven_impossible {A:Finset ℕ} {a b q:ℕ}
   (ha:0<a) (hab:a<b) (hq:a<q) (hq₂:q≠2*a)
   (hb₂:b≠2*a) (hb₃:b≠3*a)
   (hA:A={0,a,b,a+b,2*a+b,q+a+b,q+2*a+b,q+3*a+b,2*q+2*a+b,2*q+3*a+b})
   (hGen:GenI A a b)
   (hshift:∀ x ∈ A, 5 ≤ (A.filter (·<x)).card →
     ∃ u ∈ A, ∃ v ∈ A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v):False:=by
 have h0:0∈A:=by simp [hA]
 have haA:a∈A:=by simp [hA]
 have hbA:b∈A:=by simp [hA]
 have hcA:a+b∈A:=by simp [hA]
 have hdA:2*a+b∈A:=by simp [hA]
 have hqA:q+a+b∈A:=by simp [hA]
 have hrA:q+2*a+b∈A:=by simp [hA]
 have hsA:q+3*a+b∈A:=by simp [hA]
 obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩:=hshift (q+a+b) hqA
   (fifth_rank_of_chain (u:=0) (v:=a) (w:=b) (y:=a+b) (z:=2*a+b)
     ⟨ha,hab,by omega,by omega,by omega⟩ ⟨h0,haA,hbA,hcA,hdA⟩)
 obtain ⟨j,hj,k,hk,hjk,hjkq⟩:=mem_R.mp (hGen _ hqA (by omega) (by omega) (by omega))
 obtain ⟨hj0,hjA⟩:=mem_erase.mp hj
 obtain ⟨hk0,hkA⟩:=mem_erase.mp hk
 rw [hA] at hu hv hjA hkA
 simp only [mem_insert,mem_singleton] at hu hv hjA hkA
 have hqGen:q=2*a ∨ q=b ∨ q=a+b ∨ q=2*a+b:=by
   clear * - ha hab hq hj0 hjA hk0 hkA hjk hjkq
   omega
 have hq':q=b ∨ q=a+b:=by
   clear * - ha hab hq hq₂ hau huv hvx he hu hv hqGen
   omega
 clear * - ha hab hq hq₂ hb₂ hb₃ hA hshift h0 haA hbA hcA hdA hrA hsA hq'
 rcases hq' with h | h
 · subst q
   obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩:=hshift _ hsA
     (fifth_rank_of_chain (u:=0) (v:=a) (w:=b) (y:=a+b) (z:=2*a+b)
       ⟨ha,hab,by omega,by omega,by omega⟩ ⟨h0,haA,hbA,hcA,hdA⟩)
   rw [hA] at hu hv
   simp only [mem_insert,mem_singleton] at hu hv
   omega
 · subst q
   obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩:=hshift _ hrA
     (fifth_rank_of_chain (u:=0) (v:=a) (w:=b) (y:=a+b) (z:=2*a+b)
       ⟨ha,hab,by omega,by omega,by omega⟩ ⟨h0,haA,hbA,hcA,hdA⟩)
   rw [hA] at hu hv
   simp only [mem_insert,mem_singleton] at hu hv
   omega
end OMA.FL.S2
namespace OMA.FL
open Finset
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
private def claim2_coreHH3 (hG:G) (hP12:P12) (hAFact:FactA) (h630:P6_30)
   {A:Finset ℕ} {l a b c d:ℕ} (H:EngineCtx A l a b) (hBF:BF A.card)
   (hBgcd:((A.erase 0).image (·-a)).gcd id = 1)
   (hPgcd:(A.erase l).gcd id = 1)
   (hc:c∈A) (hrc:(A.filter (·<c)).card=3)
   (hd:d∈A) (hrd:(A.filter (·<d)).card=4)
   (hLa:2*A.card+a≤l+4)
   (hMa:∃ x∈A, x≠l ∧ 2*A.card+a≤x+6)
   (hLb:2*A.card+b≤l+6)
   (hMb:∃ x∈A, x≠l ∧ 2*A.card+b≤x+8) :
   3*A.card-7 ≤ (R A).card ∨
     (P10Tail A b).gcd id = 1 ∧ (R (P10Tail A b)).card = 3*A.card-13 ∧
     d=a+c ∧ a+c+a≠c+b ∧ (∃ x∈A, x≠l ∧ 2*A.card+b≤x+8) ∧
     (∀ x∈A, 5≤(A.filter (·<x)).card →
       ∃ u∈A, ∃ v∈A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v):=by
 have Hcopy:=H
 obtain ⟨hk,hN,_,_,h12,hI,_⟩:=Hcopy
 have h12copy:=h12
 obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩:=h12copy
 have hNcopy:=hN
 obtain ⟨h0,hl,hlmax,hgcd⟩:=hNcopy
 have hbl:=hlmax b hbA
 have hal:=hlmax a haA
 obtain ⟨hval,hdcase,hpre⟩:=claim2_first_values h0 h12 hI hc hrc hd hrd
 have hcd:c<d:=claim2_rank_lt (by omega:(A.filter (·<c)).card < _)
 obtain ⟨hBa,hB0,hBC⟩:=claim2_split_tails h12
 let B:=P10Tail A a
 let C:=P10Tail A b
 have hBa:B = (A.erase 0).image (·-a):=hBa
 have hB0:B.erase 0 = ((A.erase 0).erase a).image (·-a):=hB0
 have hBC:B.erase 0 = C.image (·+(b-a)):=hBC
 have hBd:(A.filter (a≤·)) = A.erase 0:=by
   ext x
   simp only [mem_filter,mem_erase]
   exact ⟨fun ⟨hx,hxa⟩ => ⟨by omega,hx⟩,fun ⟨hx0,hx⟩ => ⟨hx,hmin x hx hx0⟩⟩
 have hBc:B.card=A.card-1:=by
   rw [show B.card=(A.filter (a≤·)).card from p10_tail_card,hBd,card_erase_of_mem h0]
 have hBzero:0∈B:=p10_tail_mem.mpr (by simpa using haA)
 have hCzero:0∈C:=p10_tail_mem.mpr (by simpa using hbA)
 have hCc:C.card=A.card-2:=by
   have he:(B.erase 0).card=C.card:=by
     rw [hBC,card_image_of_injective _ (fun x y h => by omega)]
   rw [card_erase_of_mem hBzero,hBc] at he
   omega
 have hBR:(R B).card=(R (A.erase 0)).card:=by
   rw [show (R B).card=(R (A.filter (a≤·))).card from p10_tail_Rcard,hBd]
 have hCR:(R (B.erase 0)).card=(R C).card:=by
   rw [hBC,R_add_const,card_image_of_injective _ (fun x y h => by omega)]
 have hBg:B.gcd id=1:=by rwa [hBa]
 have hBtop:l-a∈B:=p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hal])
 have hCtop:l-b∈C:=p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hbl])
 have hBT (x:ℕ) (hx:x∈B):x≤l-a:=by
   have:=hlmax (x+a) (p10_tail_mem.mp hx)
   omega
 have hCT (x:ℕ) (hx:x∈C):x≤l-b:=by
   have:=hlmax (x+b) (p10_tail_mem.mp hx)
   omega
 have h2new:=claim2_two_new h0 h12
 rw [← hBR] at h2new
 have hdiff:=claim2_count_diff (erase_subset 0 B)
 rw [hCR] at hdiff
 have hsmall (ha1:a=1) (hb4:b<4):3*A.card-7 ≤ (R A).card:=by
   subst a
   exact hAFact A l b H hBF hLa hBgcd hPgcd hb4
 by_cases hcG:C.gcd id=1
 · have hCbound:=hBF C (l-b) (by omega) (by omega) (by omega)
     ⟨hCzero,hCtop,hCT,hcG⟩ (by omega)
   by_cases hDone:3*A.card-7 ≤ (R A).card
   · exact Or.inl hDone
   · right
     have hdv:d=a+c:=by
       rcases hdcase with hdv | hdv
       · exact hdv
       · by_cases ha1:a=1
         · by_cases hb4:b<4
           · exact (hDone (hsmall ha1 hb4)).elim
           · have he:=h630 A l a b c d (by omega) hN h12 hc hrc hd hrd
               (Or.inr ⟨ha1,by omega⟩) hdv hI
             rw [← hBa,← hB0] at he
             omega
         · have he:=h630 A l a b c d (by omega) hN h12 hc hrc hd hrd
             (Or.inl (by omega)) hdv hI
           rw [← hBa,← hB0] at he
           omega
     have hne:a+c+a≠c+b:=by
       intro he
       have hb2:b=2*a:=by omega
       have hg:=claim2_gcd hgcd hI
       have hdiv:a ∣ a.gcd b:=Nat.dvd_gcd (dvd_refl a) (by rw [hb2]; exact dvd_mul_left a 2)
       rw [hg] at hdiv
       have ha1:=Nat.dvd_one.mp hdiv
       exact hDone (hsmall ha1 (by omega))
     have h3:=card_le_card (claim2_new_third h12 hc hd (by omega) hcd hval hdv hne hpre)
     have hthree:3 ≤ (R B \ R (B.erase 0)).card:=by
       simpa [B,show b-a≠b by omega,show b-a≠d-a by omega,show b≠d-a by omega] using h3
     have heq:(R C).card = 3*A.card-13:=by omega
     have hgen:=claim2_fourth_or_gen h12 hc hd (by omega) hcd hval hdv hne hpre hrd
     rcases hgen with hfour | hg
     · change 4 ≤ (R B \ R (B.erase 0)).card at hfour
       omega
     · exact ⟨hcG,heq,hdv,hne,hMb,hg⟩
 · left
   have he:((B.erase 0).image (·-(b-a)))=C:=by
     rw [hBC,image_image]
     simp only [Function.comp_def, Nat.add_sub_cancel]
     exact image_id'
   have hcG0:C.gcd id ≠ 0:=by
     intro hz
     have hw:a ∈ C:=p10_tail_mem.mpr (by rwa [← hval])
     have hzero:=Finset.gcd_eq_zero_iff.mp hz a hw
     exact (Nat.ne_of_gt ha) hzero
   have hb12:=claim2_a12_shift h12 hc hval hd (by omega) hcd hpre
   have h:=(hP12 hG B (l-a) (b-a) b (by omega) ⟨hBzero,hBtop,hBT,hBg⟩ hb12).2
     (Or.inl (by rw [he]; omega))
   omega
def claim2_long (hG:G) (hP12:P12) (hAFact:FactA) (h630:P6_30) {A:Finset ℕ}
   {l a b c d:ℕ} (hctx:Ctx6 A l a b c d) (hMb:∃ x∈A, x≠l ∧ 2*A.card+b≤x+8) :
   3*A.card-7 ≤ (R A).card ∨ NF A l a b c d:=by
 obtain ⟨H,hBF,hc,hrc,hd,hrd,hLa,hBgcd,hPgcd,hMa,hLb⟩:=hctx
 have h12:=H.2.2.2.2.1
 obtain ⟨_,_,_,_,ha,hb⟩:=h12
 have he:P10Tail A b = ((A.erase 0).erase a).image (·-b):=by
   unfold P10Tail
   congr 1
   ext x
   simp only [mem_filter,mem_erase]
   have hpos:=H.2.2.2.2.1.1
   have hab:=H.2.2.2.2.1.2.1
   exact ⟨fun ⟨hx,hxb⟩ => ⟨by omega,by omega,hx⟩,
     fun ⟨hxa,hx0,hx⟩ => ⟨hx,hb x hx hx0 hxa⟩⟩
 simpa only [NF,he] using claim2_coreHH3 hG hP12 hAFact h630 H hBF hBgcd hPgcd
   hc hrc hd hrd hLa hMa hLb hMb
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def rank_eq_of_count {A:Finset ℕ} {x i:ℕ} (hx:x∈A)
   (h:(A.filter (·<x)).card=i):atRank A i=x:=by
 obtain ⟨j,hj,he⟩:=exists_atRank hx
 have hr:=atRank_rank (A:=A) hj
 rw [he,h] at hr
 exact hr ▸ he
def below_rank_index {A:Finset ℕ} {i j:ℕ} (hi:i<A.card) (hj:j<A.card)
   (h:atRank A i < atRank A j):i<j:=by
 by_contra! hn
 exact (not_le_of_gt h) (atRank_le_of_le hi hn)
def tail_gen_of_shift {A:Finset ℕ} {a:ℕ} (ha:a∈A)
   (h:∀ x∈A, 5≤(A.filter (·<x)).card →
     ∃ u∈A, ∃ v∈A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v)
   (hrank:(A.filter (·<a)).card=1):Gen5 (P10Tail A a):=by
 intro x hx hcount
 have hxA:=p10_tail_mem.mp hx
 have hcount':5 ≤ (A.filter (·<x+a)).card:=by
   change 4 ≤ (((A.filter (a≤·)).image (·-a)).filter (·<x)).card at hcount
   rw [suffix_shift_count] at hcount
   have hsplit:=card_filter_add_card_filter_not (s:=A.filter (·<x+a)) (·<a)
   have hlow:(A.filter (·<x+a)).filter (·<a)=A.filter (·<a):=by
     ext y
     simp only [mem_filter]
     exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
   have hhigh:(A.filter (·<x+a)).filter (fun y => ¬ y<a)=
       A.filter (fun y => a≤y ∧ y-a<x):=by
     ext y
     simp only [mem_filter]
     constructor
     · rintro ⟨⟨hy,hyx⟩,hya⟩
       exact ⟨hy,by omega,by omega⟩
     · rintro ⟨hy,hya,hyx⟩
       exact ⟨⟨hy,by omega⟩,by omega⟩
   rw [hlow,hhigh,hrank] at hsplit
   omega
 obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩:=h _ hxA hcount'
 exact mem_R.mpr ⟨u-a,mem_erase.mpr ⟨by omega,p10_tail_mem.mpr (by rwa [show u-a+a=u by omega])⟩,
   v-a,mem_erase.mpr ⟨by omega,p10_tail_mem.mpr (by rwa [show v-a+a=v by omega])⟩,by omega,by omega⟩
def tail_generation_of_three_fresh {C:Finset ℕ} {x y z:ℕ}
   (h0:0∈C) (hord:0<x ∧ x<y ∧ y<z) (hxyz:x∈C ∧ y∈C ∧ z∈C)
   (hnew:x∉R (C.erase 0) ∧ y∉R (C.erase 0) ∧ z∉R (C.erase 0))
   (hC:(R C).card ≤ (R (C.erase 0)).card+3)
   (hz:(C.filter (·<z)).card=3):Gen5 C:=by
 intro t ht htr
 have hzt:z<t:=by
   by_contra! h
   have hs:C.filter (·<t)⊆C.filter (·<z):=fun a ha =>
     mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans_le h⟩
   have:=card_le_card hs
   omega
 by_contra hn
 have hc:({x,y,z,t}:Finset ℕ) ⊆ R C \ R (C.erase 0):=by
   intro e he
   simp only [mem_insert,mem_singleton] at he
   rcases he with rfl | rfl | rfl | rfl
   · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,hxyz.1,by omega,by omega⟩,hnew.1⟩
   · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,hxyz.2.1,by omega,by omega⟩,hnew.2.1⟩
   · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,hxyz.2.2,by omega,by omega⟩,hnew.2.2⟩
   · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,ht,by omega,by omega⟩,hn⟩
 have hc':=card_le_card hc
 simp [show x≠y by omega,show x≠z by omega,show x≠t by omega,
   show y≠z by omega,show y≠t by omega,show z≠t by omega] at hc'
 have hf:=card_sdiff_add_card_eq_card (R_mono (erase_subset 0 C))
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def below_five_eq {A:Finset ℕ} {a b c d e:ℕ}
   (hd:d∈A) (he:e∈A) (hrd:(A.filter (·<d)).card=4)
   (hre:(A.filter (·<e)).card=5) (hpre:A.filter (·<d)={0,a,b,c}) :
   A.filter (·<e)={0,a,b,c,d}:=by
 have hde:d<e:=by
   rw [←rank_eq_of_count hd hrd,←rank_eq_of_count he hre]
   have hn:5<A.card:=by
     have hh:insert e (A.filter (·<e))⊆A:=insert_subset he (filter_subset _ _)
     have h:=card_le_card hh
     rw [card_insert_of_notMem (by simp),hre] at h
     omega
   exact atRank_strict hn (by decide)
 have hsub:insert d (A.filter (·<d))⊆A.filter (·<e):=by
   intro x hx
   rcases mem_insert.mp hx with rfl | h
   · exact mem_filter.mpr ⟨hd,hde⟩
   · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hde⟩
 have hEq:insert d (A.filter (·<d))=A.filter (·<e) :=
   eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp),hrd,hre])
 rw [hpre] at hEq
 rw [←hEq]
 ext x
 simp only [mem_insert,mem_singleton]
 tauto
def claim3_seven_shape {A:Finset ℕ} {L a b c d p q:ℕ}
   (hN:Normal A L) (ha:A12 A a b) (hc:c∈A) (hd:d∈A)
   (hrc:(A.filter (·<c)).card=3) (hrd:(A.filter (·<d)).card=4)
   (hpre:A.filter (·<d)={0,a,b,c}) (hce:c=a+b) (hde:d=a+c)
   (hp:0<p) (hpq:p<q)
   (hD:P10Tail A c={0,p,q,p+q,2*p+q,p+2*q,2*p+2*q}) :
   p=a ∧ A={0,a,b,a+b,2*a+b,q+a+b,q+2*a+b,q+3*a+b,2*q+2*a+b,2*q+3*a+b}:=by
 have ha0:=ha.1
 have hab:=ha.2.1
 have hcp:c+p ∈ A:=by
   have h:=p10_tail_mem.mp (by rw [hD]; simp:p∈P10Tail A c)
   simpa [Nat.add_comm] using h
 have hdp:d-c∈P10Tail A c:=p10_tail_mem.mpr (by rwa [show d-c+c=d by omega])
 rw [hD] at hdp
 simp only [mem_insert,mem_singleton] at hdp
 have hdc:d≤c+p:=by
   by_contra! hn
   have hx:c+p∈A.filter (·<d):=mem_filter.mpr ⟨hcp,hn⟩
   rw [hpre] at hx
   simp only [mem_insert,mem_singleton] at hx
   omega
 have hpa:p=a:=by omega
 refine ⟨hpa,?_⟩
 subst p
 ext x
 have H (z:ℕ):z ∈ P10Tail A c ↔ z+c∈A:=p10_tail_mem
 by_cases hx:c≤x
 · have h:=H (x-c)
   rw [Nat.sub_add_cancel hx,hD] at h
   simp only [mem_insert,mem_singleton] at h ⊢
   have hxc:=Nat.sub_add_cancel hx
   constructor
   · intro hA; have:=h.mpr hA; omega
   · intro he; apply h.mp; omega
 · have h:x∈A ↔ x∈A.filter (·<d) :=
     ⟨fun hxA => mem_filter.mpr ⟨hxA,by omega⟩,fun h => (mem_filter.mp h).1⟩
   rw [h,hpre]
   simp only [mem_insert,mem_singleton]
   omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL OMA.S_arxiv_2402_01471
def atRank3_le {A:Finset ℕ} {z:ℕ} (hz:z ∈ A) (h3:3 ≤ (A.filter (· < z)).card) :
   atRank A 3 ≤ z:=by
 have hz':=rank_eq_of_count hz rfl
 rcases (show 3 = (A.filter (· < z)).card ∨ 3 < (A.filter (· < z)).card by omega) with h | h
 · rw [h, hz']
 · have hlt:(A.filter (· < z)).card < A.card :=
     card_lt_card (filter_ssubset.2 ⟨z, hz, lt_irrefl z⟩)
   have:=atRank_strict (A:=A) hlt h
   rw [hz'] at this; exact this.le
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
set_option maxHeartbeats 6000000 in
def claim3 (hG:G) (hP12:P12) (hFact:FactA)
   (hBC:BC) (hP16:P16) (h631:P6_31):Claim3:=by
 intro A L a b c d hctx hnf hdiam
 obtain ⟨H,hBF,hc,hrc,hd,hrd,hLa,hBgcd,_,hMa,_⟩:=hctx
 have Hcopy:=H
 obtain ⟨hk,hN,_,_,ha,hGen,hMax⟩:=Hcopy
 obtain ⟨_,hReq,hde,_,_,hshift⟩:=hnf
 obtain ⟨hce,_,hpre⟩:=claim2_first_values hN.1 ha hGen hc hrc hd hrd
 have ha0:=ha.1
 have hab:=ha.2.1
 have haA:=ha.2.2.1
 have hbA:=ha.2.2.2.1
 by_cases hsmall:a=1 ∧ b<4
 · exact factA_small_head hFact hP12 hG H hBF hsmall.1 hsmall.2
 have hsmall':2≤a ∨ a=1 ∧ 4≤b:=by omega
 have hg:=claim2_gcd hN.2.2.2 hGen
 have excl (m:ℕ) (hm:m=2 ∨ m=3):b≠m*a:=by
   intro he
   have hdvd:a∣1:=hg ▸ Nat.dvd_gcd (dvd_refl a) (he ▸ dvd_mul_left a m)
   have h1:=Nat.dvd_one.mp hdvd
   rcases hm with h | h <;> simp_all
 have hb₂:=excl 2 (Or.inl rfl)
 have hb₃:=excl 3 (Or.inr rfl)
 have harbc:=A12_eq_atRank (by omega) hN.1 ha
 have harc:=rank_eq_of_count hc hrc
 have hard:=rank_eq_of_count hd hrd
 let e:=atRank A 5
 have heA:e∈A:=atRank_mem (by omega)
 have her:(A.filter (·<e)).card=5:=atRank_rank (by omega)
 have hde':d<e:=by rw [←hard]; exact atRank_strict (by omega) (by decide)
 have hpre5:=below_five_eq hd heA hrd her hpre
 let B:=P10Tail A a
 let C:=P10Tail A b
 let D:=P10Tail A c
 have h4:b<c:=by omega
 have hBa:B=(A.erase 0).image (·-a):=(claim2_split_tails ha).1
 have hCase:C=(((A.erase 0).erase a).image (·-b)):=by
   unfold C P10Tail
   congr 1
   ext x
   simp only [mem_filter,mem_erase]
   constructor
   · rintro ⟨hx,hxb⟩
     exact ⟨by omega,by omega,hx⟩
   · rintro ⟨hxa,hx0,hx⟩
     exact ⟨hx,ha.2.2.2.2.2 x hx hx0 hxa⟩
 rw [←hCase] at hReq
 have hth:e≠b+3*a:=by
   intro he
   obtain ⟨u,hu,v,hv,hau,huv,hve,hsum⟩:=hshift e heA (by omega)
   have huP:u∈A.filter (·<e):=mem_filter.mpr ⟨hu,by omega⟩
   have hvP:v∈A.filter (·<e):=mem_filter.mpr ⟨hv,hve⟩
   rw [hpre5] at huP hvP
   simp only [mem_insert,mem_singleton] at huP hvP
   clear * - ha0 hab hb₂ hb₃ hce hde he hau huv hsum huP hvP
   omega
 have hC0:0∈C:=p10_tail_mem.mpr (by simpa using hbA)
 have hCx:a∈C:=p10_tail_mem.mpr (by rw [←hce]; exact hc)
 have hCy:2*a∈C:=p10_tail_mem.mpr (by rw [show 2*a+b=d by omega]; exact hd)
 have hCz:e-b∈C:=p10_tail_mem.mpr (by rwa [show e-b+b=e by omega])
 have hCb (x:ℕ):x∈C ↔ x+b∈A:=p10_tail_mem
 have hCnew (x:ℕ) (hx:x≤e-b) (hx3:x≠3*a):x∉R (C.erase 0):=by
   intro h
   obtain ⟨u,hu,v,hv,hne,hs⟩:=mem_R.mp h
   obtain ⟨hu0,hu⟩:=mem_erase.mp hu
   obtain ⟨hv0,hv⟩:=mem_erase.mp hv
   have huP:u+b∈A.filter (·<e):=mem_filter.mpr ⟨(hCb _).mp hu,by omega⟩
   have hvP:v+b∈A.filter (·<e):=mem_filter.mpr ⟨(hCb _).mp hv,by omega⟩
   rw [hpre5] at huP hvP
   simp only [mem_insert,mem_singleton] at huP hvP
   clear * - ha0 hab hce hde hx3 hne hs hu0 hv0 huP hvP
   omega
 have hCcount:(C.filter (·<e-b)).card=3:=by
   change (((A.filter (b≤·)).image (·-b)).filter (·<e-b)).card=3
   rw [suffix_shift_count]
   have heq:A.filter (fun x => b≤x ∧ x-b<e-b) = (A.filter (·<e)).filter (b≤·):=by
     ext x
     simp only [mem_filter]
     exact ⟨fun h => ⟨⟨h.1,by omega⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,by omega⟩⟩
   rw [heq,hpre5]
   simp only [filter_insert,filter_singleton]
   simp [show ¬b≤0 by omega, show ¬b≤a by omega,show b≤c by omega,show b≤d by omega,
     show b≠c by omega,show b≠d by omega,show c≠d by omega]
 have hCD:C.erase 0=D.image (·+(c-b)):=by
   ext x
   simp only [mem_erase,mem_image]
   constructor
   · rintro ⟨hx,hxC⟩
     have hxA:=(hCb _).mp hxC
     have hx':c≤x+b:=by
       by_contra! h
       have hm:x+b∈A.filter (·<d):=mem_filter.mpr ⟨hxA,by omega⟩
       rw [hpre] at hm
       simp only [mem_insert,mem_singleton] at hm
       omega
     exact ⟨x+b-c,by rwa [p10_tail_mem,show x+b-c+c=x+b by omega],by omega⟩
   · rintro ⟨y,hy,rfl⟩
     refine ⟨by omega,(hCb _).mpr ?_⟩
     rw [show y+(c-b)+b=y+c by omega]
     exact p10_tail_mem.mp hy
 have hCD_R:(R (C.erase 0)).card=(R D).card:=by
   rw [hCD,R_add_const,card_image_of_injective _ (fun x y h => by omega)]
 have hDcard:D.card=A.card-3:=by
   rw [p10_tail_card,←harc,card_rank_suffix (by omega)]
 have hDN:Normal D (L-c):=by
   apply suffix_normal_of_HMax hN hMax hc
   rw [←harc,card_rank_suffix (by omega)]
   omega
 have hcL:=hN.2.2.1 c hc
 have hD:3*D.card-7≤(R D).card:=by
   by_cases h7:D.card=7
   · rcases hBC D (L-c) (by omega) (by omega) hDN (by omega) with h | ⟨_,p,q,hp,hpq,hpqg,hset⟩
     · exact h
     have hh:=claim3_seven_shape hN ha hc hd hrc hrd hpre hce hde hp hpq hset
     have hqn:q≠2*a:=by
       intro he
       have hgEq:=hpqg.gcd_eq_one
       rw [hh.1,he] at hgEq
       have hhg:a∣1:=hgEq ▸ Nat.dvd_gcd (dvd_refl a) (dvd_mul_left a 2)
       have ha1:=Nat.dvd_one.mp hhg
       have hLmem:=hDN.2.1
       rw [hset] at hLmem
       simp only [mem_insert,mem_singleton] at hLmem
       omega
     exact (claim3_seven_impossible ha0 hab (by omega) hqn hb₂ hb₃ hh.2 hGen hshift).elim
   · exact hBF D (L-c) (by omega) (by omega) h7 hDN (by omega)
 have hGenC:Gen5 C:=tail_generation_of_three_fresh hC0 (by omega)
   ⟨hCx,hCy,hCz⟩ ⟨hCnew a (by omega) (by omega),hCnew (2*a) (by omega) (by omega),
     hCnew (e-b) le_rfl (by omega)⟩ (by omega) hCcount
 have hGenA:Gen5 A:=by
   intro x hx hxr
   apply hGen x hx
   · intro he; subst x; simp at hxr
   · intro he
     rw [he,harbc.1,atRank_rank (by omega:1<A.card)] at hxr
     omega
   · intro he
     rw [he,harbc.2,atRank_rank (by omega:2<A.card)] at hxr
     omega
 have hGenB:Gen5 B:=tail_gen_of_shift haA hshift (by rw [harbc.1,atRank_rank (by omega)])
 let f:=atRank A 6
 have hfA:f∈A:=atRank_mem (by omega)
 have hfr:(A.filter (·<f)).card=6:=atRank_rank (by omega)
 rcases h631 A L a b c d f (by omega) hN ha hc hrc hd hrd hfA hfr hsmall' hce hde hGenA
     (hBa ▸ hGenB) (hCase ▸ hGenC) with ⟨_,hhead⟩ | ⟨_,h⟩
 · have hhead':A.filter (·≤f)={0,2,3,5,7,8,9}:=by
     ext x
     rw [show ({0,2,3,5,7,8,9}:Finset ℕ)=insert 0 ({2,3,5,7,8,9}:Finset ℕ) by decide,
       mem_insert,←hhead,mem_filter,mem_filter]
     constructor
     · rintro ⟨hx,hxf⟩
       by_cases h0:x=0
       · exact Or.inl h0
       · exact Or.inr ⟨hx,ha.2.2.2.2.1 _ hx h0,hxf⟩
     · rintro (rfl | ⟨hx,_,hxf⟩)
       · exact ⟨hN.1,Nat.zero_le _⟩
       · exact ⟨hx,hxf⟩
   have hf9:f=9:=by
     have hf':f∈({0,2,3,5,7,8,9}:Finset ℕ):=hhead' ▸ mem_filter.mpr ⟨hfA,le_rfl⟩
     have h9:9∈A.filter (·≤f):=hhead'.symm ▸ (by decide:9∈({0,2,3,5,7,8,9}:Finset ℕ))
     have:=(mem_filter.mp h9).2
     simp only [mem_insert,mem_singleton] at hf'
     omega
   have ha2:a=2:=by
     have h2:2∈A.filter (·≤f):=hhead'.symm ▸ (by decide:2∈({0,2,3,5,7,8,9}:Finset ℕ))
     have ha':a∈A.filter (·≤f):=mem_filter.mpr ⟨haA,by
       rw [harbc.1]; exact atRank_le_of_le (by omega) (by decide)⟩
     rw [hhead'] at ha'
     simp only [mem_insert,mem_singleton] at ha'
     have:=ha.2.2.2.2.1 2 (mem_filter.mp h2).1 (by decide)
     omega
   have hBhead:B.filter (·≤7)={0,1,3,5,6,7}:=by
     ext x
     simp only [mem_filter,show x∈B ↔ x+a∈A from p10_tail_mem]
     rw [ha2]
     have Hx:x+2∈A ∧ x≤7 ↔ x+2∈A.filter (·≤f):=by
       rw [hf9,mem_filter]
       exact ⟨fun h => ⟨h.1,by omega⟩,fun h => ⟨h.1,by omega⟩⟩
     rw [Hx,hhead']
     simp only [mem_insert,mem_singleton]
     omega
   have hBfilter:A.filter (a≤·)=A.erase 0:=by
     ext x
     simp only [mem_erase,mem_filter]
     exact ⟨fun h => ⟨by omega,h.1⟩,fun h => ⟨h.2,ha.2.2.2.2.1 _ h.2 h.1⟩⟩
   have hBc:B.card+1=A.card:=by rw [p10_tail_card,hBfilter,card_erase_of_mem hN.1]; omega
   have hBN:Normal B (L-a):=by
     apply suffix_normal_of_HMax hN hMax haA
     rw [hBfilter,card_erase_of_mem hN.1]
     omega
   have haL:=hN.2.2.1 a haA
   have hBH:HMax B (L-a):=suffix_shift_HMax hN hMax haL
   have hBefore:2*A.card-6≤atRank B (A.card-3):=by
     obtain ⟨x,hx,hxL,hlarge⟩:=hMa
     have hbound:=(max_pair_data hN (by omega) (a:=x) ⟨x,hx,hxL,le_rfl⟩).2.2.1
     have hr:=suffix_shift_atRank (A:=A) (i:=1) (j:=A.card-2) (by omega) (by omega)
     rw [←harbc.1,show A.card-2-1=A.card-3 by omega] at hr
     change atRank B (A.card-3)=_ at hr
     omega
   have hBDense:∀ j∈Icc 1 5,atRank B j<2*j:=by
     have he1:1∈B.filter (·≤7):=hBhead.symm ▸ (by decide:1∈({0,1,3,5,6,7}:Finset ℕ))
     have he3:3∈B.filter (·≤7):=hBhead.symm ▸ (by decide:3∈({0,1,3,5,6,7}:Finset ℕ))
     have he5:5∈B.filter (·≤7):=hBhead.symm ▸ (by decide:5∈({0,1,3,5,6,7}:Finset ℕ))
     have he6:6∈B.filter (·≤7):=hBhead.symm ▸ (by decide:6∈({0,1,3,5,6,7}:Finset ℕ))
     have he7:7∈B.filter (·≤7):=hBhead.symm ▸ (by decide:7∈({0,1,3,5,6,7}:Finset ℕ))
     have below (x:ℕ) (hx:x≤7):B.filter (·<x)=(B.filter (·≤7)).filter (·<x):=by
       ext y
       simp only [mem_filter]
       exact ⟨fun h => ⟨⟨h.1,by omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
     have h1:=rank_eq_of_count (mem_filter.mp he1).1 (show (B.filter (·<1)).card=1 by rw [below 1 (by decide),hBhead]; decide)
     have h2:=rank_eq_of_count (mem_filter.mp he3).1 (show (B.filter (·<3)).card=2 by rw [below 3 (by decide),hBhead]; decide)
     have h3:=rank_eq_of_count (mem_filter.mp he5).1 (show (B.filter (·<5)).card=3 by rw [below 5 (by decide),hBhead]; decide)
     have h4:=rank_eq_of_count (mem_filter.mp he6).1 (show (B.filter (·<6)).card=4 by rw [below 6 (by decide),hBhead]; decide)
     have h5:=rank_eq_of_count (mem_filter.mp he7).1 (show (B.filter (·<7)).card=5 by rw [below 7 (by decide),hBhead]; decide)
     intro j hj
     obtain ⟨hjl,hjh⟩:=mem_Icc.mp hj
     interval_cases j <;> omega
   have hj:=claim3_dense_join hP16 hBN hBH hBc hk hBF (by omega) hBefore hBhead hBDense
   have heR:(R B).card=(R (A.erase 0)).card:=by rw [p10_tail_Rcard,hBfilter]
   have hplus:=claim2_two_new hN.1 ha
   omega
 · exact h
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def p631_pair {A:Finset ℕ} {i j:ℕ} (hi:i < A.card) (hji:j+4 ≤ i)
   (hg:Gen5 (P10Tail A (atRank A j))) :
   let x:=atRank A i
   let s:=atRank A j
   ∃ u∈A.filter (· < x), ∃ v∈A.filter (· < x), s < u ∧ u < v ∧ x+s=u+v:=by
 dsimp only
 have hxy:=atRank_le_of_le hi (show j ≤ i by omega)
 have htail:i-j < (P10Tail A (atRank A j)).card:=by
   rw [p10_tail_card,card_rank_suffix (by omega)]
   omega
 have hr:=atRank_rank (A:=P10Tail A (atRank A j)) htail
 have heRank:atRank (P10Tail A (atRank A j)) (i-j)=atRank A i-atRank A j :=
   suffix_shift_atRank hi (by omega)
 rw [heRank] at hr
 have hm:atRank A i-atRank A j∈P10Tail A (atRank A j) :=
   p10_tail_mem.mpr (by rw [Nat.sub_add_cancel hxy]; exact atRank_mem hi)
 obtain ⟨u,hu,v,hv,hne,he⟩:=mem_R.mp (hg _ hm (by omega))
 obtain ⟨hu0,hu⟩:=mem_erase.mp hu
 obtain ⟨hv0,hv⟩:=mem_erase.mp hv
 have huA:=p10_tail_mem.mp hu
 have hvA:=p10_tail_mem.mp hv
 by_cases h:u < v
 · exact ⟨_,mem_filter.mpr ⟨huA,by omega⟩,_,mem_filter.mpr ⟨hvA,by omega⟩,by omega,by omega,by omega⟩
 · exact ⟨_,mem_filter.mpr ⟨hvA,by omega⟩,_,mem_filter.mpr ⟨huA,by omega⟩,by omega,by omega,by omega⟩
def p631_append_prefix {A:Finset ℕ} {i:ℕ} (hi:i+1 < A.card) :
   A.filter (· < atRank A (i+1))=insert (atRank A i) (A.filter (· < atRank A i)):=by
 have hl:=atRank_strict (A:=A) hi (show i < i+1 by omega)
 symm
 apply eq_of_subset_of_card_le
 · intro x hx
   rcases mem_insert.mp hx with rfl | hy
   · exact mem_filter.mpr ⟨atRank_mem (by omega),hl⟩
   · exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans hl⟩
 · rw [card_insert_of_notMem (by simp),atRank_rank (by omega:i < A.card),atRank_rank hi]
def p631_gen_erase {A:Finset ℕ} (hA:Gen5 A):Gen5 (P10Tail A 0):=by
 have he:P10Tail A 0=A:=by simp [P10Tail]
 rwa [he]
def p631_tail_two {A:Finset ℕ} {a b:ℕ} (h:A12 A a b) :
   P10Tail A b=((A.erase 0).erase a).image (·-b):=by
 unfold P10Tail
 congr 1
 ext x
 simp only [mem_filter,mem_erase]
 constructor
 · intro hx
   have ha:=h.1
   have hab:=h.2.1
   exact ⟨by omega,by omega,hx.1⟩
 · rintro ⟨ha,hz,hx⟩
   exact ⟨hx,h.2.2.2.2.2 x hx hz ha⟩
def p631_rank_generation {A:Finset ℕ} {i s:ℕ} (hi:i < A.card)
   (hs:s+4 ≤ i) (h:Gen5 (P10Tail A (atRank A s))) :
   ∃ u∈A.filter (· < atRank A i), ∃ v∈A.filter (· < atRank A i),
     atRank A s < u ∧ u < v ∧ atRank A i+atRank A s=u+v :=
 p631_pair hi hs h
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def p631Gen (P:Finset ℕ) (x s:ℕ):Prop :=
 ∃ u∈P, ∃ v∈P, s < u ∧ u < v ∧ x+s=u+v
def p631_fifth {a b e:ℕ} (ha:0 < a) (hab:a < b) (hb₃:b≠3*a)
   (he:2*a+b < e)
   (hA:p631Gen {0,a,b,a+b,2*a+b} e 0)
   (hB:p631Gen {0,a,b,a+b,2*a+b} e a) :
   e=a+2*b ∨ e=2*a+2*b:=by
 obtain ⟨u,hu,v,hv,hu0,huv,hUV⟩:=hA
 obtain ⟨s,hs,t,ht,hs0,hst,hST⟩:=hB
 simp only [mem_insert,mem_singleton] at hu hv hs ht
 have h₁:e=3*a+b ∨ e=a+2*b ∨ e=2*a+2*b ∨ e=3*a+2*b:=by
   clear hs ht hs0 hst hST
   omega
 have h₂:e=2*b ∨ e=a+2*b ∨ e=2*a+2*b:=by
   clear hu hv hu0 huv hUV
   omega
 clear hu hv hu0 huv hUV hs ht hs0 hst hST
 omega
set_option maxHeartbeats 3000000 in
def p631_sixth {a b e f:ℕ} (ha:0 < a) (hab:a < b)
   (hb₂:b≠2*a) (hb₃:b≠3*a) (hde:2*a+b < e) (he:e < f)
   (hprev:e=a+2*b ∨ e=2*a+2*b)
   (hB:p631Gen {0,a,b,a+b,2*a+b,e} f a)
   (hC:p631Gen {0,a,b,a+b,2*a+b,e} f b) :
   e=a+2*b ∧ (f=3*a+b ∧ 2*b=3*a ∨ f=2*a+2*b):=by
 obtain ⟨u,hu,v,hv,hu0,huv,hUV⟩:=hB
 obtain ⟨s,hs,t,ht,hs0,hst,hST⟩:=hC
 simp only [mem_insert,mem_singleton] at hu hv hs ht
 have h₁:f=2*b ∨ f=a+2*b ∨ f=2*a+2*b ∨
     f+a=b+e ∨ f=b+e ∨ f=a+b+e:=by
   clear hs ht hs0 hst hST hprev
   omega
 have h₂:f=3*a+b ∨ f=a+e ∨ f=2*a+e:=by
   clear hu hv hu0 huv hUV hprev
   omega
 clear hu hv hu0 huv hUV hs ht hs0 hst hST
 rcases hprev with heq | heq <;> rcases h₂ with h | h | h <;> omega
set_option maxHeartbeats 2500000 in
def p631_seventh {a b x:ℕ} (ha:0 < a) (hab:a < b)
   (hb₂:b≠2*a) (hb₃:b≠3*a) (hx:2*a+2*b < x)
   (hA:p631Gen {0,a,b,a+b,2*a+b,a+2*b,2*a+2*b} x 0)
   (hB:p631Gen {0,a,b,a+b,2*a+b,a+2*b,2*a+2*b} x a)
   (hC:p631Gen {0,a,b,a+b,2*a+b,a+2*b,2*a+2*b} x b) :
   x=3*(a+b):=by
 obtain ⟨u,hu,v,hv,hu0,huv,hUV⟩:=hA
 obtain ⟨w,hw,z,hz,hw0,hwz,hWZ⟩:=hB
 obtain ⟨s,hs,t,ht,hs0,hst,hST⟩:=hC
 simp only [mem_insert,mem_singleton] at hu hv hw hz hs ht
 have h₁:x=3*a+2*b ∨ x=a+3*b ∨ x=2*a+3*b ∨ x=3*a+3*b ∨
     x=4*a+3*b ∨ x=3*a+4*b:=by
   clear hw hz hw0 hwz hWZ hs ht hs0 hst hST
   omega
 clear hu hv hu0 huv hUV
 have h₂:x=3*b ∨ x=a+3*b ∨ x=2*a+3*b ∨ x=3*a+3*b ∨ x=2*a+4*b:=by
   clear hs ht hs0 hst hST h₁
   omega
 clear hw hz hw0 hwz hWZ
 have h₃:x=2*a+2*b ∨ x=3*a+b ∨ x=3*a+2*b ∨ x=4*a+2*b ∨ x=3*a+3*b:=by
   clear h₁ h₂
   omega
 clear hs ht hs0 hst hST
 rcases h₃ with h | h | h | h | h <;> omega
def p631_ratio {a b:ℕ} (hg:a.gcd b=1) (h:2*b=3*a):a=2 ∧ b=3:=by
 let t:=a/2
 have ha':a=2*t:=by dsimp [t]; omega
 have hb':b=3*t:=by dsimp [t]; omega
 have hd:t∣a.gcd b:=Nat.dvd_gcd
   (ha'.symm ▸ dvd_mul_left t 2) (hb'.symm ▸ dvd_mul_left t 3)
 rw [hg] at hd
 have h1:=Nat.dvd_one.mp hd
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
def p631Family (a b J:ℕ):Finset ℕ :=
 {a,b,(a+b)+a,(a+b)+b} ∪ (Icc 0 J).image ((a+b)*·)
def mem_p631Family {a b J x:ℕ} :
   x∈p631Family a b J ↔
     x=a ∨ x=b ∨ x=(a+b)+a ∨ x=(a+b)+b ∨ ∃ j ≤ J,x=(a+b)*j:=by
 simp only [p631Family,mem_union,mem_insert,mem_singleton,mem_image,mem_Icc,
   Nat.zero_le,true_and,eq_comm]
 tauto
def p631Family_residue {a b J x:ℕ} (ha:0 < a) (hb:a < b)
   (hx:x∈p631Family a b J) :
   x%(a+b)=0 ∨ x%(a+b)=a ∨ x%(a+b)=b:=by
 rcases mem_p631Family.mp hx with rfl | rfl | rfl | rfl | ⟨j,_,rfl⟩
 · exact Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega)))
 · exact Or.inr (Or.inr (Nat.mod_eq_of_lt (by omega)))
 · exact Or.inr (Or.inl (by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]))
 · exact Or.inr (Or.inr (by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]))
 · exact Or.inl (Nat.mul_mod_right _ _)
def p631Family_pos_residue {a b J x:ℕ} (ha:0 < a) (hb:a < b)
   (hx:x∈p631Family a b J) :
   (x%(a+b)=0 → ∃ j ≤ J,x=(a+b)*j) ∧
     (x%(a+b)=a → x=a ∨ x=(a+b)+a) ∧
     (x%(a+b)=b → x=b ∨ x=(a+b)+b):=by
 rcases mem_p631Family.mp hx with h | h | h | h | ⟨j,hj,h⟩
 · subst x
   rw [Nat.mod_eq_of_lt (by omega:a < a+b)]
   simp [show a≠0 by omega,show a≠b by omega]
 · subst x
   rw [Nat.mod_eq_of_lt (by omega:b < a+b)]
   simp [show b≠0 by omega,show b≠a by omega]
 · subst x
   rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega:a < a+b)]
   simp [show a≠0 by omega,show a≠b by omega]
 · subst x
   rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega:b < a+b)]
   simp [show b≠0 by omega,show b≠a by omega]
 · subst x
   rw [Nat.mul_mod_right]
   exact ⟨fun _ => ⟨j,hj,rfl⟩, by omega,by omega⟩
private def p631_norm_residues (a b:ℕ) (ha:0 < a) (hb:a < b) :
   (2*a)%(a+b)=2*a ∧ (2*b)%(a+b)=b-a:=by
 rw [Nat.mod_eq_of_lt (by omega:2*a < a+b)]
 have h:2*b=(a+b)+(b-a):=by omega
 rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega:b-a < a+b)]
 simp
set_option maxHeartbeats 2000000 in
def p631_next_multiple {a b J x u v s t p q:ℕ}
   (ha:0 < a) (hab:a < b) (hb₂:b≠2*a) (hb₃:b≠3*a)
   (hJ:3 ≤ J) (hx:(a+b)*J < x)
   (hu:u∈p631Family a b J) (hv:v∈p631Family a b J) (huv:0 < u ∧ u < v)
   (hs:s∈p631Family a b J) (ht:t∈p631Family a b J) (hst:a < s ∧ s < t)
   (hp:p∈p631Family a b J) (hq:q∈p631Family a b J) (hpq:b < p ∧ p < q)
   (he:x=u+v) (hea:x+a=s+t) (heb:x+b=p+q) :
   x=(a+b)*(J+1):=by
 have hb2a:b-a≠a:=by omega
 have hb3a:b-a≠2*a:=by omega
 have hdb:b-a≠b:=by omega
 have hd0:b-a≠0:=by omega
 have ha0:a≠0:=by omega
 have habn:a≠b:=by omega
 have ha2a:2*a≠a:=by omega
 have ha2z:2*a≠0:=by omega
 let m:=a+b
 have hmaeq:m=a+b:=rfl
 have hm:0 < m:=by dsimp [m]; omega
 have hthree:3*m ≤ m*J:=by
   simpa [Nat.mul_comm] using Nat.mul_le_mul_left m hJ
 have hn:=p631_norm_residues a b ha hab
 have hma:a%m=a:=Nat.mod_eq_of_lt (by dsimp [m]; omega)
 have hmb:b%m=b:=Nat.mod_eq_of_lt (by dsimp [m]; omega)
 have huu:=p631Family_pos_residue ha hab hu
 have hvv:=p631Family_pos_residue ha hab hv
 have hss:=p631Family_pos_residue ha hab hs
 have htt:=p631Family_pos_residue ha hab ht
 have hpp:=p631Family_pos_residue ha hab hp
 have hqq:=p631Family_pos_residue ha hab hq
 change _ % m = _ ∧ _ % m = _ at hn
 have hmod2a:(a+a)%m=2*a:=by rw [show a+a=2*a by omega]; exact hn.1
 have hmod2b:(b+b)%m=b-a:=by rw [show b+b=2*b by omega]; exact hn.2
 have hmab:(a+b)%m=0:=Nat.mod_self m
 have hmba:(b+a)%m=0:=by rw [Nat.add_comm]; exact hmab
 change m*J < x at hx
 have hr:x%m=0 ∨ x%m=a ∨ x%m=b:=by
   have heR:x%m=(u%m+v%m)%m:=by rw [he, ← Nat.add_mod]
   rcases p631Family_residue ha hab hu with hU | hU | hU <;>
     rcases p631Family_residue ha hab hv with hV | hV | hV
   all_goals change _ % m = _ at hU hV
   all_goals rw [hU,hV] at heR
   all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at heR
   · exact Or.inl heR
   · exact Or.inr (Or.inl heR)
   · exact Or.inr (Or.inr heR)
   · exact Or.inr (Or.inl heR)
   · exfalso
     have huA:=huu.2.1 hU
     have hvA:=hvv.2.1 hV
     change u=a ∨ u=m+a at huA
     change v=a ∨ v=m+a at hvA
     have hm':m=a+b:=rfl
     omega
   · exact Or.inl heR
   · exact Or.inr (Or.inr heR)
   · exact Or.inl heR
   · exfalso
     have huB:=huu.2.2 hU
     have hvB:=hvv.2.2 hV
     change u=b ∨ u=m+b at huB
     change v=b ∨ v=m+b at hvB
     have hm':m=a+b:=rfl
     omega
 have pairA:(x%m+a)%m=(s%m+t%m)%m:=by
   have h:=congrArg (·%m) hea
   rw [Nat.add_mod x a m,Nat.add_mod s t m,hma] at h
   exact h
 have pairB:(x%m+b)%m=(p%m+q%m)%m:=by
   have h:=congrArg (·%m) heb
   rw [Nat.add_mod x b m,Nat.add_mod p q m,hmb] at h
   exact h
 rcases hr with hr | hr | hr
 · rw [hr,zero_add,hma] at pairA
   have hBound (z:ℕ) (hz:z∈p631Family a b J) (hz0:z%m=0):z ≤ m*J:=by
     obtain ⟨j,hj,rfl⟩:=(p631Family_pos_residue ha hab hz).1 hz0
     exact Nat.mul_le_mul_left m hj
   have hle:x ≤ m*(J+1):=by
     rw [Nat.mul_succ]
     rcases p631Family_residue ha hab hs with hS | hS | hS <;>
       rcases p631Family_residue ha hab ht with hT | hT | hT
     all_goals change _ % m = _ at hS hT
     all_goals rw [hS,hT] at pairA
     all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at pairA
     · exact (ha0 pairA).elim
     · have hS':=hBound s hs hS
       have hT':=htt.2.1 hT
       change t=a ∨ t=m+a at hT'
       omega
     · exact (habn pairA).elim
     · have hT':=hBound t ht hT
       have hS':=hss.2.1 hS
       change s=a ∨ s=m+a at hS'
       omega
     · exact (ha2a pairA.symm).elim
     · exact (ha0 pairA).elim
     · exact (habn pairA).elim
     · exact (ha0 pairA).elim
     · exact (hb2a pairA.symm).elim
   obtain ⟨r,hrx⟩:=Nat.dvd_of_mod_eq_zero hr
   have hJr:J < r:=by
     by_contra! h
     have:=Nat.mul_le_mul_left m h
     omega
   have hrJ:r ≤ J+1:=by
     by_contra! h
     have:=Nat.mul_lt_mul_of_pos_left h hm
     omega
   rwa [show r=J+1 by omega] at hrx
 · rw [hr,hmod2a] at pairA
   rcases p631Family_residue ha hab hs with hS | hS | hS <;>
     rcases p631Family_residue ha hab ht with hT | hT | hT
   all_goals change _ % m = _ at hS hT
   all_goals rw [hS,hT] at pairA
   all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at pairA
   · exact (ha2z pairA).elim
   · exact (ha2a pairA).elim
   · exact (hb₂ pairA.symm).elim
   · exact (ha2a pairA).elim
   · have hS':=hss.2.1 hS
     have hT':=htt.2.1 hT
     omega
   · exact (ha2z pairA).elim
   · exact (hb₂ pairA.symm).elim
   · exact (ha2z pairA).elim
   · exact (hb3a pairA.symm).elim
 · rw [hr,hmod2b] at pairB
   rcases p631Family_residue ha hab hp with hP | hP | hP <;>
     rcases p631Family_residue ha hab hq with hQ | hQ | hQ
   all_goals change _ % m = _ at hP hQ
   all_goals rw [hP,hQ] at pairB
   all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at pairB
   · exact (hd0 pairB).elim
   · exact (hb2a pairB).elim
   · exact (hdb pairB).elim
   · exact (hb2a pairB).elim
   · exact (hb3a pairB).elim
   · exact (hd0 pairB).elim
   · exact (hdb pairB).elim
   · exact (hd0 pairB).elim
   · have hP':=hpp.2.2 hP
     have hQ':=hqq.2.2 hQ
     omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
def end_family_count {a b K:ℕ} (ha:0 < a) (hab:a < b)
   (hb2:b ≠ 2*a) (hb3:b ≠ 3*a) (hK:3 ≤ K) :
   let t:=a+b
   let A:Finset ℕ:={a,b,t+a,t+b} ∪ (Icc 0 K).image (t*·)
   4*K+5 ≤ (R A).card:=by
 dsimp only
 let t:=a+b
 let A:Finset ℕ:={a,b,t+a,t+b} ∪ (Icc 0 K).image (t*·)
 change 4*K+5 ≤ (R A).card
 let M:=(Icc 1 (2*K-1)).image (t*·)
 let B:=(range (K+2)).image (fun j => a+t*j)
 let C:=(range (K+2)).image (fun j => b+t*j)
 have ht:0 < t:=by omega
 have hinj:Function.Injective (t*·):=fun i j h => Nat.eq_of_mul_eq_mul_left ht h
 have hM:M.card=2*K-1:=by
   rw [card_image_of_injective _ hinj,Nat.card_Icc]
   omega
 have hB:B.card=K+2:=by
   rw [card_image_of_injective _ (fun i j h => hinj (Nat.add_left_cancel h)),card_range]
 have hC:C.card=K+2:=by
   rw [card_image_of_injective _ (fun i j h => hinj (Nat.add_left_cancel h)),card_range]
 have hmodM {x:ℕ} (hx:x ∈ M):x%t=0:=by
   obtain ⟨j,_,rfl⟩:=mem_image.mp hx
   simp
 have hmodB {x:ℕ} (hx:x ∈ B):x%t=a:=by
   obtain ⟨j,_,rfl⟩:=mem_image.mp hx
   rw [Nat.add_mod]
   simp [Nat.mod_eq_of_lt (show a<t by omega)]
 have hmodC {x:ℕ} (hx:x ∈ C):x%t=b:=by
   obtain ⟨j,_,rfl⟩:=mem_image.mp hx
   rw [Nat.add_mod]
   simp [Nat.mod_eq_of_lt (show b<t by omega)]
 have hrA:(t+2*a)%t=2*a:=by
   rw [Nat.add_mod]
   simp [Nat.mod_eq_of_lt (show 2*a<t by omega)]
 have hrB:(t+2*b)%t=b-a:=by
   rw [show t+2*b=(b-a)+2*t by omega, Nat.add_mod]
   simp [Nat.mod_eq_of_lt (show b-a<t by omega)]
 have hMB:Disjoint M B:=by
   rw [disjoint_left]
   intro x hx hy
   have:=hmodM hx
   have:=hmodB hy
   omega
 have hMBC:Disjoint (M ∪ B) C:=by
   rw [disjoint_left]
   intro x hx hy
   have:=hmodC hy
   rcases mem_union.mp hx with h | h
   · have:=hmodM h; omega
   · have:=hmodB h; omega
 have hsmallA:t+2*a ∉ (M ∪ B) ∪ C:=by
   intro h
   simp only [mem_union] at h
   rcases h with (h | h) | h
   · have:=hmodM h; omega
   · have:=hmodB h; omega
   · have:=hmodC h; omega
 have hsmallB:t+2*b ∉ insert (t+2*a) ((M ∪ B) ∪ C):=by
   intro h
   simp only [mem_insert,mem_union] at h
   rcases h with h | ((h | h) | h)
   · omega
   · have:=hmodM h; omega
   · have:=hmodB h; omega
   · have:=hmodC h; omega
 have hAP (j:ℕ) (hj:j ≤ K):t*j ∈ A :=
   mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,hj⟩,rfl⟩))
 have haa:a ∈ A:=mem_union.mpr (Or.inl (by simp))
 have hbb:b ∈ A:=mem_union.mpr (Or.inl (by simp))
 have hta:t+a ∈ A:=mem_union.mpr (Or.inl (by simp))
 have htb:t+b ∈ A:=mem_union.mpr (Or.inl (by simp))
 have hMR:M ⊆ R A:=by
   intro x hx
   obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
   obtain ⟨hj1,hj2⟩:=mem_Icc.mp hj
   by_cases hjK:j ≤ K
   · exact mem_R.mpr ⟨t*0,hAP 0 (by omega),t*j,hAP j hjK,
       fun h => by have:=hinj h; omega,by simp⟩
   · exact mem_R.mpr ⟨t*K,hAP K le_rfl,t*(j-K),hAP _ (by omega),
       fun h => by have:=hinj h; omega,by rw [← Nat.mul_add,show K+(j-K)=j by omega]⟩
 have hblock {r:ℕ} (hr:0 < r) (hrt:r < t) (hrA:r ∈ A) (htrA:t+r ∈ A) :
     (range (K+2)).image (fun j => r+t*j) ⊆ R A:=by
   intro x hx
   obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
   have hj':=mem_range.mp hj
   have hdiv (i:ℕ):(t*i)%t=0:=by simp
   by_cases h:j ≤ K
   · refine mem_R.mpr ⟨r,hrA,t*j,hAP j h,?_,rfl⟩
     intro he
     have hrmod:=Nat.mod_eq_of_lt hrt
     rw [he,hdiv] at hrmod
     omega
   · have he:j=K+1:=by omega
     refine mem_R.mpr ⟨t+r,htrA,t*K,hAP K le_rfl,?_,?_⟩
     · intro he'
       have hrmod:(t+r)%t=r:=by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt hrt]
       rw [he',hdiv] at hrmod
       omega
     · rw [he,Nat.mul_succ]
       omega
 have hBR:B ⊆ R A:=hblock ha (by omega) haa hta
 have hCR:C ⊆ R A:=hblock (by omega) (by omega) hbb htb
 have hR1:t+2*a ∈ R A:=mem_R.mpr ⟨a,haa,t+a,hta,by omega,by omega⟩
 have hR2:t+2*b ∈ R A:=mem_R.mpr ⟨b,hbb,t+b,htb,by omega,by omega⟩
 have h:=card_le_card (insert_subset hR2 (insert_subset hR1 (union_subset (union_subset hMR hBR) hCR)))
 rw [card_insert_of_notMem hsmallB,card_insert_of_notMem hsmallA,
   card_union_of_disjoint hMBC,card_union_of_disjoint hMB,hM,hB,hC] at h
 omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
private def p631Prefix (A:Finset ℕ) (i:ℕ):Finset ℕ:=(range i).image (atRank A)
private def p631Prefix_filter {A:Finset ℕ} {i:ℕ} (hi:i < A.card) :
   p631Prefix A i=A.filter (· < atRank A i):=by
 ext x
 simp only [p631Prefix,mem_image,mem_range,mem_filter]
 constructor
 · rintro ⟨j,hj,rfl⟩
   exact ⟨atRank_mem (by omega),atRank_strict hi hj⟩
 · rintro ⟨hx,hlt⟩
   obtain ⟨j,hj,he⟩:=exists_atRank hx
   exact ⟨j,below_rank_index hj hi (he ▸ hlt),he⟩
private def p631Prefix_all (A:Finset ℕ):p631Prefix A A.card=A:=by
 ext x
 simp only [p631Prefix,mem_image,mem_range]
 constructor
 · rintro ⟨i,hi,rfl⟩
   exact atRank_mem hi
 · intro hx
   exact exists_atRank hx
private def p631Prefix_succ (A:Finset ℕ) (i:ℕ) :
   p631Prefix A (i+1)=insert (atRank A i) (p631Prefix A i):=by
 rw [p631Prefix,range_add_one,image_insert]
 rfl
private def p631Family_succ (a b J:ℕ) :
   p631Family a b (J+1)=insert ((a+b)*(J+1)) (p631Family a b J):=by
 ext x
 simp only [mem_p631Family,mem_insert]
 constructor
 · intro h
   rcases h with h | h | h | h | ⟨j,hj,h⟩
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (Or.inl h))
   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
   · by_cases hj':j ≤ J
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hj',h⟩))))
     · have hJ:j=J+1:=by omega
       exact Or.inl (by simpa only [hJ] using h)
 · rintro (h | h)
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨J+1,le_rfl,h⟩)))
   · rcases h with h | h | h | h | ⟨j,hj,h⟩
     · exact Or.inl h
     · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr (Or.inl h))
     · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
     · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,by omega,h⟩)))
private def p631Family_three (a b:ℕ) :
   p631Family a b 3={0,a,b,a+b,2*a+b,a+2*b,2*a+2*b,3*(a+b)}:=by
 ext x
 simp only [mem_p631Family,mem_insert,mem_singleton]
 constructor
 · rintro (h | h | h | h | ⟨j,hj,h⟩)
   · omega
   · omega
   · omega
   · omega
   · interval_cases j <;> simp_all <;> omega
 · intro h
   rcases h with h | h | h | h | h | h | h | h
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,by decide,by omega⟩)))
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1,by decide,by omega⟩)))
   · exact Or.inr (Or.inr (Or.inl (by omega)))
   · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨2,by decide,by omega⟩)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨3,by decide,by omega⟩)))
private def p631_join_head {A:Finset ℕ} {a b c d e f:ℕ} (hk:8 ≤ A.card)
   (hf:f=atRank A 6) (h6:A.filter (· < f)={0,a,b,c,d,e}) :
   A.filter (· ≤ f)={0,a,b,c,d,e,f}:=by
 have h7:=p631_append_prefix (A:=A) (i:=6) (by omega)
 rw [←hf,h6] at h7
 have he:A.filter (· ≤ f)=A.filter (· < atRank A 7):=by
   ext x
   simp only [mem_filter]
   constructor
   · rintro ⟨hx,hxf⟩
     have hlt:=atRank_strict (A:=A) (by omega:7 < A.card) (by decide:6 < 7)
     rw [←hf] at hlt
     exact ⟨hx,hxf.trans_lt hlt⟩
   · rintro ⟨hx,hx7⟩
     refine ⟨hx,?_⟩
     by_contra! h
     exact atRank_next_gap (A:=A) (i:=6) (by omega) hx (by rwa [hf] at h) hx7
 rw [he,h7]
 ext x
 simp only [mem_insert,mem_singleton]
 tauto
end OMA.FL.S2
namespace OMA.FL.S2
open Finset
private def p631_full_family {A:Finset ℕ} {a b:ℕ}
   (hk:8 ≤ A.card) (ha:0 < a) (hab:a < b) (hb₂:b≠2*a) (hb₃:b≠3*a)
   (h8:p631Prefix A 8=p631Family a b 3)
   (hGen:∀ i, 8 ≤ i → i < A.card →
     p631Gen (A.filter (· < atRank A i)) (atRank A i) 0 ∧
     p631Gen (A.filter (· < atRank A i)) (atRank A i) a ∧
     p631Gen (A.filter (· < atRank A i)) (atRank A i) b) :
   A=p631Family a b (A.card-5):=by
 have hAll (n:ℕ) (hn:n+8 ≤ A.card) :
     p631Prefix A (n+8)=p631Family a b (n+3):=by
   induction n with
   | zero => exact h8
   | succ n ih =>
     let i:=n+8
     let J:=n+3
     have hi:i < A.card:=by dsimp [i]; omega
     have hJ:3 ≤ J:=by dsimp [J]; omega
     have hp:p631Prefix A i=p631Family a b J:=ih (by omega)
     have hiF:=hGen i (by dsimp [i]; omega) hi
     rw [←p631Prefix_filter hi,hp] at hiF
     obtain ⟨⟨u,hu,v,hv,hu0,huv,h₀⟩,⟨s,hs,t,ht,hsa,hst,h₁⟩,⟨p,hp',q,hq,hpb,hpq,h₂⟩⟩:=hiF
     have hm:(a+b)*J∈p631Prefix A i:=hp.symm ▸
       (mem_p631Family.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,le_rfl,rfl⟩)))))
     rw [p631Prefix_filter hi] at hm
     have hval:=p631_next_multiple ha hab hb₂ hb₃ hJ (mem_filter.mp hm).2 hu hv
       ⟨hu0,huv⟩ hs ht ⟨hsa,hst⟩ hp' hq ⟨hpb,hpq⟩ (by simpa using h₀) h₁ h₂
     change p631Prefix A (i+1)=p631Family a b (J+1)
     rw [p631Prefix_succ A i,hp,p631Family_succ a b J,hval]
 have h:=hAll (A.card-8) (by omega)
 rwa [show A.card-8+8=A.card by omega,show A.card-8+3=A.card-5 by omega,p631Prefix_all] at h
set_option maxHeartbeats 6000000 in
def p6_31:P6_31:=by
 intro A L a b c d f hk hN ha hc hrc hd hrd hf hrf hsmall hce hde hGA hGB hGC
 have ha0:=ha.1
 have hab:=ha.2.1
 have h0:=atRank_zero_of_mem hN.1
 obtain ⟨h₁,h₂⟩:=A12_eq_atRank (by omega) hN.1 ha
 have h₃:=rank_eq_of_count hc hrc
 have h₄:=rank_eq_of_count hd hrd
 have h₆:=rank_eq_of_count hf hrf
 have hA:Gen5 (P10Tail A (atRank A 0)):=by rw [h0]; exact p631_gen_erase hGA
 have hB:Gen5 (P10Tail A (atRank A 1)):=by rw [←h₁,(claim2_split_tails ha).1]; exact hGB
 have hC:Gen5 (P10Tail A (atRank A 2)):=by rw [←h₂,p631_tail_two ha]; exact hGC
 have hGI:GenI A a b:=by
   intro x hx hn₀ hn₁ hn₂
   have hca:c∈R (A.erase 0) :=
     mem_R.mpr ⟨a,mem_erase.mpr ⟨by omega,ha.2.2.1⟩,
       b,mem_erase.mpr ⟨by omega,ha.2.2.2.1⟩,by omega,by omega⟩
   by_cases hxc:x=c
   · simpa [hxc] using hca
   obtain ⟨i,hi,he⟩:=exists_atRank hx
   have h4:4 ≤ i:=by
     by_contra! h
     interval_cases i
     · exact hn₀ (by omega)
     · exact hn₁ (by omega)
     · exact hn₂ (by omega)
     · exact hxc (by omega)
   exact hGA x hx (he ▸ (show 4 ≤ (A.filter (· < atRank A i)).card by rw [atRank_rank hi]; exact h4))
 have hg:=claim2_gcd hN.2.2.2 hGI
 have hnot (m:ℕ) (hm:m=2 ∨ m=3):b≠m*a:=by
   intro he
   have hdvd:a∣1:=hg ▸ Nat.dvd_gcd (dvd_refl a) (he ▸ dvd_mul_left a m)
   have h1:=Nat.dvd_one.mp hdvd
   rcases hm with h | h <;> rw [h] at he <;> omega
 have hb₂:=hnot 2 (Or.inl rfl)
 have hb₃:=hnot 3 (Or.inr rfl)
 obtain ⟨_,_,hpre⟩:=claim2_first_values hN.1 ha hGI hc hrc hd hrd
 let e:=atRank A 5
 have he:e∈A:=atRank_mem (by omega)
 have heR:(A.filter (· < e)).card=5:=atRank_rank (by omega)
 have hpre5:=below_five_eq hd he hrd heR hpre
 have hde':d < e:=by rw [←h₄]; exact atRank_strict (by omega) (by decide)
 have hef:e < f:=by rw [←h₆]; exact atRank_strict (by omega) (by decide)
 have g0 {i:ℕ} (hi:i < A.card) (hj:4 ≤ i) :
     p631Gen (A.filter (· < atRank A i)) (atRank A i) 0:=by
   have h:=p631_rank_generation hi (by omega:0+4 ≤ i) hA
   simpa only [p631Gen,h0] using h
 have g1 {i:ℕ} (hi:i < A.card) (hj:5 ≤ i) :
     p631Gen (A.filter (· < atRank A i)) (atRank A i) a:=by
   have h:=p631_rank_generation hi (by omega:1+4 ≤ i) hB
   simpa only [p631Gen,←h₁] using h
 have g2 {i:ℕ} (hi:i < A.card) (hj:6 ≤ i) :
     p631Gen (A.filter (· < atRank A i)) (atRank A i) b:=by
   have h:=p631_rank_generation hi (by omega:2+4 ≤ i) hC
   simpa only [p631Gen,←h₂] using h
 have cde:d=2*a+b:=by omega
 have hp5:A.filter (· < e)={0,a,b,a+b,2*a+b}:=by rw [hpre5,hce,cde]
 have gd5A:=g0 (i:=5) (by omega) (by decide)
 have gd5B:=g1 (i:=5) (by omega) (by decide)
 change p631Gen (A.filter (· < e)) e 0 at gd5A
 change p631Gen (A.filter (· < e)) e a at gd5B
 rw [hp5] at gd5A gd5B
 have h5:=p631_fifth ha0 hab hb₃ (by omega) gd5A gd5B
 have hp6:=p631_append_prefix (A:=A) (i:=5) (by omega)
 change A.filter (· < atRank A 6)=insert e (A.filter (· < e)) at hp6
 rw [h₆,hp5] at hp6
 have hp6':A.filter (· < f)={0,a,b,a+b,2*a+b,e}:=by
   rw [hp6]
   ext x
   simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
 have gd6B:=g1 (i:=6) (by omega) (by decide)
 have gd6C:=g2 (i:=6) (by omega) (by decide)
 rw [h₆,hp6'] at gd6B gd6C
 obtain ⟨heq,hfcase⟩:=p631_sixth ha0 hab hb₂ hb₃ (by omega) hef h5 gd6B gd6C
 have hjoin:=p631_join_head hk h₆.symm hp6'
 rcases hfcase with ⟨hfval,hRatio⟩ | hfval
 · left
   refine ⟨hfval,?_⟩
   obtain ⟨ha₂,hb₃'⟩:=p631_ratio hg hRatio
   have h9:f=9:=by omega
   have h8:e=8:=by omega
   rw [ha₂,hb₃',h8,h9] at hjoin
   have hh:A.filter (fun x => a ≤ x ∧ x ≤ f) = (A.filter (· ≤ f)).filter (a ≤ ·):=by
     ext x
     simp only [mem_filter]
     tauto
   rw [hh,ha₂,h9,hjoin]
   decide
 · right
   refine ⟨hfval,?_⟩
   have hp7:=p631_append_prefix (A:=A) (i:=6) (by omega)
   rw [h₆,hp6',heq,hfval] at hp7
   have hp7':A.filter (· < atRank A 7)={0,a,b,a+b,2*a+b,a+2*b,2*a+2*b}:=by
     rw [hp7]
     ext x
     simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
   have gd7A:=g0 (i:=7) (by omega) (by decide)
   have gd7B:=g1 (i:=7) (by omega) (by decide)
   have gd7C:=g2 (i:=7) (by omega) (by decide)
   rw [hp7'] at gd7A gd7B gd7C
   have hlt:=atRank_strict (A:=A) (by omega:7 < A.card) (by decide:6 < 7)
   rw [h₆,hfval] at hlt
   have h7:=p631_seventh ha0 hab hb₂ hb₃ hlt gd7A gd7B gd7C
   have hp8:p631Prefix A 8=p631Family a b 3:=by
     rw [show (8:ℕ)=7+1 by decide,p631Prefix_succ,p631Prefix_filter (by omega:7 < A.card),
       hp7',h7,p631Family_three]
     ext x
     simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
   have hFinal:=p631_full_family hk ha0 hab hb₂ hb₃ hp8 (fun i hi hik =>
     ⟨g0 hik (by omega),g1 hik (by omega),g2 hik (by omega)⟩)
   have hcount:=end_family_count ha0 hab hb₂ hb₃ (by omega:3 ≤ A.card-5)
   change 4*(A.card-5)+5 ≤ (R (p631Family a b (A.card-5))).card at hcount
   rw [←hFinal] at hcount
   omega
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL
end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL OMA.S_arxiv_2402_01471
def case3cHH3 :
 ∀ (A:Finset ℕ) (l:ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
   2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
   (∀ (B:Finset ℕ) (m:ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B →
     (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) →
   (∀ (A:Finset ℕ) (l:ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
     2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
     3 * A.card - 7 ≤ (restrictedSumset A).card) →
   (∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
     A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨
       (A.card = 7 ∧ ∃ p q:ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
         A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) →
   (∀ (A:Finset ℕ) (l:ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
     (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 →
     3 * A.card - 7 ≤ (restrictedSumset A).card ∧
     ((restrictedSumset A).card = 3 * A.card - 7 →
       (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪
         (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
       (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪
         (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) →
   ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) →
   ¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) →
   (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card + z ≤ l + 8) →
   (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 * A.card + y ≤ z + 8) →
   (∀ (B:Finset ℕ) (m:ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 →
     (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 →
     B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → 3 * B.card - 5 ≤ (restrictedSumset B).card) →
   3 * A.card - 7 ≤ (restrictedSumset A).card:=by
 intro A l hk h0 hl hle hg hlarge hsec hBF hG hBC hF np1 nq2 hq3 hrgn hp16
 have hF':F:=fun B m h3 hN hLD => hF B m h3 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 hLD.1 hLD.2
 have hG':G:=fun B m h7 hN h2 hs => hG B m h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2 hs
 have hBC':BC:=fun B m h3 h9 hN h2 => hBC B m h3 h9 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2
 have hFact:FactA:=factA hF' hG' p12 p6_30
 have hBF':BF A.card:=fun B m h3 hlt h7 hN h2 =>
   hBF B m h3 hlt h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2
 rcases case_ctx6 hG' p12 hk ⟨h0,hl,hle,hg⟩ hlarge hsec hBF' np1 nq2 with
     hdone | ⟨a,b,hctx⟩
 · exact hdone
 have h12:=hctx.1.2.2.2.2.1
 obtain ⟨u,hu,v,hv,z,hz,hu0,huv,hzl,hz8⟩:=hrgn
 have hbv:b ≤ v:=h12.2.2.2.2.2 v hv (by omega)
   (fun h => by have:=h12.2.2.2.2.1 u hu (by omega); omega)
 rcases claim2_long hG' p12 hFact p6_30 hctx ⟨z,hz,hzl,by omega⟩ with hdone | hnf
 · exact hdone
 obtain ⟨x,hx,y,hy,w,hw,hx0,hxy,hyw,hwl⟩:=hq3
 have h3:3 ≤ (A.filter (· < w)).card:=by
   have hsub:({0,x,y}:Finset ℕ) ⊆ A.filter (· < w):=by
     intro v hv
     simp only [mem_insert, mem_singleton] at hv
     rcases hv with rfl | rfl | rfl
     · exact mem_filter.2 ⟨h0,by omega⟩
     · exact mem_filter.2 ⟨hx,by omega⟩
     · exact mem_filter.2 ⟨hy,hyw⟩
   have:=card_le_card hsub
   rwa [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
     card_pair (by omega)] at this
 have hp16':P16:=fun B m hk hN hLD h5 h8 =>
   hp16 B m hk hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 hLD.1 hLD.2 h5 h8
 exact claim3 hG' p12 hFact hBC' hp16' p6_31 A l a b _ _ hctx hnf
   (by have:=atRank3_le hw h3; omega)
end OMA.FL.S2
theorem sub_H3:OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1.H3:=OMA.FL.S2.case3cHH3
end
theorem OMA.solution:OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1.H3 :=
 OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1.main sub_H1 sub_H2 sub_H3
