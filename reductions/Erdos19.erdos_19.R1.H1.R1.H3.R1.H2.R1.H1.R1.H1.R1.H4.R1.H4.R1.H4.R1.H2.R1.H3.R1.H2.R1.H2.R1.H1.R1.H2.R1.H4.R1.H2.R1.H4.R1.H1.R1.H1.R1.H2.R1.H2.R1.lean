import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Finite n=13 reduction for Erdos #19. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,2,2,2,2,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 0) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 1) → #(b₁ ∩ b₂) = 1 → let S := fun k : Fin 7 => (L3.filter fun b => ∃ h, c3 ⟨b, h⟩ = c7 k).biUnion id;
#(S 6 ∩ ((univ \ S 0) ∩ (univ \ S 1))) ≤ 1 → (∃ v : Fin 13, 11 ≤ #(L.filter fun e => #e = 2 ∧ v ∈ e) ∨ (#(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 ∧ v ∈ S 6)) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,2,2,2,2,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 0) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 1) → #(b₁ ∩ b₂) = 1 → let S := fun k : Fin 7 => (L3.filter fun b => ∃ h, c3 ⟨b, h⟩ = c7 k).biUnion id;
#(S 6 ∩ ((univ \ S 0) ∩ (univ \ S 1))) ≤ 1 → ((∀ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) ≤ 10 ∧ (#(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 → v ∉ S 6)) ∧ ∃ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 ∧ v ∉ S 0) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,2,2,2,2,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 0) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 1) → #(b₁ ∩ b₂) = 1 → let S := fun k : Fin 7 => (L3.filter fun b => ∃ h, c3 ⟨b, h⟩ = c7 k).biUnion id;
#(S 6 ∩ ((univ \ S 0) ∩ (univ \ S 1))) ≤ 1 → ((∀ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) ≤ 10 ∧ (#(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 → v ∉ S 6)) ∧ (∀ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 → v ∈ S 0) ∧ ∃ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) = 10) → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,2,2,2,2,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 0) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 1) → #(b₁ ∩ b₂) = 1 → let S := fun k : Fin 7 => (L3.filter fun b => ∃ h, c3 ⟨b, h⟩ = c7 k).biUnion id;
#(S 6 ∩ ((univ \ S 0) ∩ (univ \ S 1))) ≤ 1 → (∀ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) ≤ 9) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2 hI S hU01
  by_cases hb01 : (∃ v : Fin 13, 11 ≤ #(L.filter fun e => #e = 2 ∧ v ∈ e) ∨ (#(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 ∧ v ∈ S 6))
  · exact h1 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2 hI hU01 hb01
  · have hnot01 : (∀ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) ≤ 10 ∧ (#(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 → v ∉ S 6)) := fun v => by push Not at hb01; have hv := hb01 v; exact ⟨by omega, hv.2⟩
    by_cases hb2 : ∃ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 ∧ v ∉ S 0
    · exact h2 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2 hI hU01 ⟨hnot01, hb2⟩
    · have hin0 : ∀ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) = 10 → v ∈ S 0 := fun v h10 => by by_contra hn; exact hb2 ⟨v, h10, hn⟩
      by_cases h10 : ∃ v : Fin 13, #(L.filter fun e => #e = 2 ∧ v ∈ e) = 10
      · exact h3 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2 hI hU01 ⟨hnot01, hin0, h10⟩
      · push Not at h10; exact h4 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2 hI hU01 (fun v => by have := (hnot01 v).1; have := h10 v; omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
