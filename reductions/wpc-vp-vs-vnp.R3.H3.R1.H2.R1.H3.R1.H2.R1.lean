import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1
/- 单位上三角群上的有限交换恒等式。逐项展开 Nc.G.Law 和 Nc.Tow.VLaws，
供相邻两个步骤在各自的有限指标类型上使用。
改自 anthropics/formal-math, vp-vnp/Nc/G/Defs.lean, Nc/Tow/FromPrice.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0. -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1
open Finset MvPolynomial OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1
open scoped Classical

lemma finite_laws (F : Type) [Field F] : ∃ p : Prop, p ↔
    ∃ h : ℕ, 3 ≤ h ∧
    let b : ℕ := 2 ^ (h * (h-1) / 2)
    let V := {a : Matrix.SpecialLinearGroup (Fin h) (ZMod 2) // ∀ i j, (j < i → a.1 i j = 0) ∧ a.1 i i = 1}
    ∃ (_ : Fintype V) (_ : DecidableEq V) (x : Fin (h - 1) → V → V),
      (∀ j k, (x j k).1.1 = Matrix.transvection (⟨j.1, by omega⟩ : Fin h) ⟨j.1+1, by omega⟩ 1 * k.1.1) ∧
      ∃ orient : ∀ j, ∃ f : V → Prop, ∀ k, f (x j k) ↔ ¬ f k,
      let N := {p : Fin (h-1) × V // (orient p.1).choose p.2}
      ∃ (A : Subring F) (_ : Algebra.FiniteType ℤ A)
        (D : Type) (_ : Fintype D) (_ : DecidableEq D) (R S E I : D → Type)
        (_ : ∀ j, Fintype (R j)) (_ : ∀ j, DecidableEq (R j))
        (_ : ∀ j, Fintype (S j)) (_ : ∀ j, DecidableEq (S j))
        (_ : ∀ j, Fintype (E j)) (_ : ∀ j, DecidableEq (E j))
        (_ : ∀ j, Fintype (I j)) (_ : ∀ j, DecidableEq (I j))
        (a z : ∀ j, S j → R j) (c d : ∀ j, E j → R j) (lam : D → ℕ)
        (lab : ∀ j, I j → Fin (lam j) → Bool) (len : ∀ j, I j → E j → ℕ)
        (tab : ∀ j (p : R j) (i : I j), ({e // a j e = p ∨ z j e = p} → Bool) →
          ((v : {v // c j v = p ∨ d j v = p}) → Fin (len j i v) → Bool) → A)
        (ro : ∀ j, R j ≃ V) (cn : ∀ j, E j ≃ N) (t : ℕ) (C : ℝ) (G : ℕ),
        (∀ j e, a j e ≠ z j e) ∧ (∀ j v, c j v ≠ d j v) ∧ (∀ j, Function.Injective (lab j)) ∧
        (∀ j (X : R j → S j → Bool), (if ∀ e, X (a j e) e = X (z j e) e then (1:A) else 0) =
          ∑ i, ∑ g : ∀ v, Fin (len j i v) → Bool, ∏ p, tab j p i (fun e => X p e) (fun v => g v)) ∧
        (∀ j (ι : R j → I j), (∀ v, ι (c j v) = ι (d j v)) → ∀ p q, ι p = ι q) ∧
        (∀ j v, s(ro j (c j v), ro j (d j v)) = s((cn j v).1.2, x (cn j v).1.1 (cn j v).1.2)) ∧
        (∀ j, 1 ≤ lam j) ∧ (∀ j, Nonempty (I j)) ∧ 0 < t ∧ 0 ≤ C ∧ (G : ℝ) ≤ 2 * C * (t : ℝ) ^ 2 ∧
        (∀ (n : Sym2 V → ℕ) (m : ℕ),
          √(((b : ℝ) * (b - 1) / 2) * ∑ q : Sym2 V, if q.IsDiag then 0 else (n q : ℝ)^2) ≤ (t : ℝ) * m →
            ∃ j, ∀ q : Sym2 V, ¬ q.IsDiag →
              n q ≤ (univ.filter fun e : S j => s(ro j (a j e), ro j (z j e)) = q).card * m) ∧
        (∀ j i, 1 * b * ∑ v, (lam j + len j i v) ^ 2 ≤ G) ∧ 1 + 8 * C ≤ (h:ℝ) / 4 ∧
        ∃ g : ℕ, 2 * C * (t:ℝ)^2 = g := by
  exact ⟨_, Iff.rfl⟩

def H1 : Prop := ∀ (F : Type) [Field F], (∃ u : ℕ, 2 ≤ u ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, 2 ≤ l →
    let h := l * u
    let V := {a : Matrix.SpecialLinearGroup (Fin h) (ZMod 2) // ∀ i j, (j < i → a.1 i j = 0) ∧ a.1 i i = 1}
    ∀ [Fintype V] (x : Fin (h - 1) → V → V),
      (∀ j k, (x j k).1.1 = Matrix.transvection (⟨j.1, by omega⟩ : Fin h) ⟨j.1+1, by omega⟩ 1 * k.1.1) →
      ∀ w : V → V → ℝ, (∀ (n : ℕ) (f : Fin n → V), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
        (∑ p, ∑ k, w p k ^ 2) / (Fintype.card V : ℝ) ^ 2 ≤
          C * ∑ j, (∑ k, w k (x j k) ^ 2) / (Fintype.card V : ℝ)) → (finite_laws F).choose

def H2 : Prop := ∀ (F : Type) [Field F], (finite_laws F).choose →
  ∀ G : ∀ n, MvPolynomial (Fin n × Fin n) F,
  (∀ {ι N V B : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (v : N → V) (w : N → B), Function.Surjective v → Function.Surjective w →
    ∀ (W : N → Bool → Bool → MvPolynomial ι F) (o : B → Option ι),
    (∀ i x y, W i x y ∈ ((match o (w i) with
      | none => Submodule.span F {1}
      | some j => Submodule.span F {X j, 1}) : Submodule F (MvPolynomial ι F))) →
    ∀ n : ℕ, 40 * Fintype.card N ≤ n →
    ∃ M : Fin n × Fin n → MvPolynomial ι F, (∀ q, (∃ b, M q = C b) ∨ ∃ (i : ι) (a b : F), M q = C a * X i + C b) ∧
      aeval M (G n) = ∑ x : V → Bool, ∑ r : B → Bool, ∏ i, W i (x (v i)) (r (w i))) →
  ∀ d : ℕ, ∃ N, ∀ n ≥ N, ∀ t ≤ n ^ d,
  ¬ ∃ l : ℕ → MvPolynomial (Fin n × Fin n) F,
    (∀ k < t, (∃ i, l k = X i) ∨ (∃ a, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < t, l k = G n

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1.H2 := by
  intro obtainLaws useLaws F _ h
  exact useLaws F (obtainLaws F h)

end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1
