import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1
/- 基于 anthropics/formal-math 的 vp-vnp/NS1/Machine.lean 和 Paper/Universal.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0.
将通用自动机定理表述为保持树编码及每条接受运行的模拟。 -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
open OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1
open Finset MvPolynomial
open scoped Classical
lemma simulation : ∃ p : Prop, p ↔
    ∀ (A : Type) [CommRing A] (θ : List Bool → A), (Function.support θ).Finite →
    ∃ (T F R : Type) (nil : T) (cons : T → T → T) (hd tl : T → T)
      (sz len : T → ℕ) (path : T → List Bool)
      (q : T → F) (id : F) (fst snd : F → F) (pair : F → F → F) (cond : F → F → F → F)
      (app : F → F → F) (coin fail : F) (wt bill : F → F) (read : T → F)
      (mk : ℕ → A → List (List Bool) → T → R) (c : R → ℕ) (v : R → A) (b : R → List (List Bool))
      (out : R → T) (ev : F → T → List R → Prop),
      let tick := fun r y => mk (c r + 1) (v r) (b r) y
      let step := fun r s => mk (c r + c s) (v r * v s) (b r ++ b s) (out s)
      (∀ x y, cons x y ≠ nil) ∧ (∀ x y, hd (cons x y) = x) ∧ (∀ x y, tl (cons x y) = y) ∧
      hd nil = nil ∧ tl nil = nil ∧ sz nil = 1 ∧ (∀ x y, sz (cons x y) = sz x + sz y + 1) ∧
      len nil = 0 ∧ (∀ x y, len (cons x y) = len y + 1) ∧ path nil = [] ∧
      (∀ x y, path (cons x y) = decide (x ≠ nil) :: path y) ∧
      (∀ n a l t, c (mk n a l t) = n ∧ v (mk n a l t) = a ∧ b (mk n a l t) = l ∧ out (mk n a l t) = t) ∧
      read nil = q nil ∧ (∀ o a, read (cons o a) = match len o with
        | 0 => q a
        | 1 => id
        | 2 => fst (read a)
        | 3 => snd (read a)
        | 4 => pair (read (hd a)) (read (tl a))
        | 5 => cond (read (hd a)) (read (hd (tl a))) (read (tl (tl a)))
        | 6 => app (read (hd a)) (read (tl a))
        | 7 => coin
        | 8 => fail
        | 9 => wt (read a)
        | 10 => bill (read a)
        | _ => fail) ∧
      (∀ a x, ev (q a) x [mk 1 1 [] a]) ∧ (∀ x, ev id x [mk 1 1 [] x]) ∧
      (∀ a x l, ev a x l → ev (fst a) x (l.map fun r => tick r (hd (out r)))) ∧
      (∀ a x l, ev a x l → ev (snd a) x (l.map fun r => tick r (tl (out r)))) ∧
      (∀ a d x l m, ev a x l → ev d x m →
        ev (pair a d) x (l.flatMap fun r => m.map fun s => tick (step r s) (cons (out r) (out s)))) ∧
      (∀ a d e x l (L : R → List R), ev a x l →
        (∀ r ∈ l, out r ≠ nil → ev d x (L r)) → (∀ r ∈ l, out r = nil → ev e x (L r)) →
        ev (cond a d e) x (l.flatMap fun r => (L r).map fun s => tick (step r s) (out s))) ∧
      (∀ a d x l m (L : R → R → List R), ev a x l → ev d x m →
        (∀ r ∈ l, ∀ s ∈ m, ev (read (out r)) (out s) (L r s)) →
        ev (app a d) x (l.flatMap fun r => m.flatMap fun s => (L r s).map fun u => tick (step (step r s) u) (out u))) ∧
      (∀ x, ev coin x [mk 1 1 [] nil, mk 1 1 [] (cons nil nil)]) ∧ (∀ x, ev fail x []) ∧
      (∀ a x l, ev a x l → ev (wt a) x (l.map fun r => mk (c r + 1) (v r * θ (path (out r))) (b r) nil)) ∧
      (∀ a x l, ev a x l → ev (bill a) x (l.map fun r => mk (c r + 1) (v r) (b r ++ [path (out r)]) nil)) ∧
      ∃ (S Γ Q Z : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Z) (_ : DecidableEq Z)
        (f : S → Bool → Z) (u : Unit → Z) (mu : Option (Z × Γ) → Matrix Q Q A)
        (i e : Q) (b0 b1 : Γ) (word : T → List Γ) (C : ℕ),
        Function.Bijective (Sum.elim (Function.uncurry f) u) ∧
        word nil = [b0] ∧ (∀ x y, word (cons x y) = b1 :: (word x ++ word y)) ∧
        ∀ (z : T) (l : List R) (τ t : ℕ), ev (read (hd z)) (tl z) l → (∀ r ∈ l, b r = [] ∧ c r ≤ τ) →
        C * (sz z + τ) * (Nat.log 2 (sz z + τ) + 1)^2 ≤ t →
        (∑ o : Fin t → Option (Z × Γ),
          let emit := fun j => (((List.ofFn o).reduceOption.filter fun a => a.1 = j).map Prod.snd)
          if (∀ s, emit (f s false) = emit (f s true)) ∧ ∀ j, emit (u j) = word z then
            ((List.ofFn o).map mu).prod i e else 0) = (l.map v).sum := by
  exact ⟨_, Iff.rfl⟩

def H1 : Prop := simulation.choose

def H2 : Prop := simulation.choose → ∀ (F : Type) [Field F], (finite_laws F).choose →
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

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1.H2 := fun a b => b a

end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
