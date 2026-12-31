import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- 改编自 anthropics/formal-math 的 vp-vnp/NS1/Machine.lean 及 Paper/Cuts.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0.
用构造式的闭包和保持运行的映射传递程序切分定理。 -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset MvPolynomial OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open scoped Classical
set_option maxHeartbeats 1500000 in
lemma closed {A : Type} [CommRing A] (θ : List Bool → A) (T F R : Type) (nil : T) (cons : T → T → T) (hd tl : T → T)
      (sz len : T → ℕ) (path : T → List Bool)
      (q : T → F) (id : F) (fst snd : F → F) (pair : F → F → F) (cond : F → F → F → F)
      (app : F → F → F) (coin fail : F) (wt bill : F → F) (read : T → F)
      (mk : ℕ → A → List (List Bool) → T → R) (c : R → ℕ) (v : R → A) (b : R → List (List Bool))
      (out : R → T) (ev : F → T → List R → Prop) :
    ∃ p : Prop, p ↔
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
      (∀ a x l, ev a x l → ev (bill a) x (l.map fun r => mk (c r + 1) (v r) (b r ++ [path (out r)]) nil)) := ⟨_, Iff.rfl⟩

lemma portable {A : Type} [CommRing A] (θ : List Bool → A)
    (U B : Type) (z : U) (push : U → U → U) (readU : U → U → List B → Prop)
    (cost : B → ℕ) (val : B → A) (log : B → List (List Bool)) (result : B → U) :
    ∃ p : Prop, p ↔
    ∀ (T F R : Type) (nil : T) (cons : T → T → T) (hd tl : T → T)
      (sz len : T → ℕ) (path : T → List Bool)
      (q : T → F) (id : F) (fst snd : F → F) (pair : F → F → F) (cond : F → F → F → F)
      (app : F → F → F) (coin fail : F) (wt bill : F → F) (read : T → F)
      (mk : ℕ → A → List (List Bool) → T → R) (c : R → ℕ) (v : R → A) (b : R → List (List Bool))
      (out : R → T) (ev : F → T → List R → Prop),
      (closed θ T F R nil cons hd tl sz len path q id fst snd pair cond app coin fail wt bill read mk c v b out ev).choose →
      ∃ (f : U → T) (g : B → R),
        f z = nil ∧ (∀ a b, f (push a b) = cons (f a) (f b)) ∧
        (∀ r, c (g r) = cost r) ∧ (∀ r, v (g r) = val r) ∧ (∀ r, b (g r) = log r) ∧
        (∀ r, out (g r) = f (result r)) ∧
        ∀ p x l, readU p x l → ev (read (f p)) (f x) (l.map g) := ⟨_, Iff.rfl⟩

set_option maxHeartbeats 1500000 in
lemma cuts {A : Type} [CommRing A] (θ : List Bool → A) (H C₀ v₀ : ℕ) :
    ∃ p : Prop, p ↔
    ∃ (T F R : Type) (nil : T) (cons : T → T → T) (hd tl : T → T)
      (sz len : T → ℕ) (path : T → List Bool)
      (q : T → F) (id : F) (fst snd : F → F) (pair : F → F → F) (cond : F → F → F → F)
      (app : F → F → F) (coin fail : F) (wt bill : F → F) (read : T → F)
      (mk : ℕ → A → List (List Bool) → T → R) (c : R → ℕ) (v : R → A) (b : R → List (List Bool))
      (out : R → T) (ev : F → T → List R → Prop),
      (closed θ T F R nil cons hd tl sz len path q id fst snd pair cond app coin fail wt bill read mk c v b out ev).choose ∧
      (portable θ T R nil cons (fun p => ev (read p)) c v b out).choose ∧
      (∀ P : T → Prop, P nil → (∀ a b, P a → P b → P (cons a b)) → ∀ a, P a) ∧
      ∃ (items : T → List T) (runs : T → T → List R),
        items nil = [] ∧ (∀ a b, items (cons a b) = a :: items b) ∧
        (∀ u x l, ev (read u) x l → runs u x = l) ∧
        let plain := fun k x => ev (read (hd x)) (tl x) (runs (hd x) (tl x)) ∧
          ∀ r ∈ runs (hd x) (tl x), b r = [] ∧ c r ≤ k
        let pv := fun x => ((runs (hd x) (tl x)).map v).sum
        ∀ n, v₀ ≤ n → ∀ α τ s, (Nat.log 2 n + 1) ^ (C₀ * α) ≤ n → n ^ H ≤ τ → τ ≤ n ^ (H * α) →
          s * n ^ 48 ≤ τ → ∃ G, sz G ≤ n ^ H ∧
          (∀ x, sz x ≤ s → ev (read G) x (runs G x) ∧
            ∀ r ∈ runs G x, b r = [] ∧ c r * n ^ 24 ≤ τ ∧ (items (out r)).length * n ^ H ≤ τ * n ^ 2 ∧
              ∀ y ∈ items (out r), sz y ≤ n ^ (H-32)) ∧
          (∀ x, sz x ≤ s → plain τ x →
            (∀ r ∈ runs G x, ∀ y ∈ items (out r), plain (n ^ H) y) ∧
            pv x = ((runs G x).map fun r => v r * ((items (out r)).map pv).prod).sum) := ⟨_, Iff.rfl⟩

def H1 : Prop := treeData.choose → simulation.choose → ∀ (K : Type) [Field K], (finite_laws K).choose →
    ∃ (A : Subring K) (_ : Algebra.FiniteType ℤ A) (θ : List Bool → A) (h C₀ v₀ : ℕ),
      (Function.support θ).Finite ∧ 17 ≤ h ∧ (cuts θ (16 * h) C₀ v₀).choose

def H2 : Prop := (∀ (K : Type) [Field K], (finite_laws K).choose →
    ∃ (A : Subring K) (_ : Algebra.FiniteType ℤ A) (θ : List Bool → A) (h C₀ v₀ : ℕ),
      (Function.support θ).Finite ∧ 17 ≤ h ∧ (cuts θ (16 * h) C₀ v₀).choose) → simulation.choose → ∀ (F : Type) [Field F], (finite_laws F).choose →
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

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := fun c r t s => r (c t s) s
end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
