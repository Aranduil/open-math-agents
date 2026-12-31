import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
/- 改编自 anthropics/formal-math 的 vp-vnp/Nc/Tower 和 Paper/Tree。
Copyright 2026 Anthropic, PBC. Apache-2.0.
将群塔与有界拥塞路由的存在性写成只含有限集合、映射与路径的条件。 -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Finset MvPolynomial OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
open scoped Classical
set_option maxHeartbeats 1200000 in
lemma geometry : ∃ p : Prop, p ↔
    ∀ h : ℕ, 3 ≤ h →
    let b : ℕ := 2 ^ (h * (h-1) / 2)
    let D := b
    let r : ℕ := 1
    let Fl := {a : Matrix.SpecialLinearGroup (Fin h) (ZMod 2) // ∀ i j, (j < i → a.1 i j = 0) ∧ a.1 i i = 1}
    ∀ [Fintype Fl] (x : Fin (h - 1) → Fl → Fl),
      (∀ j k, (x j k).1.1 = Matrix.transvection (⟨j.1, by omega⟩ : Fin h) ⟨j.1+1, by omega⟩ 1 * k.1.1) →
      ∀ orient : ∀ j, ∃ f : Fl → Prop, ∀ k, f (x j k) ↔ ¬ f k,
      let Nr := {p : Fin (h-1) × Fl // (orient p.1).choose p.2}
      let cN := fun ν : Nr => ν.1.2
      let dN := fun ν : Nr => x ν.1.1 ν.1.2
      ∃ (C : ℕ) (g : ℕ → ℕ), (∀ n, g (n+1) = g n * 2 ^ (h^2 - 1)) ∧ (∀ n, 0 < g n) ∧
        ∀ n, let J := (h ^ 2 - 1) * n / (h * (h-1) / 2)
        ∃ (X : ℕ → Type)
          (Ed : ℕ → Type)
          (V : ℕ → Fin h → Type)
          (fX : ∀ j, Fintype (X j))
          (dX : ∀ j, DecidableEq (X j))
          (fE : ∀ j, Fintype (Ed j))
          (dE : ∀ j, DecidableEq (Ed j))
          (fV : ∀ j i, Fintype (V j i))
          (dV : ∀ j i, DecidableEq (V j i))
          (e0 : ∀ {j}, Ed j → X j)
          (e1 : ∀ {j}, Ed j → X j)
          (ty : ∀ {j}, Ed j → Fin h)
          (vx : ∀ {j} i, X j → V j i)
          (co : ∀ {j} (i : Fin h), X j → Fl)
          (nr : ∀ {j}, j ≤ J → ∀ i, {e : Ed j // ty e ≠ i} ≃ V j i × Nr)
          (π : ∀ {j}, X j → X (j + 1))
          (πE : ∀ {j}, Ed j → Ed (j + 1))
          (πV : ∀ {j} {i}, V j i → V (j + 1) i)
          (host : ∀ {j} i, V j i → X (j + 1))
          (rt : X 0 → X 0 → List (Ed 0)) (walk : X 0 → List (Ed 0) → X 0 → Prop),
          (∀ {j} (e : Ed j), e0 e ≠ e1 e) ∧
          (∀ j ≤ J, ∀ i, 2 * (univ.filter fun e : Ed j => ty e = i).card = r * Fintype.card (X j)) ∧
          (∀ j ≤ J, ∀ (c : X j) i, (univ.filter fun e : Ed j => ty e = i ∧ (e0 e = c ∨ e1 e = c)).card ≤ r) ∧
          (∀ {j}, j ≤ J → ∀ i, Function.Bijective fun c : X j => (vx i c, co i c)) ∧
          (Fintype.card Fl = b) ∧
          (∀ ν, cN ν ≠ dN ν) ∧
          (∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}), vx i (e0 e.1) = (nr hj i e).1) ∧
          (∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}), vx i (e1 e.1) = (nr hj i e).1) ∧
          (∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}),
    s(co i (e0 e.1), co i (e1 e.1)) = s(cN (nr hj i e).2, dN (nr hj i e).2)) ∧
          (∀ {j}, j < J → ∀ e : Ed j, s(e0 (πE e), e1 (πE e)) = s(π (e0 e), π (e1 e))) ∧
          (∀ {j}, j < J → ∀ e : Ed j, ty (πE e) = ty e) ∧
          (∀ j < J, Fintype.card (X j) = D * Fintype.card (X (j + 1))) ∧
          (∀ {j}, j < J → ∀ ē : Ed (j + 1), (univ.filter fun e : Ed j => πE e = ē).card ≤ D) ∧
          (∀ {j}, j < J → ∀ i (c : X j), vx i (π c) = πV (vx i c)) ∧
          (∀ {j}, j < J → ∀ i (c : X j), co i (π c) = co i c) ∧
          (∀ {j}, j < J → ∀ i, Function.Injective (host i : V j i → X (j + 1))) ∧
          (∀ {j}, j < J → ∀ i (v : V j i), vx i (host i v) = πV v) ∧
          (∀ x y, walk x [] y ↔ x = y) ∧
          (∀ x e l y, walk x (e :: l) y ↔
            (e0 e = x ∨ e1 e = x) ∧ walk (if e0 e = x then e1 e else e0 e) l y) ∧
          (∀ x y, walk x (rt x y) y) ∧
          (∀ x y, (rt x y).length ≤ C * (n+1)^7) ∧
          (∀ e : Ed 0, ∑ x, ∑ y, (rt x y).count e ≤ 2 * (Fintype.card (X 0) * (C * (n+1)^7))) ∧
          Fintype.card (X 0) = g n ∧ 0 < Fintype.card (X J) ∧
          Fintype.card (X J) < Nat.card (Matrix.SpecialLinearGroup (Fin h) (ZMod 2)) * b := by
  exact ⟨_, Iff.rfl⟩

def H1 : Prop := geometry.choose

def H2 : Prop := geometry.choose → simulation.choose → ∀ (F : Type) [Field F], (finite_laws F).choose →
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

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := fun g f => f g

end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
