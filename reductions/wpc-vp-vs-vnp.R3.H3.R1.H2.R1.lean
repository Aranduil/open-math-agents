import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1
/- 使用有限个站点上的张量谱，将欧氏情形和矩阵收缩情形分离。
按 anthropics/formal-math (vp-vnp/Ov/Core/Tensor.lean, Nc/Price/Basic.lean, Paper/Alternative.lean)
改写为无需额外类型声明的有限指标族。Copyright 2026 Anthropic, PBC. Apache-2.0. -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1
open MvPolynomial Finset
open scoped Classical

lemma price_sets (F : Type) [Field F] :
    ∃ S : (n : ℕ) → Set (Fin n → Fin n → ℝ), ∀ n,
    let T := Σ a : Fin n → Type, (∀ i, Fintype (a i)) × (∀ i, DecidableEq (a i)) × ((∀ i, a i) → F)
    let unitT : T := ⟨fun _ => Unit, fun _ => inferInstance, fun _ => inferInstance, fun _ => 1⟩
    let times : T → T → T := fun a b =>
      letI := a.2.1
      letI := b.2.1
      letI := a.2.2.1
      letI := b.2.2.1
      ⟨fun i => a.1 i × b.1 i, fun _ => inferInstance, fun _ => inferInstance,
        fun x => a.2.2.2 (fun i => (x i).1) * b.2.2.2 (fun i => (x i).2)⟩
    let wire : Fin n → Fin n → T := fun u v =>
      let f := ![u, v]
      let a : Fin 2 → Type := fun _ => Fin 2
      letI fa : ∀ j, Fintype (a j) := fun _ => inferInstance
      letI da : ∀ j, DecidableEq (a j) := fun _ => inferInstance
      let uval := fun x : Fin 2 → Fin 2 => if ∀ i j, x i = x j then (1:F) else 0
      ⟨fun p => ∀ j : {j : Fin 2 // f j = p}, a j.1, fun _ => inferInstance, fun _ => inferInstance,
        fun x => uval (fun j => x (f j) ⟨j, rfl⟩)⟩
    S n = closure {d | ∃ (φ : T → ℝ) (c : ℝ), 0 ≤ c ∧ (∀ t, 0 ≤ φ t) ∧ φ unitT = 1 ∧
      (∀ a b, φ (times a b) = φ a * φ b) ∧
      (∀ (J : Type) [Fintype J] (a : T) (b : J → T)
        (L : ∀ j i, a.1 i → (b j).1 i → F),
        (∀ x, a.2.2.2 x = ∑ j, (letI := (b j).2.1; ∑ y : ∀ i, (b j).1 i, (∏ i, L j i (x i) (y i)) * (b j).2.2.2 y)) →
        φ a ≤ ∑ j, φ (b j)) ∧
      d = fun u v => c * Real.logb 2 (φ (wire u v))} := by
  exact ⟨_, fun _ => rfl⟩

def H1 : Prop := ∀ (F : Type) [Field F], (∀ (k : ℕ) (V : Type) [Finite V] (E : V → EuclideanSpace ℝ (Fin k)),
    ∀ (n : ℕ) (f : Fin n → V), (fun i j => dist (E (f i)) (E (f j))) ∈ (price_sets F).choose n) ∨
  ((∃ (μ : ℕ) (s : ℝ), 2 ≤ μ ∧ 1 ≤ s ∧ s ^ 2 < μ ∧
    let A := Matrix (Fin μ) (Fin μ) (ZMod 2)
    ∀ w : A → A → ℝ, (∀ (n : ℕ) (f : Fin n → A), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
      let R := fun r => univ.filter (fun W : A => W.rank = r)
      let D := fun r => √((∑ a : A, ∑ W ∈ R r, w a (a + W) ^ 2) / ((Fintype.card A : ℝ) * (R r).card))
      D μ ≤ s * D 1) ∧ (∀ (V : Type) (w : V → V → ℝ),
    (∀ (n : ℕ) (f : Fin n → V), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (f : V → Y),
      (∀ x v : Y, ∃ m : Y, ∀ z : Y, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z v ^ 2) / 2 - dist x v ^ 2 / 4) ∧
      (∀ (n : ℕ) (g : Fin n → Y), (fun i j => dist (g i) (g j)) ∈ (price_sets F).choose n) ∧
      ∀ a b, dist (f a) (f b) = w a b))

def H2 : Prop := ∀ (F : Type) [Field F], (∀ (k : ℕ) (V : Type) [Finite V] (E : V → EuclideanSpace ℝ (Fin k)),
    ∀ (n : ℕ) (f : Fin n → V), (fun i j => dist (E (f i)) (E (f j))) ∈ (price_sets F).choose n) →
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

def H3 : Prop := ∀ (F : Type) [Field F], ((∃ (μ : ℕ) (s : ℝ), 2 ≤ μ ∧ 1 ≤ s ∧ s ^ 2 < μ ∧
    let A := Matrix (Fin μ) (Fin μ) (ZMod 2)
    ∀ w : A → A → ℝ, (∀ (n : ℕ) (f : Fin n → A), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
      let R := fun r => univ.filter (fun W : A => W.rank = r)
      let D := fun r => √((∑ a : A, ∑ W ∈ R r, w a (a + W) ^ 2) / ((Fintype.card A : ℝ) * (R r).card))
      D μ ≤ s * D 1) ∧ (∀ (V : Type) (w : V → V → ℝ),
    (∀ (n : ℕ) (f : Fin n → V), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (f : V → Y),
      (∀ x v : Y, ∃ m : Y, ∀ z : Y, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z v ^ 2) / 2 - dist x v ^ 2 / 4) ∧
      (∀ (n : ℕ) (g : Fin n → Y), (fun i j => dist (g i) (g j)) ∈ (price_sets F).choose n) ∧
      ∀ a b, dist (f a) (f b) = w a b)) →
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

theorem main : H1 → H2 → H3 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1.H2 := by
  intro dichotomy euclidean contracting F _ G
  exact (dichotomy F).elim (fun h => euclidean F h G) (fun h => contracting F h G)

end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1
