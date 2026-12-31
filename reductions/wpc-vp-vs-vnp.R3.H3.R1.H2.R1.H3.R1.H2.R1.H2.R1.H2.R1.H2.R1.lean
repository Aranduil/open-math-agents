import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
/- 改编自 anthropics/formal-math, vp-vnp/Paper/Tree.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0.
把分层树的组合界和计算表单独提出。交换律在这里仅通过各有限集、端点及长度参与构造。 -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset MvPolynomial OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma treeData : ∃ p : Prop, p ↔
    ∀ h : ℕ, 3 ≤ h →
    let b : ℕ := 2 ^ (h * (h-1) / 2)
    let V := {a : Matrix.SpecialLinearGroup (Fin h) (ZMod 2) // ∀ i j, (j < i → a.1 i j = 0) ∧ a.1 i i = 1}
    ∀ (_ : Fintype V) (_ : DecidableEq V) (x : Fin (h - 1) → V → V),
      (∀ j k, (x j k).1.1 = Matrix.transvection (⟨j.1, by omega⟩ : Fin h) ⟨j.1+1, by omega⟩ 1 * k.1.1) →
      ∀ orient : ∀ j, ∃ f : V → Prop, ∀ k, f (x j k) ↔ ¬ f k,
      let N := {p : Fin (h-1) × V // (orient p.1).choose p.2}
      ∀ (A : Type) [CommRing A]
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
        ((∀ j e, a j e ≠ z j e) ∧ (∀ j v, c j v ≠ d j v) ∧ (∀ j, Function.Injective (lab j)) ∧
        (∀ j (X : R j → S j → Bool), (if ∀ e, X (a j e) e = X (z j e) e then (1:A) else 0) =
          ∑ i, ∑ g : ∀ v, Fin (len j i v) → Bool, ∏ p, tab j p i (fun e => X p e) (fun v => g v)) ∧
        (∀ j (ι : R j → I j), (∀ v, ι (c j v) = ι (d j v)) → ∀ p q, ι p = ι q) ∧
        (∀ j v, s(ro j (c j v), ro j (d j v)) = s((cn j v).1.2, x (cn j v).1.1 (cn j v).1.2)) ∧
        (∀ j, 1 ≤ lam j) ∧ (∀ j, Nonempty (I j)) ∧ 0 < t ∧ 0 ≤ C ∧ (G : ℝ) ≤ 2 * C * (t : ℝ) ^ 2 ∧
        (∀ (n : Sym2 V → ℕ) (m : ℕ),
          √(((b : ℝ) * (b - 1) / 2) * ∑ q : Sym2 V, if q.IsDiag then 0 else (n q : ℝ)^2) ≤ (t : ℝ) * m →
            ∃ j, ∀ q : Sym2 V, ¬ q.IsDiag →
              n q ≤ (univ.filter fun e : S j => s(ro j (a j e), ro j (z j e)) = q).card * m) ∧
        (∀ j i, 1 * b * ∑ v, (lam j + len j i v) ^ 2 ≤ G) ∧ 1 + 8 * C ≤ (h:ℝ) / 4 ) →
    let Raw := (Σ R S E I : Type, Fintype R × DecidableEq R × Fintype S × DecidableEq S × Fintype E × DecidableEq E × Fintype I × DecidableEq I × (S → R) × (S → R) × (E → R) × (E → R) × ℕ × (I → E → ℕ))
    let K : D → Raw := fun j => ⟨R j, S j, E j, I j, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, a j, z j, c j, d j, lam j, len j⟩
    let rel : Raw := ⟨Fin 3, Unit, Bool, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, fun _ => 0, fun _ => 2,
      fun u => if u then 1 else 0, fun u => if u then 2 else 1, 0, fun _ _ => 1⟩
    let G₁ := ⌊2 * C * (t : ℝ) ^ 2⌋₊
    let γ : ℝ := 1 / Real.logb 2 (b : ℝ)
    ∃ B : ℕ, ∀ (M AA L ℓ : ℕ), 2 ≤ M → AA ≤ M → 1 ≤ L → 1 ≤ ℓ →
      ∃ (A' ne U1 : ℕ) (k : Fin ne → Raw) (isLaw : Fin ne → Bool),
        (∀ j, if isLaw j then k j ∈ (univ : Finset D).toList.map K else k j = rel) ∧
        let vRo := fun j => (k j).1
        let vSl := fun j => (k j).2.1
        let vCn := fun j => (k j).2.2.1
        let vI := fun j => (k j).2.2.2.1
        letI vfRo : ∀ j, Fintype (vRo j) := fun j => (k j).2.2.2.2.1
        letI vdRo : ∀ j, DecidableEq (vRo j) := fun j => (k j).2.2.2.2.2.1
        letI vfSl : ∀ j, Fintype (vSl j) := fun j => (k j).2.2.2.2.2.2.1
        letI vdSl : ∀ j, DecidableEq (vSl j) := fun j => (k j).2.2.2.2.2.2.2.1
        letI vfCn : ∀ j, Fintype (vCn j) := fun j => (k j).2.2.2.2.2.2.2.2.1
        letI vdCn : ∀ j, DecidableEq (vCn j) := fun j => (k j).2.2.2.2.2.2.2.2.2.1
        letI vfI : ∀ j, Fintype (vI j) := fun j => (k j).2.2.2.2.2.2.2.2.2.2.1
        letI vdI : ∀ j, DecidableEq (vI j) := fun j => (k j).2.2.2.2.2.2.2.2.2.2.2.1
        let va := fun j => (k j).2.2.2.2.2.2.2.2.2.2.2.2.1
        let vb := fun j => (k j).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let vc := fun j => (k j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let vd := fun j => (k j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let vlam := fun j => (k j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let vlen := fun j => (k j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        let Rows := Σ j, vRo j
        let Z := Σ j, vSl j
        let W := Σ j, vCn j
        let Id := (Fin AA × Fin AA × Fin L) ⊕ (W × Fin U1)
        let In := Fin AA → Fin AA → Fin (L + 1)
        let Out := W → Fin U1
        let Site := Fin (AA + A')
        let lg := fun n : ℕ => Nat.log 2 n + 1
        ∃ (part : ∀ j, vRo j → Site) (cons : In → Out → Z → Finset Id)
          (num : In → Out → Fin ne → ℕ) (good : In → Out → Fin ne → Prop) (cap : ℕ)
          (stage : Site → ℕ) (depth : ℕ) (root : Site) (par : In → Out → Site → Site)
          (up : In → Out → Site → ℕ) (dead : Out → Finset Id),
          let rp := fun (r : Rows) => part r.1 r.2
          let zp := fun (s : Z) (u : Bool) => part s.1 (if u then vb s.1 s.2 else va s.1 s.2)
          let np := fun (v : W) (u : Bool) => part v.1 (if u then vd v.1 v.2 else vc v.1 v.2)
          ∃ (party : Id → Bool → Site) (atJ cur : In → Out → ℕ → Finset Id),
    let h0 := fun v => party v false
          let h1 := fun v => party v true
          let holds := fun p v => p = h0 v ∨ p = h1 v
          ((∀ a b j u, party (.inl (a,b,j)) u = Fin.castAdd A' (if u then b else a)) ∧
    (∀ ν i u, party (.inr (ν,i)) u = np ν u) ∧
    (∀ (n : In) (o : Out) x a b i, Sum.inl (a,b,i) ∈ atJ n o x ↔ i.1 < (n a b).1) ∧
    (∀ (n : In) (o : Out) x ν i, Sum.inr (ν,i) ∈ atJ n o x ↔ ν.1.1 < x ∧ i ≤ o ν) ∧
    (∀ n o x u, u ∈ cur n o x ↔ u ∈ atJ n o x ∧ ∀ z : Z, z.1.1 < x → u ∉ cons n o z)) ∧
          let cut := fun t : Finset Id => t.filter fun u => h0 u ≠ h1 u
          let poss := fun n o (x : Fin ne) => ∃ ι : Fin (num n o x * ℓ) → vI x, ∀ ν : vCn x,
            (o ⟨x, ν⟩).1 = (∑ j, (vlam x + vlen x (ι j) ν)) / ℓ
          let ind := fun P : In × Out → Prop => fun x => if P x then (1:ℕ) else 0
          let slp := fun {m : ℕ} (input : (Fin AA × Fin AA) ⊕ W → In × Out → Fin m)
              (p : ℕ) (H : Set (In × Out → ℕ)) =>
            ∃ fn : ℕ → In × Out → Fin m, (∀ j < p, (∃ i, fn j = input i) ∨ (∃ c, fn j = fun _ => c) ∨
              ∃ i < j, ∃ k < j, ∃ φ : Fin m → Fin m → Fin m, ∀ x, fn j x = φ (fn i x) (fn k x)) ∧
              ∀ f ∈ H, ∃ j < p, ∀ x, (fn j x : ℕ) = f x
          0 < U1 ∧ (∀ j, Function.Injective (part j)) ∧
          (∀ n o o' z, (∀ ν : W, ν.1 < z.1 → o ν = o' ν) → cons n o z = cons n o' z) ∧
          (∀ n o o' x, (∀ ν : W, ν.1 < x → o ν = o' ν) → num n o x = num n o' x) ∧
          (∀ n o o' x, (∀ ν : W, ν.1 ≤ x → o ν = o' ν) → (good n o x ↔ good n o' x)) ∧
          (∀ n o z, cons n o z ⊆ cur n o z.1) ∧
          (∀ n o z, ∀ id ∈ cons n o z,
    (h0 id = zp z false ∧ h1 id = zp z true) ∨
    (h1 id = zp z false ∧ h0 id = zp z true)) ∧
          (∀ n o (x : Fin ne) e e', e ≠ e' → Disjoint (cons n o ⟨x, e⟩) (cons n o ⟨x, e'⟩)) ∧
          (∀ n o z, (cons n o z).card ≤ num n o z.1) ∧
          (∀ n o x, num n o x ≤ cap) ∧
          (depth ≤ lg M ^ B) ∧
          (∀ p, stage p ≤ depth) ∧
          (∀ a, stage (Fin.castAdd A' a) = 0) ∧
          (∀ p, stage p = depth ↔ p = root) ∧
          (∀ n o p, p ≠ root → stage (par n o p) = stage p + 1) ∧
          (∀ n o q, q ≠ root → (univ.filter fun p => p ≠ root ∧ par n o p = q).card ≤ b) ∧
          (∀ n o, (univ.filter fun p => p ≠ root ∧ par n o p = root).card ≤ B) ∧
          (∀ o, (dead o).card ≤ M ^ B) ∧
          (∀ r : Rows, isLaw r.1 = true → 0 < stage (rp r)) ∧
          (∀ n o x, good n o x ↔ if isLaw x then
      b * ∑ ν : vCn x, (o ⟨x, ν⟩).val ^ 2 ≤ G₁ * num n o x ^ 2 ∧
        ∀ ν : vCn x, num n o x ≤ o ⟨x, ν⟩
    else ∀ ν : vCn x, (o ⟨x, ν⟩).val = num n o x) ∧
          (∀ n o x, poss n o x → good n o x) ∧
          (∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ L) → ∀ o, (∀ x, good n o x) →
    ∀ u ∈ cut (cur n o ne \ dead o),
      ∃ p, p ≠ root ∧ s(h0 u, h1 u) = s(p, par n o p)) ∧
          (∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ L) → ∀ o, (∀ x, good n o x) →
    ∀ p, (((cut (cur n o ne \ dead o)).filter
        (holds p)).card : ℝ) ≤
      (lg M ^ B : ℕ) * (M : ℝ) ^ (1 - γ) * (L + (M : ℝ) ^ 2)) ∧
          (∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ L) → ∀ o, (∀ x, good n o x) →
    (cut (cur n o ne \ dead o)).card ≤ lg M ^ B * M * (L + M ^ 2)) ∧
          (∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ L) → ∀ o, (∀ x, good n o x) → ∀ p, p ≠ root →
    ((cut (cur n o ne \ dead o)).filter
      (fun u => s(h0 u, h1 u) = s(p, par n o p))).card ≤ up n o p) ∧
          (∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ L) → ∀ o, (∀ x, good n o x) →
    ∀ p, ((up n o p + ∑ q ∈ univ.filter (fun q => q ≠ root ∧ par n o q = p), up n o q : ℕ) : ℝ) ≤
      (lg M ^ B : ℕ) * (M : ℝ) ^ (1 - γ) * (L + (M : ℝ) ^ 2)) ∧
          (∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ L) → ∀ o, (∀ x, good n o x) →
    ∑ p, up n o p ≤ lg M ^ B * M * (L + M ^ 2)) ∧
          (∀ n o, (∀ x, good n o x) → ∀ p,
    ∑ r ∈ univ.filter (fun r : Rows => rp r = p ∧ isLaw r.1 = true), num n o r.1 ≤
      ((atJ n o ne).filter (holds p)).card) ∧
          (∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ L) → ∀ o, (∀ x, good n o x) → ∀ p,
    ((atJ n o ne).filter (holds p)).card +
        ∑ r ∈ univ.filter (fun r : Rows => rp r = p),
          (1 + Fintype.card {s : vSl r.1 // va r.1 s = r.2 ∨ vb r.1 s = r.2}) * num n o r.1 ≤
      B * (up n o p + ∑ q ∈ univ.filter (fun q => q ≠ root ∧ par n o q = p), up n o q) +
        (if (p : ℕ) < AA then lg M ^ B * L else 0) +
        B * ((dead o).filter (holds p)).card) ∧
          (∀ x, ∃ m : ℕ, (∀ i ν, vlen x i ν ≤ m) ∧ cap * (m + vlam x) + 1 ≤ U1) ∧
          (∃ (D steps : ℕ) (inp : (Fin AA × Fin AA) ⊕ W → (Fin AA → Fin AA → Fin (L + 1)) × (W → Fin U1) → Fin D)
      (H : Set ((Fin AA → Fin AA → Fin (L + 1)) × (W → Fin U1) → ℕ)),
    D ≤ (M * L) ^ B ∧ steps ≤ (M * L) ^ B ∧ AA + A' ≤ (M * L) ^ B ∧ ne ≤ (M * L) ^ B ∧ U1 ≤ (M * L) ^ B ∧
    Fintype.card (Id) ≤ (M * L) ^ B ∧
    (∀ a c x, (inp (.inl (a, c)) x : ℕ) = x.1 a c) ∧ (∀ ν x, (inp (.inr ν) x : ℕ) = x.2 ν) ∧ slp inp steps H ∧
    (∀ p q, (ind fun x => par x.1 x.2 p = q) ∈ H) ∧ (∀ u, (ind fun x => u ∈ cur x.1 x.2 ne) ∈ H) ∧
    (∀ z u, (ind fun x => u ∈ cons x.1 x.2 z) ∈ H) ∧ (∀ y, (fun x => num x.1 x.2 y) ∈ H) ∧
    (∀ p, (fun x => up x.1 x.2 p) ∈ H) ∧ ∀ y, (ind fun x => good x.1 x.2 y) ∈ H) := by
  exact ⟨_, Iff.rfl⟩

def H1 : Prop := geometry.choose → treeData.choose

def H2 : Prop := treeData.choose → simulation.choose → ∀ (F : Type) [Field F], (finite_laws F).choose →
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

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := fun t f g => f (t g)
end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
