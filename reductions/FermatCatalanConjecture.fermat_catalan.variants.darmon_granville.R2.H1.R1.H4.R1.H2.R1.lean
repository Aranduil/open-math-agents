import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1_H2_R1

open OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1
open Filter
open scoped Classical

/- 用有向边上的有理流描述面板的面积条件。 -/
lemma panels (A : List (ℚ × ℚ) → ℚ) {V : Type} {b : ℕ}
    (f : V × Fin 4 → V × Fin 4) :
    ∃ P : Set (V → Option (Fin b)), ∀ t, t ∈ P ↔
    (∀ x y, Relation.ReflTransGen (fun i j => ∃ a,(f (i,a)).1 = j) x y) ∧
    (∀ i, ∃! v,t v = some i) ∧
    (∀ v,t v ≠ none → f (v,0) = (v,0)) ∧
    ∀ r : Fin b → V, (∀ i,t (r i) = some i) →
      let boundary := List.ofFn fun i => (r i,(0 : Fin 4))
      ∀ u : V × Fin 4 → ℚ × ℚ, (∀ v,∑ j,u (v,j) = 0) →
        (∀ d,d ∉ boundary → u (f d) = -u d) →
        (∑ᶠ v,A [u (v,0),u (v,1),u (v,2),u (v,3)]) = A (boundary.map u) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma boundedGenus (A : List (ℚ × ℚ) → ℚ) {V : Type}
    (f : V × Fin 4 → V × Fin 4) :
    ∃ S : Set ℕ, ∀ k,k ∈ S ↔
      ∃ test : (V × Fin 4 → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : V × Fin 4 → ℚ × ℚ,
        (∀ v,∑ j,u (v,j) = 0) → (∀ d,d ∉ [] → u (f d) = -u d) →
        test (fun d => (u d).1) = 0 →
        (∑ᶠ v,A [u (v,0),u (v,1),u (v,2),u (v,3)]) = 0 :=
  ⟨_,fun _ => Iff.rfl⟩

lemma sparseCuts {V I : Type} (f : V × Fin 4 → V × Fin 4) (p : V → I) :
    ∃ S : Set ℕ, ∀ k,k ∈ S ↔
      (∀ i,
        let g : {v // p v = i} × Fin 4 → {v // p v = i} × Fin 4 :=
          fun d => if h : p (f (d.1,d.2)).1 = i then
            (⟨(f (d.1,d.2)).1,h⟩,(f (d.1,d.2)).2) else d
        ∀ x y,Relation.ReflTransGen (fun u v => ∃ a,(g (u,a)).1 = v) x y) →
      ∀ s : Finset I, ((s ×ˢ s).filter fun z =>
        z.1 ≠ z.2 ∧ ∃ d,p d.1 = z.1 ∧ p (f d).1 = z.2).card ≤ 200*(s.card+k) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma slabs (A : List (ℚ × ℚ) → ℚ) (b n w : ℕ) :
    ∃ E : Set ((Fin b → Bool) → ℤ), ∀ v,v ∈ E ↔
      ∃ (V : Type) (_ : Finite V) (f : V × Fin 4 → V × Fin 4)
        (t : V → Option (Fin b)) (Y : V → Type) (_ : ∀ i,Finite (Y i))
        (msg : ∀ i,Y i → Fin 4 → ℕ × ℕ) (wt : ∀ i,Y i → ℤ) (bit : ∀ i,Y i → Bool),
        Function.Involutive f ∧ t ∈ (panels A f).choose ∧ Nat.card V ≤ n ∧
        (∀ i,Nat.card (Y i) ≤ 2^w ∧ (∀ y j,(msg i y j).1 < 2^w) ∧
          (∀ y j,(msg i y j).2 < 2^w) ∧ ∀ y,|wt i y| ≤ 1) ∧
        ∀ x,v x = ∑ᶠ u : ∀ i,Y i,
          let m := fun d : V × Fin 4 => msg d.1 (u d.1) d.2
          if (∀ d,m (f d) = (m d).swap) ∧ (∀ i j,t i = some j → bit i (u i) = x j)
          then ∏ᶠ i,wt i (u i) else 0 :=
  ⟨_,fun _ => Iff.rfl⟩

/- 记录每一个多重集的端口平衡、费用约束和所有有限乘积的近似误差。 -/
lemma outputs (A : List (ℚ × ℚ) → ℚ) {J : Type} (b : J → ℕ) (N W H cap : ℕ) :
    ∃ E : Set (∀ a,(Fin (b a) → Bool) → ℤ), ∀ v,v ∈ E ↔
    ∃ (D : Type) (_ : Finite D) (slope limit : D → ℤ) (τ : D)
      (R K : J → Type) (_ : ∀ a,Finite (R a)) (_ : ∀ a,Finite (K a))
      (term : ∀ a,R a → Option (Fin (b a))) (bit : ∀ a,R a → Bool)
      (sock : ∀ a,R a → Fin 4 → K a × K a)
      (charge : ∀ a,R a → D → ℤ) (wt : ∀ a,R a → ℤ)
      (pos : ∀ a,0 < b a) (Y : ∀ a,(Fin (b a) → Bool) → Type)
      (fy : ∀ a x,Fintype (Y a x)) (rows : ∀ a x,Y a x → Multiset (R a)),
      Nat.card D ≤ H ∧ (∀ d,|slope d| ≤ 1) ∧ (∀ d,|limit d| ≤ (↑(N^2:ℕ) : ℤ)) ∧
      (∀ a,Nat.card (R a) ≤ 2^W ∧ Nat.card (K a) ≤ 2^W ∧
        (∀ r d,|charge a r d| ≤ 2^H) ∧ (∀ r,|wt a r| ≤ 1) ∧
        ∀ (V : Type) [Finite V],Nonempty V →
          ∀ (g : V × Fin 4 → V × Fin 4),Function.Involutive g →
          ∀ f : V → R a,
          let m := fun d : V × Fin 4 => sock a (f d.1) d.2
          let records := let _ := Fintype.ofFinite V; Finset.univ.val.map f
          (∀ d,m (g d) = (m d).swap) →
          (records.map (term a)).count (some ⟨0,pos a⟩) ≤ 1 →
          Function.Injective m ∧ (term a ∘ f) ∈ (panels A g).choose) ∧
      (∀ a x,Function.Injective (rows a x) ∧ ∀ m,m ∈ Set.range (rows a x) ↔
        (let s := m.bind fun r =>
          let _ := Fintype.ofFinite (Fin 4)
          Finset.univ.val.map (sock a r)
         s.map Prod.swap = s) ∧
        (m.map (term a)).count (some ⟨0,pos a⟩) = 1 ∧
        ∀ r ∈ m,∀ i,term a r = some i → bit a r = x i) ∧
      ∀ (I : Type) [Fintype I] (a : I → J), (∑ i,b (a i)) ≤ cap →
        ∀ (x : ∀ i,Fin (b (a i)) → Bool) (j : ℤ),j ≤ 0 →
        let _ : ∀ i,Fintype (Y (a i) (x i)) := fun i => fy (a i) (x i)
        let C := ∀ i,Y (a i) (x i)
        let row := fun (c : C) i => rows (a i) (x i) (c i)
        let cost := fun c => ∑ i,((row c i).map (charge (a i))).sum
        let accept := fun c => ∀ d,cost c d+slope d*j ≤ limit d
        (∃ z : ℤ, |(2:ℝ)^j * ↑(∏ i,v (a i) (x i)) -
          (∑ c : ∀ i,Y (a i) (x i), if accept c then
            (2:ℝ)^(j+cost c τ) * ↑(∏ i,((row c i).map (wt (a i))).prod) else 0)
          - 2*z| ≤ ((2:ℝ)^(cap*H))⁻¹) ∧
        ∀ c,accept c → (∑ i,(row c i).card) ≤ cap*H ∧
          -(↑(N^2:ℕ) : ℤ) ≤ j+cost c τ ∧ j+cost c τ ≤ 0 :=
  ⟨_,fun _ => Iff.rfl⟩

def H1 : Prop :=
  (∀ A D:ℕ,0 < D → ∃ C:ℕ, ∀ᶠ w:ℕ in atTop, w ∈ (crossingWidths A C D).choose) →
  ∃ A : List (ℚ × ℚ) → ℚ, A [] = 0 ∧
    (∀ p l,A (p::l) = A l + (p.1*l.sum.2 - p.2*l.sum.1)) ∧
    (∀ (V : Type) [Finite V] (f : V × Fin 4 → V × Fin 4),Function.Involutive f →
      ∀ k,k ∈ (boundedGenus A f).choose →
      ∀ (I : Type) [Finite I] (p : V → I),k ∈ (sparseCuts f p).choose) ∧
    ∀ p z t : ℕ,100 ≤ t → ∃ T : ℕ, ∀ (u : ℕ) (B : ℕ → ℕ) (far : ℕ),
      (∀ i,B i = 2^(i*u)) → ((10^20)^250) ≤ far → far < u → u^far < B 1 → T ≤ u →
      let N := 2^B 1000000
      ∀ (J : Type) (b : J → ℕ) (v : ∀ a,(Fin (b a) → Bool) → ℤ),
        (∀ a,0 < b a) → (∀ a,v a ∈ (slabs A (b a) (B p) (B t)).choose) →
        v ∈ (outputs A b N (B (t+100)) (B 1) (N*B z)).choose

def H2 : Prop :=
  ¬ (∃ A : List (ℚ × ℚ) → ℚ, A [] = 0 ∧
    (∀ p l,A (p::l) = A l + (p.1*l.sum.2 - p.2*l.sum.1)) ∧
    (∀ (V : Type) [Finite V] (f : V × Fin 4 → V × Fin 4),Function.Involutive f →
      ∀ k,k ∈ (boundedGenus A f).choose →
      ∀ (I : Type) [Finite I] (p : V → I),k ∈ (sparseCuts f p).choose) ∧
    ∀ p z t : ℕ,100 ≤ t → ∃ T : ℕ, ∀ (u : ℕ) (B : ℕ → ℕ) (far : ℕ),
      (∀ i,B i = 2^(i*u)) → ((10^20)^250) ≤ far → far < u → u^far < B 1 → T ≤ u →
      let N := 2^B 1000000
      ∀ (J : Type) (b : J → ℕ) (v : ∀ a,(Fin (b a) → Bool) → ℤ),
        (∀ a,0 < b a) → (∀ a,v a ∈ (slabs A (b a) (B p) (B t)).choose) →
        v ∈ (outputs A b N (B (t+100)) (B 1) (N*B z)).choose)

theorem main : H1 → H2 → OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1.H2 :=
  fun a b h => b (a h)

end OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1_H2_R1
