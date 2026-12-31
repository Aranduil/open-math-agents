import OMAReductions.R_mo_261273_R2

/- Use the two extreme cuts from @minimumnz's separated-cut reduction.
A pair of translated chords yields a direct two-edge exchange. Without
such a pair, odd closed sets can be uncrossed at the two endpoints. -/
namespace OMA.R_mo_261273_R2_H2_R1
open Finset Function
open scoped Classical

/-- An odd chord-closed set misses both endpoints. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (F : Fin n → Fin n → Prop),
  let X := Fin n
  let o : X := ⟨0,by omega⟩
  let z : X := ⟨n-1,by omega⟩
  let E := fun i j : X => i.val+1=j.val ∨ j.val+1=i.val;
    (∀ i j, F i j → F j i) → (∀ i, ¬ F i i) →
    (∀ i j : X, E i j → F i j) →
    (∀ i, (univ.filter fun j => F i j ∧ ¬ (E i j)).card = 2) →
    (∃ k : ℕ, 8 < (univ.filter fun p : X × X =>
      p.1.val < k ∧ k ≤ p.2.val ∧ F p.1 p.2 ∧
        ¬ (E p.1 p.2)).card) →
    (∀ k : ℕ, k ≤ n → ∃ L R : X → Prop,
      (∀ a : ℕ, a+1 < k → ∃ U : Finset X, Odd U.card ∧
         (∀ x ∈ U, a < x.val ∧ x.val < k ∧ L x) ∧
         ∀ x ∈ U, ∀ y : X, a ≤ y.val → y.val < k →
           F x y → ¬ (E x y) → y ∈ U) ∧
      (∀ b : ℕ, k < b → b < n → ∃ U : Finset X, Odd U.card ∧
         (∀ x ∈ U, k ≤ x.val ∧ x.val < b ∧ R x) ∧
         ∀ x ∈ U, ∀ y : X, k ≤ y.val → y.val ≤ b →
           F x y → ¬ (E x y) → y ∈ U) ∧
      (∀ x y : X, L x → R y → F x y → x.val+1=k ∧ y.val=k) ∧
      (∀ (P : X → X) (B : Finset X), B.card ≤ 3 →
         Injective P → P o = o →
         (∀ i : X, k ≤ i.val → P i = i) →
         (∀ i j : X, i.val+1=j.val → j.val < k → F (P i) (P j) ∧
           (i ∈ B ∨ E (P i) (P j))) →
         ∀ b : X, b.val+1=k → L (P b)) ∧
      (∀ (P : X → X) (B : Finset X), B.card ≤ 3 →
         Injective P → P z = z →
         (∀ i : X, i.val < k → P i = i) →
         (∀ i j : X, i.val+1=j.val → k ≤ i.val → F (P i) (P j) ∧
           (i ∈ B ∨ E (P i) (P j))) →
         ∀ b : X, b.val=k → R (P b))) →
    (∀ a b c d : X, a.val+1=c.val → b.val+1=d.val → c.val < b.val →
      F a b → ¬ F c d) →
    let C := fun U : Finset X => ∀ x ∈ U, ∀ y, F x y →
      ¬ (E x y) → y ∈ U
    (∃ U, Odd (Finset.card U) ∧ C U ∧ o ∉ U ∧ z ∉ U) →
    ∃ P : X → X, Injective P ∧
      P o = o ∧ P z = z ∧
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) ∧ P ≠ id

/-- Two disjoint odd chord-closed sets contain the endpoints separately. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (F : Fin n → Fin n → Prop),
  let X := Fin n
  let o : X := ⟨0,by omega⟩
  let z : X := ⟨n-1,by omega⟩
  let E := fun i j : X => i.val+1=j.val ∨ j.val+1=i.val;
    (∀ i j, F i j → F j i) → (∀ i, ¬ F i i) →
    (∀ i j : X, E i j → F i j) →
    (∀ i, (univ.filter fun j => F i j ∧ ¬ (E i j)).card = 2) →
    (∃ k : ℕ, 8 < (univ.filter fun p : X × X =>
      p.1.val < k ∧ k ≤ p.2.val ∧ F p.1 p.2 ∧
        ¬ (E p.1 p.2)).card) →
    (∀ k : ℕ, k ≤ n → ∃ L R : X → Prop,
      (∀ a : ℕ, a+1 < k → ∃ U : Finset X, Odd U.card ∧
         (∀ x ∈ U, a < x.val ∧ x.val < k ∧ L x) ∧
         ∀ x ∈ U, ∀ y : X, a ≤ y.val → y.val < k →
           F x y → ¬ (E x y) → y ∈ U) ∧
      (∀ b : ℕ, k < b → b < n → ∃ U : Finset X, Odd U.card ∧
         (∀ x ∈ U, k ≤ x.val ∧ x.val < b ∧ R x) ∧
         ∀ x ∈ U, ∀ y : X, k ≤ y.val → y.val ≤ b →
           F x y → ¬ (E x y) → y ∈ U) ∧
      (∀ x y : X, L x → R y → F x y → x.val+1=k ∧ y.val=k) ∧
      (∀ (P : X → X) (B : Finset X), B.card ≤ 3 →
         Injective P → P o = o →
         (∀ i : X, k ≤ i.val → P i = i) →
         (∀ i j : X, i.val+1=j.val → j.val < k → F (P i) (P j) ∧
           (i ∈ B ∨ E (P i) (P j))) →
         ∀ b : X, b.val+1=k → L (P b)) ∧
      (∀ (P : X → X) (B : Finset X), B.card ≤ 3 →
         Injective P → P z = z →
         (∀ i : X, i.val < k → P i = i) →
         (∀ i j : X, i.val+1=j.val → k ≤ i.val → F (P i) (P j) ∧
           (i ∈ B ∨ E (P i) (P j))) →
         ∀ b : X, b.val=k → R (P b))) →
    (∀ a b c d : X, a.val+1=c.val → b.val+1=d.val → c.val < b.val →
      F a b → ¬ F c d) →
    let C := fun U : Finset X => ∀ x ∈ U, ∀ y, F x y →
      ¬ (E x y) → y ∈ U
    (∃ U W : Finset X, Odd U.card ∧ Odd W.card ∧ C U ∧ C W ∧
      Disjoint U W ∧ o ∈ U ∧ z ∈ W) →
    ∃ P : X → X, Injective P ∧
      P o = o ∧ P z = z ∧
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) ∧ P ≠ id

lemma exchange {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → Prop)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j)
    (a b c d : Fin n) (hac : a.val+1=c.val) (hbd : b.val+1=d.val)
    (hcb : c.val < b.val) (hab : F a b) (hcd : F c d) :
    ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ P ⟨n-1,by omega⟩ = ⟨n-1,by omega⟩ ∧
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) ∧ P ≠ id := by
  let P := fun x : Fin n =>
    if h : c.val ≤ x.val ∧ x.val ≤ b.val then
      (⟨c.val+b.val-x.val,by omega⟩ : Fin n) else x
  have fix (x : Fin n) (h : x.val < c.val ∨ b.val < x.val) : P x = x :=
    dif_neg (by omega)
  have rev (x : Fin n) (h : c.val ≤ x.val ∧ x.val ≤ b.val) :
      (P x).val = c.val+b.val-x.val := by simp only [P,dif_pos h]
  have inv : Function.Involutive P := by
    intro x
    by_cases h : c.val ≤ x.val ∧ x.val ≤ b.val
    · have hx := rev x h
      exact Fin.ext (by rw [rev (P x) (by omega)]; omega)
    · rw [fix x (by omega),fix x (by omega)]
  have step (x y : Fin n) (h : x.val+1=y.val) : F (P x) (P y) := by
    by_cases lo : y.val < c.val
    · rw [fix x (by omega),fix y (by omega)]
      exact rim _ _ (Or.inl h)
    by_cases hi : b.val < x.val
    · rw [fix x (by omega),fix y (by omega)]
      exact rim _ _ (Or.inl h)
    by_cases left : x.val < c.val
    · rw [fix x (by omega),show x = a from Fin.ext (by omega),
        show P y = b from Fin.ext (by rw [rev y (by omega)]; omega)]
      exact hab
    by_cases right : b.val < y.val
    · rw [fix y (by omega),show y = d from Fin.ext (by omega),
        show P x = c from Fin.ext (by rw [rev x (by omega)]; omega)]
      exact hcd
    exact rim _ _ (Or.inr (by rw [rev x (by omega),rev y (by omega)]; omega))
  refine ⟨P,inv.injective,fix _ (by dsimp; omega),fix _ (by dsimp; omega),
    fun i hi => step _ _ rfl,?_⟩
  intro e
  have h := rev c (by omega)
  rw [e] at h
  simp only [id] at h
  omega

theorem main : H1 → H2 → OMA.R_mo_261273_R2.H2 := by
  intro h₁ h₂ n hn F fs fl rim two wide cuts
  by_cases clean : ∀ a b c d : Fin n, a.val+1=c.val → b.val+1=d.val → c.val < b.val →
      F a b → ¬ F c d
  case neg =>
    push Not at clean
    obtain ⟨a,b,c,d,hac,hbd,lt,ab,cd⟩ := clean
    exact exchange hn F rim a b c d hac hbd lt ab cd
  have inner := h₁ n hn F fs fl rim two wide cuts clean
  have split := h₂ n hn F fs fl rim two wide cuts clean
  let o : Fin n := ⟨0,by omega⟩
  let z : Fin n := ⟨n-1,by omega⟩
  let Closed := fun U : Finset (Fin n) => ∀ x ∈ U, ∀ y, F x y →
      ¬ (x.val+1=y.val ∨ y.val+1=x.val) → y ∈ U
  obtain ⟨_,_,left,_⟩ := cuts n le_rfl
  obtain ⟨_,_,_,right,_⟩ := cuts 0 (Nat.zero_le _)
  obtain ⟨U,ou,su,cu⟩ := left 0 (by omega)
  obtain ⟨W,ow,sw,cw⟩ := right (n-1) (by omega) (by omega)
  have u0 : o ∉ U := fun h => (lt_irrefl 0) (su o h).1
  have wz : z ∉ W := fun h => (lt_irrefl (n-1)) (sw z h).2.1
  have clU : Closed U := fun x hx y => cu x hx y (Nat.zero_le _) y.isLt
  have clW : Closed W := fun x hx y => cw x hx y (Nat.zero_le _) (by omega)
  by_cases odd : Odd (U ∩ W).card
  · apply inner
    exact ⟨U ∩ W,odd,fun x hx y f g => mem_inter.mpr
      ⟨clU x (mem_inter.mp hx).1 y f g,clW x (mem_inter.mp hx).2 y f g⟩,
      fun h => u0 (mem_inter.mp h).1,fun h => wz (mem_inter.mp h).2⟩
  have od : Odd (U \ W).card := by
    have h := card_sdiff_add_card_inter U W
    rw [Nat.odd_iff] at ou odd ⊢
    omega
  have cd : Closed (U \ W) := by
    intro x hx y f g
    obtain ⟨xu,xw⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨clU x xu y f g,
      fun yw => xw (clW y yw x (fs _ _ f) (fun e => g e.symm))⟩
  by_cases wo : o ∈ W
  · by_cases dz : z ∈ U \ W
    · exact split ⟨W,U \ W,ow,od,clW,cd,disjoint_sdiff,wo,dz⟩
    · exact inner ⟨U \ W,od,cd,fun h => u0 (mem_sdiff.mp h).1,dz⟩
  · exact inner ⟨W,ow,clW,wo,wz⟩

end OMA.R_mo_261273_R2_H2_R1

