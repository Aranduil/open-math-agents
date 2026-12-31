import OMAReductions.R_oeis_a275299_R1_H2_R1

/-!
# A275299: removing full norm fibers by an injection out of the boundary

Source: https://oeis.org/A275299
Credit: @retiredrats
The complete norm and boundary formulation is due to @billylubanski.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a275299.R1.H2.R1.lean

At fixed x,d let M = 2n-2x³-d² = u²+2w². For any split prime p dividing
M with d²+2(pd)² ≤ M, a boundary point u<d has w≥pd. Rotate it out of the
boundary using a norm-p² multiplier and the appropriate sign. The absolute
value of one inverse coordinate recovers u, so no two points use the same
partner. H3 discards exactly the eligible fibers that meet the boundary.
Untouched fibers with no boundary point remain available as a surplus.
-/

namespace OMA.R_oeis_a275299_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p%8=1 ∨ p%8=3) →
    ∃ A B : ℕ, 0 < A ∧ A < p ∧ 0 < B ∧ B < p ∧ A^2+2*B^2=p^2

def H2 : Prop :=
  ∀ p A B M d : ℕ, p.Prime → 0 < A → A < p → 0 < B → B < p →
    A^2+2*B^2=p^2 → p ∣ M → d^2 + 2*(p*d)^2 ≤ M →
    let S := {v : ℕ × ℕ | v.1^2+2*v.2^2=M ∧ v.1<d}
    ∃ f : ℕ × ℕ → ℕ × ℕ, Set.InjOn f S ∧
      ∀ v ∈ S, (f v).1^2+2*(f v).2^2=M ∧ d ≤ (f v).1

def H3 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let cut := fun M d : ℕ =>
      (∃ u w : ℕ, u < d ∧ u^2+2*w^2=M) ∧
      ∃ p : ℕ, p.Prime ∧ (p%8=1 ∨ p%8=3) ∧ p ∣ M ∧ d^2+2*(p*d)^2 ≤ M
    let V : Set (ℕ × ℕ × ℕ × ℕ) :=
      {t | (IsSquare ((t.1 : ℤ) - t.2.1) ∧
        2*t.1^3 + t.2.1^2 + t.2.2.1^2 + 2*t.2.2.2^2 = 2*n) ∧
        ¬ cut (2*n-2*t.1^3-t.2.1^2) t.2.1}
    2 * {t ∈ V | t.2.2.1 < t.2.1}.ncard ≤ V.ncard

theorem half (S : Set (ℕ × ℕ × ℕ × ℕ)) (fin : S.Finite)
    (F : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ)
    (closed : ∀ x d v, (x,d,v) ∈ S → v.1 < d →
      (x,d,F x d v) ∈ S ∧ d ≤ (F x d v).1)
    (inj : ∀ x d u v, (x,d,u) ∈ S → u.1 < d → (x,d,v) ∈ S → v.1 < d →
      F x d u = F x d v → u = v) :
    2 * {t ∈ S | t.2.2.1 < t.2.1}.ncard ≤ S.ncard := by
  let B := {t ∈ S | t.2.2.1 < t.2.1}
  have sub : B ⊆ S := fun _ h => h.1
  have bound : B.ncard ≤ (S \ B).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun t => (t.1,t.2.1,F t.1 t.2.1 t.2.2)) ?_ ?_
      (fin.subset Set.sdiff_subset)
    · rintro ⟨x,d,v⟩ ⟨h,h'⟩
      obtain ⟨a,b⟩ := closed x d v h h'
      exact ⟨a, fun g => (not_lt_of_ge b) g.2⟩
    · rintro ⟨x,d,u⟩ ⟨h,h'⟩ ⟨y,e,v⟩ ⟨g,g'⟩ he
      change (x,d,F x d u) = (y,e,F y e v) at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,eq⟩ := he
      rw [inj x d u v h h' g g' eq]
  have := Set.ncard_sdiff_add_ncard_of_subset sub fin
  change 2 * B.ncard ≤ S.ncard
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275299_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  let cut := fun M d : ℕ =>
    (∃ u w : ℕ, u < d ∧ u^2+2*w^2=M) ∧
    ∃ p : ℕ, p.Prime ∧ (p%8=1 ∨ p%8=3) ∧ p ∣ M ∧ d^2+2*(p*d)^2 ≤ M
  let M := fun x d : ℕ => 2*n-2*x^3-d^2
  let R : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t | IsSquare ((t.1 : ℤ) - t.2.1) ∧
      2*t.1^3 + t.2.1^2 + t.2.2.1^2 + 2*t.2.2.2^2 = 2*n}
  let S := {t ∈ R | cut (M t.1 t.2.1) t.2.1}
  let V := {t ∈ R | ¬ cut (M t.1 t.2.1) t.2.1}
  let edge := fun W : Set (ℕ × ℕ × ℕ × ℕ) => {t ∈ W | t.2.2.1 < t.2.1}
  have fin : R.Finite := by
    apply (Set.finite_Iic ((2*n,2*n,2*n,2*n) : ℕ × ℕ × ℕ × ℕ)).subset
    rintro ⟨x,d,u,w⟩ ⟨_,e⟩
    change 2*x^3+d^2+u^2+2*w^2=2*n at e
    change x ≤ 2*n ∧ d ≤ 2*n ∧ u ≤ 2*n ∧ w ≤ 2*n
    have a (t : ℕ) : t ≤ t^2 := Nat.le_self_pow (by decide) t
    have b : x ≤ x^3 := Nat.le_self_pow (by decide) x
    have := a d
    have := a u
    have := a w
    omega
  have fs : S.Finite := fin.subset (fun _ h => h.1)
  have fv : V.Finite := fin.subset (fun _ h => h.1)
  have existsF (x d : ℕ) :
      ∃ f : ℕ × ℕ → ℕ × ℕ, cut (M x d) d →
        let T := {v : ℕ × ℕ | v.1^2+2*v.2^2=M x d ∧ v.1<d}
        Set.InjOn f T ∧ ∀ v ∈ T, (f v).1^2+2*(f v).2^2=M x d ∧ d ≤ (f v).1 := by
    by_cases hc : cut (M x d) d
    · obtain ⟨p,hp,mod,dv,lg⟩ := hc.2
      obtain ⟨A,B,ha,hap,hb,hbp,norm⟩ := h₁ p hp mod
      obtain ⟨f,good⟩ := h₂ p A B _ d hp ha hap hb hbp norm dv lg
      exact ⟨f,fun _ => good⟩
    · exact ⟨id,fun h => (hc h).elim⟩
  choose F hf using existsF
  have norm (x d : ℕ) (t : ℕ × ℕ) (h : (x,d,t) ∈ R) :
      t.1^2+2*t.2^2=M x d := by
    have e : 2*x^3+d^2+t.1^2+2*t.2^2=2*n := h.2
    unfold M
    omega
  have hs : 2*(edge S).ncard ≤ S.ncard := by
    refine half S fs F ?_ ?_
    · intro x d v h l
      obtain ⟨he,le⟩ := (hf x d h.2).2 v ⟨norm x d v h.1,l⟩
      refine ⟨⟨⟨h.1.1,?_⟩,h.2⟩,le⟩
      have hd := norm x d v h.1
      have old : 2*x^3+d^2+v.1^2+2*v.2^2=2*n := h.1.2
      change 2*x^3+d^2+(F x d v).1^2+2*(F x d v).2^2=2*n
      omega
    · intro x d u v hu lu hv lv eq
      exact (hf x d hu.2).1 ⟨norm x d u hu.1,lu⟩ ⟨norm x d v hv.1,lv⟩ eq
  have hv : 2*(edge V).ncard ≤ V.ncard := h₃ n hn
  have union : R = S ∪ V := by
    ext t
    by_cases h : cut (M t.1 t.2.1) t.2.1 <;> simp [S,V,h]
  have dis : Disjoint S V := Set.disjoint_left.mpr (fun _ h g => g.2 h.2)
  have er : edge R = edge S ∪ edge V := by rw [union];ext t;simp [edge]
  have e : R.ncard = S.ncard+V.ncard := by rw [union,Set.ncard_union_eq dis fs fv]
  have g := Set.ncard_union_le (edge S) (edge V)
  change 2*(edge R).ncard ≤ R.ncard
  rw [er]
  omega

end OMA.R_oeis_a275299_R1_H2_R1_H2_R1
