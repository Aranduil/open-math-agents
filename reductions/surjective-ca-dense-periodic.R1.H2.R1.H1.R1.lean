import OMAReductions.R_surjective_ca_dense_periodic_R1_H2_R1

-- Credit: @qixingyiguan
namespace OMA.R_surjective_ca_dense_periodic_R1_H2_R1_H1_R1

/-- A finite-ring image-size bound. For the chosen circumference the
bound must survive arbitrarily many updates, with no choice of a period. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (f : (Fin (2*r+1) → Fin n) → Fin n), 2 ≤ n → 1 ≤ r →
    let U := fun (x : ℤ → Fin n) (i : ℤ) => f (fun j => x (i - r + j))
    Function.Surjective U → ¬ Function.Injective U →
    ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧
      let q := k * (2*m+1)
      let T := fun (x : ZMod q → Fin n) (i : ZMod q) => f (fun j => x (i - r + j.val))
      ∀ a : ℕ, (n^(2*m+1)-1)^k < Nat.card (Set.range (T^[a]))

/-- Consecutive centered blocks cover a cycle, independently of the dynamics. -/
def H2 : Prop :=
  ∀ k m : ℕ, 0 < k → ∀ i : ZMod (k * (2*m+1)),
    ∃ (j : Fin k) (t : Fin (2*m+1)),
      (((((j.val * (2*m+1) + m : ℕ) : ℤ) + (t.val - (m : ℤ))) : ℤ) :
        ZMod (k * (2*m+1))) = i

lemma periodic_image {A : Type} [Finite A] (T : A → A) :
    ∃ a p : ℕ, 0 < p ∧ ∀ x ∈ Set.range (T^[a]), T^[p] x = x := by
  obtain ⟨b,c,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => T^[j])
  have pair : ∃ a d : ℕ, a < d ∧ T^[a] = T^[d] := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨b,c,h,he⟩
    · exact ⟨c,b,h,he.symm⟩
  obtain ⟨a,d,had,eq⟩ := pair
  refine ⟨a,d-a,by omega,?_⟩
  rintro _ ⟨y,rfl⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel had.le, ← eq]

theorem main : H1 → H2 → OMA.R_surjective_ca_dense_periodic_R1_H2_R1.H1 := by
  classical
  rintro bound cover n F hn ⟨r,f,hr,rule⟩ sur nin m
  have e : F = fun (x : ℤ → Fin n) (i : ℤ) => f (fun j => x (i - r + j)) :=
    funext fun x => funext (rule x)
  obtain ⟨k,hk,hbound⟩ := bound n r f hn hr (e ▸ sur) (e ▸ nin) m
  let q := k * (2*m+1)
  let _ : NeZero q := ⟨(Nat.mul_pos hk (by omega : 0 < 2*m+1)).ne'⟩
  let T := fun (x : ZMod q → Fin n) (i : ZMod q) => f (fun j => x (i - r + j.val))
  let lift := fun (x : ZMod q → Fin n) (i : ℤ) => x (i : ZMod q)
  have sem : Function.Semiconj lift T F := by
    intro x
    funext i
    rw [rule]
    change f (fun j => x ((i : ZMod q) - r + j.val)) =
      f (fun j => x ((↑(i - r + j.val) : ZMod q)))
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  obtain ⟨a,p,hp,hfix⟩ := periodic_image T
  let c : Fin k → ℤ := fun j => (j.val * (2*m+1) + m : ℕ)
  let B := Finset.univ.sup (fun j => (c j).natAbs)
  refine ⟨p,k,B,c,hp,fun j => Finset.le_sup (f := fun l => (c l).natAbs)
    (Finset.mem_univ j),?_⟩
  intro N
  let S := Set.range (T^[a])
  let b := (Fintype.equivFin ↥S).symm
  let w := fun (l : Fin (Fintype.card ↥S)) (j : Fin k) (t : Fin (2*m+1)) =>
    lift (b l).val (c j + (t.val - (m : ℤ)))
  have many : (n^(2*m+1)-1)^k < Nat.card ↥S := hbound a
  rw [Nat.card_eq_fintype_card] at many
  refine ⟨_,w,many,?_,?_⟩
  · intro l l' h
    apply b.injective
    apply Subtype.ext
    funext i
    obtain ⟨j,t,ht⟩ := cover k m hk i
    rw [← ht]
    exact congrFun (congrFun h j) t
  · intro l
    have ret : F^[p] (lift (b l).val) = lift (b l).val :=
      ((sem.iterate_right p) (b l).val).symm.trans (congrArg lift (hfix _ (b l).property))
    exact ⟨lift (b l).val,fun i _ => congrFun ret i,fun _ _ => rfl⟩

end OMA.R_surjective_ca_dense_periodic_R1_H2_R1_H1_R1
