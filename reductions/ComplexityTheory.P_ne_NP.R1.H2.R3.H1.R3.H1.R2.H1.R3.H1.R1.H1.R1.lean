import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3_H1_R1

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R3.H1.R1.H1.R1
-- Credit: @rara-error

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3_H1_R1_H1_R1
open ComplexityTheory

/-
Choose an image. Two length-preserving maps have arbitrary overlap.
Whenever one misses a word, the other reaches it with both flags.
Only a bit is requested from the algorithm. Either answer is accepted
on the overlap and the algorithm never needs to produce a witness.

There is no bound on multiplicities in the assumptions. We count the
two domains together to get the local restrictions of the parent.
-/
def H1 : Prop :=
  ∃ (F : Bool → List Bool → List Bool) (B : Bool → List Bool → Bool),
    (∀ i, IsPolyTime (F i)) ∧ (∀ i, IsPolyTime (B i)) ∧
    (∀ i x, (F i x).length = x.length) ∧
    (∀ (i : Bool) y, (∀ x, F i x ≠ y) → ∀ j, ∃ z, F (!i) z = y ∧ B (!i) z = j) ∧
    ∀ p : List Bool → Bool, IsPolyTime p → ∃ y, ∀ x, F (p y) x ≠ y

def H2 : Prop :=
  IsPolyTime (fun x : List Bool => !(x.headD false)) ∧
  (∀ F : Bool → List Bool → List Bool, (∀ i, IsPolyTime (F i)) →
    IsPolyTime (fun x : List Bool => F (x.headD false) x.tail)) ∧
  ∀ B : Bool → List Bool → Bool, (∀ i, IsPolyTime (B i)) →
    IsPolyTime (fun x : List Bool => B (x.headD false) x.tail)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381505
lemma onto {f : (List Bool) → (List Bool)} (len : ∀ x, (f x).length = x.length)
    (inj : Function.Injective f) : Function.Surjective f := by
  intro y
  let S := {x : (List Bool) // x.length = y.length}
  let e : S → (Fin y.length → Bool) := fun x i => x.val.getD i false
  have back (x : S) : List.ofFn (e x) = x.val := by
    apply List.ext_getElem
    · simp [x.property]
    · intro j _ hj
      simp [e, List.getElem?_eq_getElem hj]
  let : Finite S := Finite.of_injective e (by
    intro x z h
    exact Subtype.ext ((back x).symm.trans ((congrArg List.ofFn h).trans (back z))))
  let g : S → S := fun x => ⟨f x.val, (len _).trans x.property⟩
  have h : Function.Injective g := fun _ _ he => Subtype.ext (inj (congrArg Subtype.val he))
  obtain ⟨x,hx⟩ := (Finite.injective_iff_bijective.mp h).2 ⟨y,rfl⟩
  exact ⟨x.val, congrArg Subtype.val hx⟩


theorem exactlyTwo {f U V : (List Bool) → (List Bool)}
    (width : ∀ i x, (f (i :: x)).length = x.length)
    (pair : ∀ y, U y ≠ [] ∧ V y ≠ [] ∧ f (U y) = y ∧ f (V y) = y ∧ U y ≠ V y)
    (x y : (List Bool)) : (x ≠ [] ∧ f x = y) ↔ (x = U y ∨ x = V y) := by
  let g := fun (i : Bool) y => if i then U y else V y
  have h (i y) : g i y ≠ [] ∧ f (g i y) = y := by
    obtain ⟨u,v,a,b,_⟩ := pair y
    cases i
    · exact ⟨v,b⟩
    · exact ⟨u,a⟩
  let p := fun w : (List Bool) => if w.isEmpty then [] else g (w.headD false) w.tail
  have len (w) : (p w).length = w.length := by
    cases w with
    | nil => rfl
    | cons i z =>
      change (g i z).length = z.length + 1
      obtain ⟨ne,e⟩ := h i z
      cases hg : g i z with
      | nil => contradiction
      | cons j t =>
        rw [hg] at e
        rw [← e,width,List.length_cons]
  have inj : Function.Injective p := by
    rintro (_ | ⟨i,z⟩) (_ | ⟨j,w⟩) e
    · rfl
    · exact ((h j w).1 e.symm).elim
    · exact ((h i z).1 e).elim
    · change g i z = g j w at e
      have zw := (h i z).2.symm.trans ((congrArg f e).trans (h j w).2)
      subst w
      cases i <;> cases j
      · rfl
      · exact ((pair z).2.2.2.2 e.symm).elim
      · exact ((pair z).2.2.2.2 e).elim
      · rfl
  constructor
  · rintro ⟨hne,e⟩
    obtain ⟨w,rfl⟩ := onto len inj x
    cases w with
    | nil => exact (hne rfl).elim
    | cons i z =>
      have zy := (h i z).2.symm.trans e
      rw [← zy]
      cases i
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro (rfl|rfl)
    · exact h true y
    · exact h false y

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3_H1_R1.H1 := by
  rintro ⟨F,B,hF,hB,width,cover,hard⟩ ⟨ha,dispatch,flag⟩
  let f (x : List Bool) := F (x.headD false) x.tail
  let a (x : List Bool) := !(x.headD false)
  let b (x : List Bool) := B (x.headD false) x.tail
  have len (i x) : (f (i :: x)).length = x.length := width i x
  have hits (y) : ∃ u v, u ≠ [] ∧ v ≠ [] ∧ f u = y ∧ f v = y ∧
      [a u,b u] ≠ [a v,b v] := by
    by_cases h : ∀ i, ∃ x, F i x = y
    · obtain ⟨x,hx⟩ := h false
      obtain ⟨z,hz⟩ := h true
      exact ⟨false :: x,true :: z,by simp,by simp,hx,hz,by simp [a]⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      obtain ⟨x,hx,ex⟩ := cover i y hi false
      obtain ⟨z,hz,ez⟩ := cover i y hi true
      exact ⟨(!i) :: x,(!i) :: z,by simp,by simp,hx,hz,by simp [b,ex,ez]⟩
  choose U V pair using hits
  have bound (x y) (ne : x ≠ []) (e : f x = y) : x = U y ∨ x = V y := by
    apply (exactlyTwo (U := U) (V := V) len (fun t => ?_) x y).mp ⟨ne,e⟩
    obtain ⟨u,v,s,t',d⟩ := pair t
    exact ⟨u,v,s,t',fun eq => d (by rw [eq])⟩
  refine ⟨f,a,b,dispatch F hF,ha,flag B hB,len,?_,?_,?_⟩
  · intro x z nx nz e diff
    let y := f x
    have dx := bound x y nx rfl
    have dz := bound z y nz e.symm
    have d := (pair y).2.2.2.2
    rcases dx with h|h <;> rcases dz with j|j <;> rw [h,j]
    · exact (diff (h.trans j.symm)).elim
    · exact d
    · exact Ne.symm d
    · exact (diff (h.trans j.symm)).elim
  · intro x z w nx nz nw xz xw
    have dx := bound x (f x) nx rfl
    have dz := bound z (f x) nz xz.symm
    have dw := bound w (f x) nw xw.symm
    rcases dx with h|h <;> rcases dz with j|j <;> rcases dw with k|k <;>
      first | exact Or.inl (h.trans j.symm) | exact Or.inr (Or.inl (h.trans k.symm)) | exact Or.inr (Or.inr (j.trans k.symm))
  · intro p q hp _
    obtain ⟨y,miss⟩ := hard p hp
    obtain ⟨z,hz,hb⟩ := cover (p y) y miss (q y)
    refine ⟨(!(p y)) :: z,by simp,?_,?_⟩
    · change p (F (!(p y)) z) = !(!(p y))
      rw [hz, Bool.not_not]
    · change q (F (!(p y)) z) = B (!(p y)) z
      rw [hz,hb]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3_H1_R1_H1_R1

