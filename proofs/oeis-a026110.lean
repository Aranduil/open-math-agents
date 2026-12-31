import OMAStatements.S_oeis_a026110

open OMA.S_oeis_a026110

-- The unrestricted trinomial rows and their horizontal recurrence.
private def T : ℕ → ℤ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | l+1, d => T l (d-1) + T l d + T l (d+1)

private theorem reflT (l : ℕ) : ∀ d, T l (-d) = T l d := by
  induction l with
  | zero => simp [T]
  | succ l ih =>
    intro d
    rw [T, T, show -d-1 = -(d+1) by ring, show -d+1 = -(d-1) by ring, ih, ih, ih]
    ring

private theorem row (l : ℕ) : ∀ d : ℤ,
    ((l : ℤ)+d+1)*T l (d+1) + d*T l d - ((l : ℤ)-d+1)*T l (d-1) = 0 := by
  induction l with
  | zero => intro d; simp [T]; split_ifs <;> omega
  | succ l ih =>
    intro d
    simp only [T, add_sub_cancel_right, sub_add_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination (norm := (simp only [add_sub_cancel_right, sub_add_cancel]; ring))
      ih (d+1) + ih d + ih (d-1)

private def W (l : ℕ) (y : ℤ) : Set (Fin (l+1) → ℕ) :=
  {s | s 0 = 1 ∧ (s (Fin.last l) : ℤ) = y ∧
       ∀ i j : Fin (l+1), j.val = i.val+1 → |(s j : ℤ) - s i| ≤ 1}

-- Extend the reflection formula to y = -1. Both sides vanish there, so
-- the three-predecessor recursion works unchanged at the lower boundary.
private theorem count (l : ℕ) (y : ℤ) (hy : -1 ≤ y) :
    (W l y).Finite ∧ ((W l y).ncard : ℤ) = T l (y-1) - T l (y+3) := by
  induction l generalizing y with
  | zero =>
    have w : W 0 y = if y = 1 then {fun _ => 1} else ∅ := by
      ext s
      simp only [W, Set.mem_ofPred_eq]
      have e : s = (fun _ => s 0) := funext fun i => congrArg s (Fin.ext (by simp))
      rw [e]
      split <;> simp <;> grind
    rw [w]
    split <;> simp [T] <;> split_ifs <;> omega
  | succ l ih =>
    by_cases h : y = -1
    · subst y
      have w : W (l+1) (-1) = ∅ := Set.eq_empty_of_forall_notMem (by
        rintro s ⟨_,e,_⟩
        omega)
      rw [w]
      norm_num only [show (-1:ℤ)-1 = -2 by norm_num, show (-1:ℤ)+3 = 2 by norm_num,
        reflT, sub_self, Set.ncard_empty, Nat.cast_zero]
      exact ⟨Set.finite_empty, trivial⟩
    let put (s : Fin (l+1) → ℕ) (i : Fin (l+2)) :=
      if hi : i.val < l+1 then s ⟨i.val,hi⟩ else y.toNat
    have inj : Function.Injective put := by
      intro s t e
      funext i
      simpa only [put, i.isLt, dite_true] using congrFun e ⟨i.val,by omega⟩
    have w : W (l+1) y = put '' (W l (y-1) ∪ W l y ∪ W l (y+1)) := by
      ext s
      constructor
      · rintro ⟨h0,hL,hs⟩
        let t := fun i : Fin (l+1) => s ⟨i.val,by omega⟩
        refine ⟨t, ?_, ?_⟩
        · have ht : t ∈ W l (t (Fin.last l)) := ⟨h0,rfl,fun i j e => hs _ _ e⟩
          have step : |y - (t (Fin.last l) : ℤ)| ≤ 1 := by
            rw [← hL]
            exact hs ⟨l,by omega⟩ (Fin.last _) rfl
          rw [abs_le] at step
          obtain e | e | e : (t (Fin.last l):ℤ) = y-1 ∨ (t (Fin.last l):ℤ) = y ∨
              (t (Fin.last l):ℤ) = y+1 := by omega
          · exact Or.inl (Or.inl (e ▸ ht))
          · exact Or.inl (Or.inr (e ▸ ht))
          · exact Or.inr (e ▸ ht)
        · funext i
          by_cases e : i.val < l+1
          · simp only [put,t,e,dite_true]
          rw [show i = Fin.last _ by ext; simp; omega]
          simp [put,← hL]
      · rintro ⟨t,ht,rfl⟩
        have ht0 : t 0 = 1 ∧ (∀ i j : Fin (l+1), j.val = i.val+1 → |(t j : ℤ)-t i| ≤ 1) ∧
            |y-(t (Fin.last l):ℤ)| ≤ 1 := by
          rcases ht with (⟨e,f,g⟩|⟨e,f,g⟩)|⟨e,f,g⟩ <;>
            exact ⟨e,g,by rw [abs_le]; omega⟩
        refine ⟨by simpa [put] using ht0.1, by simp [put]; omega, ?_⟩
        intro i j he
        simp only [put, show i.val < l+1 by omega, dite_true]
        split
        · exact ht0.2.1 _ _ he
        · rw [Int.toNat_of_nonneg (by omega),
            show (⟨i.val,by omega⟩ : Fin (l+1)) = Fin.last _ by ext; simp; omega]
          exact ht0.2.2
    have dis (a b : ℤ) (hab : a ≠ b) : Disjoint (W l a) (W l b) := by
      rw [Set.disjoint_left]
      exact fun _ ha hb => hab (ha.2.1.symm.trans hb.2.1)
    obtain ⟨fa,ca⟩ := ih (y-1) (by omega)
    obtain ⟨fb,cb⟩ := ih y hy
    obtain ⟨fc,cc⟩ := ih (y+1) (by omega)
    rw [w, Set.ncard_image_of_injective _ inj,
      Set.ncard_union_eq (Set.disjoint_union_left.mpr
        ⟨dis _ _ (by omega), dis _ _ (by omega)⟩) (fa.union fb) fc,
      Set.ncard_union_eq (dis _ _ (by omega)) fa fb]
    refine ⟨((fa.union fb).union fc).image _, ?_⟩
    push_cast
    rw [ca,cb,cc,T,T]
    ring_nf

-- Remove the initial forced step before applying the reflection formula.
private theorem closed (l : ℕ) : a (l+1) = T l 3 - T l 7 := by
  let put : (Fin (l+1) → ℕ) → Fin (l+2) → ℕ := fun t => Fin.cons 0 t
  have inj : Function.Injective put := by
    intro s t e
    funext i
    simpa [put] using congrFun e i.succ
  have w : walks (l+1) = put '' (W l 4) := by
    ext s
    constructor
    · rintro ⟨a,b,c,d⟩
      refine ⟨Fin.tail s,⟨?_,?_,?_⟩,?_⟩
      · exact c (Fin.succ 0) rfl
      · exact_mod_cast b (Fin.last _) rfl
      · intro i j he
        exact d i.succ j.succ (by simp [he]) (by simp only [Fin.val_succ]; omega)
      · unfold put
        have w := Fin.cons_self_tail s
        rw [a 0 rfl] at w
        exact w
    · rintro ⟨t,⟨ht,hL,d⟩,rfl⟩
      refine ⟨fun i hi => by rw [show i=0 from Fin.ext hi]; simp [put],?_,?_,?_⟩
      · intro i hi
        rw [show i=(Fin.last l).succ from Fin.ext hi]
        simp only [put,Fin.cons_succ]
        exact_mod_cast hL
      · intro i hi
        rw [show i=Fin.succ 0 from Fin.ext hi]
        simpa [put] using ht
      · intro i j he hh
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp only [Fin.val_succ,Fin.val_zero] at he hh <;> try omega
        simp only [put,Fin.cons_succ]
        exact d _ _ (by omega)
  unfold a
  rw [w,Set.ncard_image_of_injective _ inj]
  exact (count l 4 (by decide)).2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026110.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+5 := ⟨n-5,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [closed (m+4),closed (m+3),closed (m+2),closed (m+1),closed m]
  simp only [T]
  let z : ℤ := m
  linear_combination (norm := (dsimp [z]; norm_num [reflT]; ring))
    9*row m 1 + (z+25)*row m 2 + 14*row m 3 + (-2*(z-5))*row m 4
    + (-2*(z+5))*row m 6 - 6*row m 7 + (z-5)*row m 8 - row m 9
    + (z+1)*row m 10
