import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-!
# Three-row support and paired tail exchange in the balanced distinct class

Original degree-seven problem by @thatoneguy006. The balanced branch is H4
of @drdedge's reduction PR 417213. The restriction to five inputs adapts the
tail normalization used in the unbalanced sibling proof, PR 418103.

Use the two triples separately to bound their edge supports, then couple their
paired symbols and recover three differences of colors from the exchanged
symbols. The common color is the label absent from the opposite pair of head
labels. A shared edge may carry it. We impose a bound on the union of the
three graphs, with no one-agreement assertion for individual pairs.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
open Function Finset
open scoped Classical

/-- Isolated class rigidity. Four required colors in a triple force at
most thirteen different input-output pairs out of the fifteen incidences. -/
def H1 : Prop :=
  ∀ (x y z w : Fin 5 → ℚ) (p : Fin 3 → Equiv.Perm (Fin 5)) (c : Fin 3 → ℚ) (d : ℚ),
    let T := fun h i => (x i + y (p h i), z i + w (p h i))
    let L := fun h i => z i + y (p h i)
    Injective x → Injective y → Injective z → Injective w →
    Injective (fun i => x i - z i) → Injective c →
    (∀ h, Injective fun i => (T h i).1) →
    (∀ h i, ∃ j, T h i = T 0 j) →
    (∀ h k, (∃ i, L h i = c k) ↔ k ≠ h) →
    (∀ j, c j ≠ d) → (∀ h, ∃ i, L h i = d) →
    (univ.image (fun a : Fin 3 × Fin 5 => (a.2, p a.1 a.2))).card ≤ 13

/-- Exclude the two bounded triples with three shared paired symbols and
the color differences recovered from the exchanged symbols. -/
def H2 : Prop :=
  ¬ ∃ (x y z w : Fin 5 → ℚ) (p : Bool → Fin 3 → Equiv.Perm (Fin 5)) (c : Bool × Fin 3 → ℚ),
    let T := fun b h i => (x i + y (p b h i), z i + w (p b h i))
    let L := fun b h i => z i + y (p b h i)
    Injective x ∧ Injective y ∧ Injective z ∧ Injective w ∧
    Injective (fun i => x i - z i) ∧ Injective c ∧
    (∀ b h, Injective fun i => (T b h i).1) ∧
    (∀ b h i, ∃ j, T b h i = T b 0 j) ∧
    (∀ b, (univ.image (fun a : Fin 3 × Fin 5 => (a.2, p b a.1 a.2))).card ≤ 13) ∧
    (∀ b h k, (∃ i, L b h i = c (b,k)) ↔ k ≠ h) ∧
    ∃ (m n : Bool → Fin 3) (a d r : Fin 5), a ≠ d ∧
      (∀ b, m b ≠ n b) ∧
      (∀ b h k, k ≠ m b → k ≠ n b → ∃ i, L b h i = c (!b,k)) ∧
      (∀ i, (∃ j, T true 0 i = T false 0 j) ↔ i ≠ a ∧ i ≠ d) ∧
      (∀ i j, (T true 0 i).1 = (T false 0 j).1 → T true 0 i = T false 0 j) ∧
      (∀ j, (T false 0 r).1 ≠ (T true 0 j).1) ∧
      c (true,m false) - c (false,m true) = (T true 0 a).1 - (T false 0 r).1 ∧
      c (false,n true) - c (true,n false) = (T true 0 a).1 - (T false 0 r).1 ∧
      c (true,n false) - c (false,m true) = (T true 0 d).2 - (T false 0 r).2

lemma balancedRows (A : Finset (Fin 6)) (hA : A.card = 3) :
    ∃ e : Bool → Fin 3 → Fin 6, Injective (fun u : Bool × Fin 3 => e u.1 u.2) ∧
      (∀ i, e false i ∈ A) ∧ (∀ i, e true i ∉ A) ∧
      (∀ j ∈ A, ∃ i, e false i = j) ∧ (∀ j ∉ A, ∃ i, e true i = j) := by
  have hB : Aᶜ.card = 3 := by rw [card_compl, hA]; decide
  let f := (equivFinOfCardEq hA).symm
  let g := (equivFinOfCardEq hB).symm
  let e : Bool → Fin 3 → Fin 6
    | false, i => f i
    | true, i => g i
  have hl (i) : e false i ∈ A := (f i).property
  have hr (i) : e true i ∉ A := mem_compl.mp (g i).property
  refine ⟨e, ?_, hl, hr, ?_, ?_⟩
  · rintro ⟨b,i⟩ ⟨d,j⟩ (h : e b i = e d j)
    cases b <;> cases d
    · exact Prod.ext rfl (f.injective (Subtype.ext h))
    · exact (hr j (h ▸ hl i)).elim
    · exact (hr i (h.symm ▸ hl j)).elim
    · exact Prod.ext rfl (g.injective (Subtype.ext h))
  · intro j hj
    exact ⟨f.symm ⟨j,hj⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩
  · intro j hj
    exact ⟨g.symm ⟨j,mem_compl.mpr hj⟩, congrArg Subtype.val (g.apply_symm_apply _)⟩

lemma fiveSlots :
    ∃ f : Fin 5 → Fin 7, Injective f ∧
      (∀ i, ¬ (f i).val < 2) ∧ (∀ i : Fin 7, ¬ i.val < 2 → ∃ j, f j = i) := by
  refine ⟨fun i => ⟨i.val + 2, by omega⟩, ?_, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val h)
  · intro i
    exact Nat.not_lt.mpr (Nat.le_add_left 2 i.val)
  · intro i h
    refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_⟩
    exact Nat.sub_add_cancel (by omega)

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2
  rintro ⟨P,S,X,Y,Z,W,c,hXY,hZW,hX,hY,hZ,hW,hD,_,hc,hcover,_,_,_,hblock,_,_,_,_,_,_,
    hcard,hU,_,_,r,s,t,v,hr,hs,hrs,ht,hv,htv,_,hleft,hright⟩
  let A := univ.filter fun h => P h 0 = 0
  obtain ⟨e,he,hl,hu,hla,hua⟩ := balancedRows A hcard
  obtain ⟨f,hf,hout,hin⟩ := fiveSlots
  have hej (b) : Injective (e b) := by
    intro i j h
    have heq : (b,i) = (b,j) := he h
    exact congrArg Prod.snd heq
  have zero (h) : P h 0 = 0 ↔ h ∈ A := by simp [A]
  have small (i : Fin 7) (hi : i.val < 2) : i = 0 ∨ i = 1 := by omega
  have one (h) : P h 1 = 1 ↔ h ∈ A := by
    have h0 := small _ ((hblock h 0).mpr (by decide))
    have h1' := small _ ((hblock h 1).mpr (by decide))
    have hd := (P h).injective.ne (by decide : (0 : Fin 7) ≠ 1)
    rw [← zero]
    exact ⟨fun h => h0.resolve_right (fun h' => hd (h'.trans h.symm)),
      fun h => h1'.resolve_left (fun h' => hd (h.trans h'.symm))⟩
  -- On a fixed class the two head columns do not vary.
  have heads (b i j) (a : Fin 7) (ha : a.val < 2) : P (e b i) a = P (e b j) a := by
    apply hY
    refine add_left_cancel (a := Z a) ?_
    cases b <;> rcases small a ha with rfl | rfl
    · exact (hleft _ (hl i)).1.trans (hleft _ (hl j)).1.symm
    · exact (hleft _ (hl i)).2.trans (hleft _ (hl j)).2.symm
    · exact (hright _ (hu i)).1.trans (hright _ (hu j)).1.symm
    · exact (hright _ (hu i)).2.trans (hright _ (hu j)).2.symm
  have htail (b h i) : ∃ j, f j = P (e b h) (f i) :=
    hin _ (fun hlt => hout i ((hblock _ _).mp hlt))
  choose q hq using htail
  have hqinj (b h) : Injective (q b h) := by
    intro i j hij
    apply hf
    apply (P (e b h)).injective
    rw [← hq, ← hq, hij]
  let p := fun b h => Equiv.ofBijective (q b h) (hqinj b h).bijective_of_finite
  have hp (b h i) : f (p b h i) = P (e b h) (f i) := hq b h i
  let x := X ∘ f
  let y := Y ∘ f
  let z := Z ∘ f
  let w := W ∘ f
  let T := fun b h i => (x i + y (p b h i), z i + w (p b h i))
  let L := fun b h i => z i + y (p b h i)
  let Q := fun b h i => S (e b h) (f i)
  have ht1 (b h i) : (T b h i).1 = X (Q b h i) + Y (Q b h i) := by
    simp only [T,x,y,comp_apply,hp,Q,hXY]
  have ht2 (b h i) : (T b h i).2 = Z (Q b h i) + W (Q b h i) := by
    simp only [T,z,w,comp_apply,hp,Q,hZW]
  have hTi (b h) : Injective fun i => (T b h i).1 := by
    intro i j hij
    change (T b h i).1 = (T b h j).1 at hij
    rw [ht1,ht1] at hij
    exact hf ((S _).injective (hU hij))
  have matchEq (b h d g i j) : T b h i = T d g j ↔ Q b h i = Q d g j := by
    constructor
    · intro hh
      apply hU
      exact (ht1 _ _ _).symm.trans ((congrArg Prod.fst hh).trans (ht1 _ _ _))
    · intro hh
      apply Prod.ext
      · rw [ht1,ht1,hh]
      · rw [ht2,ht2,hh]
  have hSh (b h g) (a : Fin 7) (ha : a.val < 2) : S (e b h) a = S (e b g) a := by
    apply hU
    rw [← hXY,← hXY,heads b h g a ha]
  have hT (b h i) : ∃ j, T b h i = T b 0 j := by
    obtain ⟨a,ha⟩ := (S (e b 0)).surjective (Q b h i)
    have hh : ¬ a.val < 2 := by
      intro hlt
      rw [hSh b 0 h a hlt] at ha
      exact hout i (((S (e b h)).injective ha) ▸ hlt)
    obtain ⟨j,rfl⟩ := hin a hh
    exact ⟨j,(matchEq ..).mpr ha.symm⟩
  have hL (b h i) : L b h i = Z (f i) + Y (P (e b h) (f i)) := by
    simp only [L,z,y,comp_apply,hp]
  have privateHead (b h k) (a : Fin 7) (ha : a.val < 2) :
      Z a + Y (P (e b h) a) ≠ c (e b k) := by
    intro hh
    rw [heads b h k a ha] at hh
    exact ((hcover _ _).mp ⟨a,hh⟩) rfl
  have cover (b h k) : (∃ i, L b h i = c (e b k)) ↔ k ≠ h := by
    constructor
    · rintro ⟨i,hi⟩
      exact fun he' => (hcover _ _).mp ⟨f i, (hL _ _ _).symm.trans hi⟩ (congrArg (e b) he')
    · intro hk
      obtain ⟨a,ha⟩ := (hcover (e b h) (e b k)).mpr ((hej b).ne hk)
      obtain ⟨i,rfl⟩ := hin a (fun hh => privateHead b h k _ hh ha)
      exact ⟨i,(hL ..).trans ha⟩
  have headsC (b : Bool) : ∃ m n : Fin 3, m ≠ n ∧ ∀ h,
      Z 0 + Y (P (e b h) 0) = c (e (!b) m) ∧ Z 1 + Y (P (e b h) 1) = c (e (!b) n) := by
    cases b
    · obtain ⟨m,hm⟩ := hua r hr
      obtain ⟨n,hn⟩ := hua s hs
      refine ⟨m,n,fun h => hrs (hm.symm.trans ((congrArg (e true) h).trans hn)),fun h => ?_⟩
      rw [show (!false) = true from rfl,hm,hn]
      exact hleft _ (hl h)
    · obtain ⟨m,hm⟩ := hla t ht
      obtain ⟨n,hn⟩ := hla v hv
      refine ⟨m,n,fun h => htv (hm.symm.trans ((congrArg (e false) h).trans hn)),fun h => ?_⟩
      rw [show (!true) = false from rfl,hm,hn]
      exact hright _ (hu h)
  choose m n hmn hmn' using headsC
  have cross (b i j) : e b i ≠ e (!b) j := by
    intro h
    have heq : (b,i) = (!b,j) := he h
    have heq' : b = (!b) := congrArg Prod.fst heq
    exact (by decide : ∀ j : Bool, j ≠ (!j)) b heq'
  have tailCommon (b h k) (hm : k ≠ m b) (hn : k ≠ n b) :
      ∃ i, L b h i = c (e (!b) k) := by
    obtain ⟨a,ha⟩ := (hcover (e b h) (e (!b) k)).mpr (cross b h k).symm
    have hh : ¬ a.val < 2 := by
      intro ha'
      rcases small _ ha' with rfl|rfl
      · exact hm (hej _ (hc (ha.symm.trans (hmn' b h).1)))
      · exact hn (hej _ (hc (ha.symm.trans (hmn' b h).2)))
    obtain ⟨i,rfl⟩ := hin a hh
    exact ⟨i,(hL ..).trans ha⟩
  -- The third opposite label occurs on all three tails.
  have support (b) : (univ.image (fun a : Fin 3 × Fin 5 => (a.2,p b a.1 a.2))).card ≤ 13 := by
    obtain ⟨k,hk,hk'⟩ : ∃ k : Fin 3, k ≠ m b ∧ k ≠ n b := by
      exact (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) (m b) (n b)
    exact h1 x y z w (p b) (c ∘ e b) (c (e (!b) k)) (hX.comp hf) (hY.comp hf)
      (hZ.comp hf) (hW.comp hf) (hD.comp hf) (hc.comp (hej b)) (hTi b) (hT b)
      (cover b) (fun j => hc.ne (cross b j k)) (fun h => tailCommon b h k hk hk')
  have cellEq (b h d g i j) : (T b h i).1 = (T d g j).1 ↔ Q b h i = Q d g j := by
    rw [ht1,ht1]
    exact hU.eq_iff
  have swapped : P (e true 0) 0 = P (e false 0) 1 ∧
      P (e true 0) 1 = P (e false 0) 0 := by
    have ep := (zero _).mpr (hl 0)
    have eq := (one _).mpr (hl 0)
    have en := (small _ ((hblock (e true 0) 0).mpr (by decide))).resolve_left
      (fun e0 => hu 0 ((zero _).mp e0))
    have em := (small _ ((hblock (e true 0) 1).mpr (by decide))).resolve_right
      (fun e1 => hu 0 ((one _).mp e1))
    rw [en,em,ep,eq]
    exact ⟨rfl,rfl⟩
  let R := S (e false 0)
  let N := S (e true 0)
  -- The two pairs of head symbols before and after the swap are disjoint.
  have ds (i j : Fin 7) (hi : i.val < 2) (hj : j.val < 2) :
      R i ≠ N j := by
    intro he
    have eqn := (hXY (e false 0) i).trans ((congrArg (fun l => X l + Y l) he).trans
      (hXY (e true 0) j).symm)
    have hn : P (e false 0) 0 ≠ P (e false 0) 1 :=
      (P (e false 0)).injective.ne (by decide)
    rcases small i hi with rfl|rfl <;> rcases small j hj with rfl|rfl <;>
      simp only [swapped.1,swapped.2,add_left_cancel_iff,add_right_cancel_iff,hX.eq_iff,hY.eq_iff] at eqn
    · exact hn eqn
    · exact (by decide : (0 : Fin 7) ≠ 1) eqn
    · exact (by decide : (1 : Fin 7) ≠ 0) eqn
    · exact hn eqn.symm
  have src (i : Fin 7) (hi : i.val < 2) : ∃ j, Q true 0 j = R i := by
    obtain ⟨j,hj⟩ := N.surjective (R i)
    obtain ⟨k,rfl⟩ := hin j (fun hj' => ds _ _ hi hj' hj.symm)
    exact ⟨k,hj⟩
  obtain ⟨a,ha⟩ := src 0 (by decide)
  obtain ⟨d,hd⟩ := src 1 (by decide)
  obtain ⟨j,hj⟩ := R.surjective (N 0)
  obtain ⟨r',rfl⟩ := hin j (fun h => ds _ _ h (by decide) hj)
  have hr' : Q false 0 r' = N 0 := hj
  have nq : Injective (Q true 0) := N.injective.comp hf
  have ne : (0 : Fin 7) ≠ 1 := by decide
  -- A true tail loses the two true head symbols and gains the two false ones.
  have exchange (i) : (∃ j, T true 0 i = T false 0 j) ↔ i ≠ a ∧ i ≠ d := by
    constructor
    · rintro ⟨j,heq⟩
      have hm := (matchEq ..).mp heq
      constructor
      · rintro rfl
        have hfj : f j = 0 := R.injective (hm.symm.trans ha)
        exact hout j (by rw [hfj];decide)
      · rintro rfl
        have hfj : f j = 1 := R.injective (hm.symm.trans hd)
        exact hout j (by rw [hfj];decide)
    · rintro ⟨ha',hd'⟩
      obtain ⟨j,hj⟩ := R.surjective (Q true 0 i)
      have hh : ¬ j.val < 2 := by
        intro h
        rcases small j h with rfl|rfl
        · exact ha' (nq (hj.symm.trans ha.symm))
        · exact hd' (nq (hj.symm.trans hd.symm))
      obtain ⟨k,rfl⟩ := hin j hh
      exact ⟨k,(matchEq ..).mpr hj.symm⟩
  have hxy (b i) : X (S (e b 0) i) + Y (S (e b 0) i) = X i + Y (P (e b 0) i) := (hXY ..).symm
  refine h2 ⟨x,y,z,w,p,fun a => c (e a.1 a.2),hX.comp hf,hY.comp hf,hZ.comp hf,hW.comp hf,
    hD.comp hf,hc.comp he,hTi,hT,support,cover,m,n,a,d,r',
    fun h => ne (R.injective (ha.symm.trans ((congrArg (Q true 0) h).trans hd))),
    hmn,tailCommon,exchange,fun i j h => (matchEq ..).mpr ((cellEq ..).mp h),?_,?_,?_,?_⟩
  · intro j he'
    have heq : Q false 0 r' = Q true 0 j := ((cellEq ..).mp he'.symm).symm
    have hfj : f j = 0 := N.injective (heq.symm.trans hr')
    exact hout j (by rw [hfj];decide)
  · change c (e (!false) (m false)) - c (e (!true) (m true)) = (T true 0 a).1 - (T false 0 r').1
    rw [← (hmn' false 0).1, ← (hmn' true 0).1,ht1,ht1,ha,hr']
    change _ = X (S (e false 0) 0) + Y (S (e false 0) 0) - (X (S (e true 0) 0) + Y (S (e true 0) 0))
    rw [hxy,hxy]
    rw [swapped.1]
    abel
  · change c (e (!true) (n true)) - c (e (!false) (n false)) = (T true 0 a).1 - (T false 0 r').1
    rw [← (hmn' true 0).2, ← (hmn' false 0).2,ht1,ht1,ha,hr']
    change _ = X (S (e false 0) 0) + Y (S (e false 0) 0) - (X (S (e true 0) 0) + Y (S (e true 0) 0))
    rw [hxy,hxy]
    rw [swapped.1,swapped.2]
    abel
  · change c (e (!false) (n false)) - c (e (!true) (m true)) = (T true 0 d).2 - (T false 0 r').2
    rw [← (hmn' false 0).2, ← (hmn' true 0).1,ht2,ht2,hd,hr']
    change _ = Z (S (e false 0) 1) + W (S (e false 0) 1) - (Z (S (e true 0) 0) + W (S (e true 0) 0))
    rw [← hZW, ← hZW]
    rw [swapped.1]
    abel
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1

