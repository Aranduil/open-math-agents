import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1

-- Reduction de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2.R1.H2.R1 of step de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2.R1.H2
-- Credit: @inho6019-star

namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-! The two-track certificate of @PythonProgrammer77, following @Cameron-Lyons,
is recovered from two ordinary periodic words. One is an explicit permutation
of the alphabet. On a resonant prime order n dividing k it uses a transposed
n by (k/n) rectangle; no inverse of n modulo k is then required. The other
word runs through exactly the remaining windows and needs only one flat and
one paid contact, both measured from the same origin. -/
open Equiv Function
open scoped Fin.CommRing

/-- Arithmetic protected cycle: prefix counts of an explicit k-letter word,
with one extra unit reserved in the paid orientation. -/
def H1 : Prop :=
  ∀ (d k : ℕ) [NeZero k], 4 ≤ d → (d+1).Prime → 6 ≤ k →
    let v : Fin k → Fin k := fun t =>
      if (d+1) ∣ k then ((t.val % (d+1) * (k/(d+1)) + t.val/(d+1) : ℕ) : Fin k)
      else let c := ((List.range k).find? fun j => (d+1)*j % k == 1).getD 0
           (c : Fin k)*t + (2 - (c : Fin k)*(d : Fin k))
    let V (t : Fin k) (i : Fin (d+1)) := v (t + (i.val : Fin k))
    let base (a : Fin k) : ℤ := -(∑ i : Fin (d+1), if 0 < V 0 i ∧ V 0 i ≤ a then (1:ℤ) else 0)
    let A (a b : Fin k) : ℤ := if a < b then
      (if 2*(b.val-a.val) ≤ k then (d:ℤ)+1 else (d:ℤ)+2)
      else if b < a then (if 2*(a.val-b.val) ≤ k then 0 else -1) else 0
    let B (a : Fin k) : ℤ := if a = 0 then 0 else -1
    let c (s : ℕ) (a : Fin k) : ℤ := ∑ i ∈ Finset.range s, if v (i : Fin k) = a then 1 else 0
    let G (t a : Fin k) := base a + c t.val a - c t.val 0
    Injective V ∧ (∀ a, c k a = c k 0) ∧
      ∀ t a b, G t a - G t b + max 0 (B a - B b) ≤ A a b

/-- Complementary cyclic word: coverage, prefix counts and two local contacts.
The length is a positive multiple of k; the index is a cyclic index, so no
permutation, synchronization witness, phase function or flag is supplied. -/
def H2 : Prop :=
  ∀ (d k : ℕ) [NeZero k], 4 ≤ d → (d+1).Prime → 6 ≤ k →
    ∃ m : ℕ, ∃ w : Fin (k*(m+1)) → Fin k,
      let v : Fin k → Fin k := fun t =>
        if (d+1) ∣ k then ((t.val % (d+1) * (k/(d+1)) + t.val/(d+1) : ℕ) : Fin k)
        else let c := ((List.range k).find? fun j => (d+1)*j % k == 1).getD 0
             (c : Fin k)*t + (2 - (c : Fin k)*(d : Fin k))
      let V (t : Fin k) (i : Fin (d+1)) := v (t + (i.val : Fin k))
      let base (a : Fin k) : ℤ := -(∑ i : Fin (d+1), if 0 < V 0 i ∧ V 0 i ≤ a then (1:ℤ) else 0)
      let A (a b : Fin k) : ℤ := if a < b then
        (if 2*(b.val-a.val) ≤ k then (d:ℤ)+1 else (d:ℤ)+2)
        else if b < a then (if 2*(a.val-b.val) ≤ k then 0 else -1) else 0
      let B (a : Fin k) : ℤ := if a = 0 then 0 else -1
      let W (t : Fin (k*(m+1))) (i : Fin (d+1)) := w (t + (i.val : Fin (k*(m+1))))
      let c (s : ℕ) (a : Fin k) : ℤ := ∑ i ∈ Finset.range s, if w (i : Fin (k*(m+1))) = a then 1 else 0
      let F (t : Fin (k*(m+1))) (a : Fin k) := base a + c t.val a - c t.val 0
      Injective W ∧
      (∀ x, (∃ t, W t = x) ↔ ¬ ∃ s, V s = x) ∧
      (∀ a, c (k*(m+1)) a = c (k*(m+1)) 0) ∧
      (∀ t a b, F t a - F t b ≤ A a b) ∧
      (fun i : Fin d => W 0 i.castSucc) = (fun i : Fin d => V 0 i.castSucc) ∧
      ∃ j : Fin (k*(m+1)), (j.val : Fin k) = 1 ∧
        (fun i : Fin d => W j i.castSucc) = (fun i : Fin d => V 0 i.castSucc) ∧
        ∀ a, c j.val a - c j.val 0 = B a

theorem main : H1 → H2 →
    OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  classical
  let X (d k : ℕ) := Fin (d+1) → Fin k


  let seed (d k : ℕ) [NeZero k] (t : Fin k) : Fin k :=
    if (d+1) ∣ k then
      ((t.val % (d+1) * (k/(d+1)) + t.val/(d+1) : ℕ) : Fin k)
    else
      let c := ((List.range k).find? fun j => (d+1)*j % k == 1).getD 0
      (c : Fin k) * t + (2 - (c : Fin k) * (d : Fin k))

  let win {L k : ℕ} [NeZero L] (d : ℕ) (w : Fin L → Fin k)
      (t : Fin L) : X d k := fun i => w (t + (i.val : Fin L))

  let hd {d k : ℕ} (x : X d k) : Fin d → Fin k := fun i => x i.castSucc


  let freq {L k : ℕ} [NeZero L] (w : Fin L → Fin k) (s : ℕ) (a : Fin k) : ℤ :=
    ∑ i ∈ Finset.range s, if w (i : Fin L) = a then 1 else 0

  let init (d k : ℕ) [NeZero k] (a : Fin k) : ℤ :=
    -(∑ i : Fin (d+1), if 0 < win d (seed d k) 0 i ∧ win d (seed d k) 0 i ≤ a
                          then (1 : ℤ) else 0)

  let ht {L k : ℕ} [NeZero L] [NeZero k] (h : Fin k → ℤ)
      (w : Fin L → Fin k) (s : Fin L) (a : Fin k) : ℤ :=
    h a + freq w s.val a - freq w s.val 0

  let cap {k : ℕ} (d : ℕ) (a b : Fin k) : ℤ :=
    if a < b then
      if 2*(b.val-a.val) ≤ k then (d:ℤ)+1 else (d:ℤ)+2
    else if b < a then
      if 2*(a.val-b.val) ≤ k then 0 else -1
    else 0

  let paid {k : ℕ} [NeZero k] (a : Fin k) : ℤ := if a = 0 then 0 else -1

  have cap_width {k : ℕ} (d : ℕ) (a b : Fin k) :
      cap d a b + cap d b a ≤ (d:ℤ)+1 := by
    rcases lt_trichotomy a b with hab | hab | hab
    · simp only [cap, if_pos hab, if_neg (not_lt.mpr hab.le)]
      split <;> omega
    · subst b
      simp [cap]
      omega
    · simp only [cap, if_pos hab, if_neg (not_lt.mpr hab.le)]
      split <;> omega

  have slide {L k : ℕ} [NeZero L] {d : ℕ} (w : Fin L → Fin k)
      (t : Fin L) (i : Fin d) : win d w (t+1) i.castSucc = win d w t i.succ := by
    simp [win, add_assoc, add_comm (1 : Fin L)]

  have freq_succ {L k : ℕ} [NeZero L] (w : Fin L → Fin k)
      (s : ℕ) (a : Fin k) :
      freq w (s+1) a = freq w s a + (if w (s : Fin L) = a then 1 else 0) := by
    simp only [freq, Finset.sum_range_succ]

  have ht_step {L k : ℕ} [NeZero L] [NeZero k] (h : Fin k → ℤ)
      (w : Fin L → Fin k) (bal : ∀ a, freq w L a = freq w L 0)
      (s : Fin L) (a b : Fin k) :
      ht h w (s+1) a - ht h w (s+1) b = ht h w s a - ht h w s b +
        (if w s = a then 1 else 0) - (if w s = b then 1 else 0) := by
    have val : (s+1).val = (s.val+1) % L := by
      rw [show s+1 = ((s.val+1:ℕ):Fin L) by simp]
      rfl
    by_cases hi : s.val+1 < L
    · simp only [ht, val, Nat.mod_eq_of_lt hi, freq_succ, Fin.cast_val_eq_self]
      omega
    · have e : s.val+1 = L := by have := s.isLt; omega
      have ha := freq_succ w s.val a
      have hb := freq_succ w s.val b
      rw [e, bal a] at ha
      rw [e, bal b] at hb
      simp only [Fin.cast_val_eq_self] at ha hb
      simp only [ht, val, e, Nat.mod_self, show ∀ z, freq w 0 z = 0 from fun z => by simp [freq]]
      omega

  let ph {k m : ℕ} [NeZero k] (j : Fin (k*(m+1))) : Fin k := (j.val : Fin k)

  have ph_nat {k m : ℕ} [NeZero k] (j : Fin (k*(m+1))) (t : ℕ) :
      ph (j+(t:Fin (k*(m+1)))) = ph j + (t:Fin k) := by
    have hdvd : k ∣ k*(m+1) := dvd_mul_right k _
    change (((j + (t:Fin (k*(m+1)))).val : ℕ):Fin k) = (j.val:Fin k) + (t:Fin k)
    rw [show j+(t:Fin (k*(m+1)))=((j.val+t:ℕ):Fin (k*(m+1))) by simp]
    apply Fin.ext
    change ((j.val+t)%(k*(m+1)))%k = _
    rw [Nat.mod_mod_of_dvd _ hdvd]
    simp [Fin.val_add, Nat.add_mod]

  have ph_zero {k m : ℕ} [NeZero k] : ph (0:Fin (k*(m+1))) = 0 := by simp [ph]

  intro h₁ h₂ d k _ hd hp hk
  obtain ⟨vi, vb, vc⟩ := h₁ d k hd hp hk
  obtain ⟨m,w,wi,cover,wb,wc,flat,j,jp,jh,jhgt⟩ := h₂ d k hd hp hk
  let L := k*(m+1)
  let v := seed d k
  let V := win d v
  let W := win d w
  let G := ht (init d k) v
  let F := ht (init d k) w
  let Code := Sum (Fin k) (Fin L)
  let lab : Code → X d k := Sum.elim V W
  have bi : Bijective lab := by
    constructor
    · intro u z e
      cases u with
      | inl a =>
        cases z with
        | inl b => exact congrArg Sum.inl (vi e)
        | inr b => exact False.elim (((cover _).mp ⟨b,rfl⟩) ⟨a,e⟩)
      | inr a =>
        cases z with
        | inl b => exact False.elim (((cover _).mp ⟨a,rfl⟩) ⟨b,e.symm⟩)
        | inr b => exact congrArg Sum.inr (wi e)
    · intro x
      by_cases g : ∃ t, V t = x
      · obtain ⟨t,ht⟩ := g
        exact ⟨.inl t,ht⟩
      · obtain ⟨t,ht⟩ := (cover x).mpr g
        exact ⟨.inr t,ht⟩
  let E : Code ≃ X d k := Equiv.ofBijective lab bi
  let P : Perm Code := Equiv.sumCongr (Equiv.addRight (1:Fin k)) (Equiv.addRight (1:Fin L))
  let T : Perm (X d k) := E.symm.trans (P.trans E)
  let H : X d k → Fin k → ℤ := fun x => Sum.elim G F (E.symm x)
  let D : X d k → Prop := fun x => Sum.elim (fun _ => True) (fun _ => False) (E.symm x)
  let phase : X d k → Fin k := fun x => Sum.elim id ph (E.symm x)
  have el (a : Fin k) : E (.inl a) = V a := rfl
  have er (b : Fin L) : E (.inr b) = W b := rfl
  have tl (a : Fin k) : T (E (.inl a)) = E (.inl (a+1)) := by simp [T,P]; rfl
  have tr (b : Fin L) : T (E (.inr b)) = E (.inr (b+1)) := by simp [T,P]; rfl
  have lpow (t : ℕ) (a : Fin k) : (T^t) (E (.inl a)) = E (.inl (a+t)) := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Perm.mul_apply, ih, tl]; simp [add_assoc]
  have rpow (t : ℕ) (b : Fin L) : (T^t) (E (.inr b)) = E (.inr (b+t)) := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Perm.mul_apply, ih, tr]; simp [add_assoc]
  have hsL (a : Fin k) : H (E (.inl a)) = G a := by simp [H]
  have hsR (b : Fin L) : H (E (.inr b)) = F b := by simp [H]
  have psL (a : Fin k) : phase (E (.inl a)) = a := by simp [phase]
  have psR (b : Fin L) : phase (E (.inr b)) = ph b := by simp [phase]
  have dL (a : Fin k) : D (E (.inl a)) := by simp [D]
  have dR (b : Fin L) : ¬ D (E (.inr b)) := by simp [D]
  have goL (x) (hx : D x) : ∃ a : Fin k, x = E (.inl a) := by
    obtain ⟨(a|b),rfl⟩ := E.surjective x
    · exact ⟨a,rfl⟩
    · exact (dR b hx).elim
  have goR (x) (hx : ¬ D x) : ∃ b : Fin L, x = E (.inr b) := by
    obtain ⟨(a|b),rfl⟩ := E.surjective x
    · exact (hx (dL a)).elim
    · exact ⟨b,rfl⟩
  refine ⟨T,H,cap d,paid,D,phase,fun _ _ => True,?_,?_,cap_width d,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x i
    obtain ⟨(a|b),rfl⟩ := E.surjective x
    · rw [tl,el,el]; exact slide v a i
    · rw [tr,er,er]; exact slide w b i
  · intro x a b
    obtain ⟨(s|t),rfl⟩ := E.surjective x
    · rw [tl,hsL,hsL,el]; simpa [V,win] using ht_step (init d k) v vb s a b
    · rw [tr,hsR,hsR,er]; simpa [W,win] using ht_step (init d k) w wb t a b
  · intro x a b
    obtain ⟨(s|t),rfl⟩ := E.surjective x
    · rw [hsL]; have h := vc s a b; change G s a-G s b+max 0 (paid a-paid b) ≤ cap d a b at h; omega
    · rw [hsR]; exact wc t a b
  · intro x y dx dy _ a b
    obtain ⟨s,rfl⟩ := goL x dx
    obtain ⟨t,rfl⟩ := goL y dy
    rw [hsL,hsL]
    have h := vc s a b; have g := vc t a b
    change G s a-G s b+max 0 (paid a-paid b) ≤ cap d a b at h
    change G t a-G t b+max 0 (paid a-paid b) ≤ cap d a b at g
    omega
  · intro x
    obtain ⟨(a|b),rfl⟩ := E.surjective x
    · rw [tl,psL,psL]
    · rw [tr,psR,psR]; exact ph_nat b 1
  · intro x
    obtain ⟨(a|b),rfl⟩ := E.surjective x
    · rw [tl]; simp [dL]
    · rw [tr]; simp [dR]
  · exact fun _ _ => Iff.rfl
  · exact fun a b => ⟨E (.inl a),E (.inl b),dL a,dL b,psL a,psL b,trivial⟩
  · intro a
    refine ⟨E (.inr ((0:Fin L)+(a.val:Fin L))),dR _,?_⟩
    rw [psR,ph_nat,ph_zero]; simp
  · intro x y dx dy ep
    obtain ⟨a,rfl⟩ := goL x dx
    obtain ⟨b,rfl⟩ := goR y dy
    rw [psL,psR] at ep
    let t := (-b).val
    have br : b + (t:Fin L) = 0 := by simpa only [t, Fin.cast_val_eq_self] using add_neg_cancel b
    have ar : a + (t:Fin k) = 0 := by rw [ep,← ph_nat,br,ph_zero]
    refine ⟨t,?_,?_⟩
    · rw [lpow,rpow,ar,br,el,er]; exact flat.symm
    · rw [lpow,rpow,ar,br,hsL,hsR]; funext s; simp [G,F,ht,freq]
  · intro x dx
    obtain ⟨a,rfl⟩ := goL x dx
    let t := (-a).val
    let b : Fin L := j-(t:Fin L)
    have br : b+(t:Fin L)=j := sub_add_cancel _ _
    have ar : a+(t:Fin k)=0 := by simp [t]
    refine ⟨E (.inr b),dR b,?_,t,?_,?_⟩
    · rw [psL,psR]
      have h := ph_nat b t
      rw [br,show ph j=1 from jp] at h
      apply add_right_cancel (b := (t:Fin k))
      rw [← h,add_right_comm,ar,zero_add]
    · rw [lpow,rpow,ar,br,el,er]; exact jh.symm
    · intro s
      rw [lpow,rpow,ar,br,hsL,hsR]
      have h := jhgt s
      change freq w j.val s - freq w j.val 0 = paid s at h
      change ht (init d k) v 0 s + paid s = ht (init d k) w j s
      simp only [ht, Fin.val_zero, show ∀ a, freq v 0 a = 0 from fun a => by simp [freq]]
      omega

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
