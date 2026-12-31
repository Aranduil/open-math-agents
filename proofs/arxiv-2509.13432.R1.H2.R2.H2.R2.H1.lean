import OMAReductions.R_arxiv_2509_13432_R1_H2_R2_H2_R2
import Mathlib

open OMA.S_arxiv_2509_13432
open Finset

namespace OMA.P_arxiv_2509_13432_R1_H2_R2_H2_R2_H1

lemma extend_pins {A B : Type} (e : A ≃ B) (f : A → B) (s : Finset A)
    (hf : Set.InjOn f (↑s : Set A)) :
    ∃ g : A ≃ B, ∀ x ∈ s, g x = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨g, hg⟩ := ih (hf.mono (by simp))
    refine ⟨g.trans (Equiv.swap (g x) (f x)), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    · have hzx : z ≠ x := by
        intro h
        exact hx (h ▸ hz)
      have h1 : g z ≠ g x := fun h => hzx (g.injective h)
      have h2 : g z ≠ f x := by
        rw [hg z hz]
        exact fun h => hzx (hf (by simp [hz]) (by simp) h)
      simpa only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] using hg z hz

lemma assign_lifts {A B L D : Type} [Fintype A] [Fintype L] [DecidableEq B] [DecidableEq D]
    (S : A → B) (v : A → L) (q : L → D) (pins : Finset A)
    (hinj : Set.InjOn (fun r => (S r, v r)) (↑pins : Set A))
    (hc : ∀ s : B × D, Fintype.card {r : A // (S r, q (v r)) = s} =
      ((univ : Finset L).filter (fun a => q a = s.2)).card) :
    ∃ w : A → L, (∀ r, q (w r) = q (v r)) ∧ (∀ r ∈ pins, w r = v r) ∧
      Function.Bijective (fun r => (S r, w r)) := by
  classical
  let t : A → B × D := fun r => (S r, q (v r))
  have aux (s : B × D) : ∃ g : {r : A // t r = s} ≃ {l : L // q l = s.2},
      ∀ r, r.val ∈ pins → (g r).val = v r.val := by
    let f : {r : A // t r = s} → {l : L // q l = s.2} :=
      fun r => ⟨v r.val, congrArg Prod.snd r.property⟩
    let u := (univ : Finset {r : A // t r = s}).filter (fun r => r.val ∈ pins)
    have hi : Set.InjOn f (↑u : Set {r : A // t r = s}) := by
      intro r hr r' hr' heq
      apply Subtype.ext
      apply hinj (mem_filter.mp hr).2 (mem_filter.mp hr').2
      have hS : S r.val = S r'.val := congrArg (fun z : B × D => z.1) (r.property.trans r'.property.symm)
      have hV : v r.val = v r'.val := congrArg Subtype.val heq
      exact Prod.ext hS hV
    have hsize : Fintype.card {r : A // t r = s} = Fintype.card {l : L // q l = s.2} := by
      rw [Fintype.card_subtype (fun l : L => q l = s.2)]
      exact hc s
    obtain ⟨g, hg⟩ := extend_pins (Fintype.equivOfCardEq hsize) f u hi
    exact ⟨g, fun r hr => congrArg Subtype.val (hg r (mem_filter.mpr ⟨mem_univ _, hr⟩))⟩
  choose g hg using aux
  let w : A → L := fun r => (g (t r) ⟨r, rfl⟩).val
  have hw (r : A) : q (w r) = q (v r) := (g (t r) ⟨r, rfl⟩).property
  have hw' (s : B × D) (r : A) (hr : t r = s) : w r = (g s ⟨r, hr⟩).val := by
    subst s
    rfl
  refine ⟨w, hw, fun r hr => hg (t r) ⟨r, rfl⟩ hr, ?_, ?_⟩
  · intro r r' heq
    have hS : S r = S r' := congrArg Prod.fst heq
    have hW : w r = w r' := congrArg Prod.snd heq
    have ht : t r = t r' := Prod.ext hS (by change q (v r) = q (v r'); rw [← hw, ← hw, hW])
    rw [hw' (t r') r ht, hw' (t r') r' rfl] at hW
    exact congrArg Subtype.val ((g (t r')).injective (Subtype.ext hW))
  · rintro ⟨j, l⟩
    obtain ⟨r, hr⟩ := (g (j, q l)).surjective ⟨l, rfl⟩
    have hS : S r.val = j := congrArg (fun z : B × D => z.1) r.property
    have hW : w r.val = l := (hw' _ _ r.property).trans (congrArg Subtype.val hr)
    exact ⟨r.val, Prod.ext hS hW⟩

end OMA.P_arxiv_2509_13432_R1_H2_R2_H2_R2_H1

open OMA.P_arxiv_2509_13432_R1_H2_R2_H2_R2_H1 in
theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R2.H1 := by
  classical
  unfold OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R2.H1
  intro n F hf0 hf1 hf01 hc
  obtain ⟨y, m, L, D, g, h, a, b, c, d, hc⟩ := hc
  letI := g
  letI := h
  letI := a
  letI := b
  letI := c
  letI := d
  obtain ⟨hy, hD, e, q, R, S, v, p, hq, hk, hR, he, hcard, hdeck, hp0, hp1, hp2⟩ := hc
  let pins : Finset (Fin m) := univ.image p
  have hinj (i : Fin y) : Set.InjOn (fun r => (S r i, v r i)) (↑pins : Set (Fin m)) := by
    intro r hr t ht hrt
    let x := e.symm (1, i)
    have hx : e x = (1, i) := e.apply_symm_apply _
    have hS : S r i = S t i := congrArg Prod.fst hrt
    have hv : v r i = v t i := congrArg Prod.snd hrt
    have heq : R r x = R t x := by
      apply e.injective
      rw [he, he, hx]
      simp only [hS, hv]
    obtain ⟨j, _, rfl⟩ := mem_image.mp hr
    obtain ⟨k, _, rfl⟩ := mem_image.mp ht
    have hn01 : R (p 0) x ≠ R (p 1) x := by
      rw [hp0, hp1, Equiv.Perm.one_apply]
      exact (hf0 x).symm
    have hn02 : R (p 0) x ≠ R (p 2) x := by
      rw [hp0, hp2, Equiv.Perm.one_apply]
      exact (hf1 x).symm
    have hn12 : R (p 1) x ≠ R (p 2) x := by
      rw [hp1, hp2]
      exact hf01 x
    fin_cases j <;> fin_cases k <;>
      first | rfl | exact (hn01 heq).elim | exact (hn01 heq.symm).elim |
        exact (hn02 heq).elim | exact (hn02 heq.symm).elim |
        exact (hn12 heq).elim | exact (hn12 heq.symm).elim
  have hlift (i : Fin y) := assign_lifts (fun r => S r i) (fun r => v r i) q pins (hinj i) (hcard i)
  choose w hw hpin hbij using hlift
  have hcorr (r : Fin m) : ∃ T : Equiv.Perm (Fin n), T ∈ Subgroup.closure (Set.range F) ∧
      ∀ x, e (T x) = ((e x).1 * w (e x).2 r, S r (e x).2) := by
    let k : Fin y → L := fun i => w i r * (v r i)⁻¹
    have hker (i : Fin y) : q (k i) = 1 := by
      simp [k, hw i r]
    obtain ⟨A, hA, hAx⟩ := hdeck k hker
    refine ⟨R r * A, Subgroup.mul_mem _ (hR r) hA, ?_⟩
    intro x
    rw [Equiv.Perm.mul_apply, he, hAx]
    simp [k, mul_assoc]
  choose T hT hTx using hcorr
  have hTp (j : Fin 3) : T (p j) = R (p j) := by
    apply Equiv.ext
    intro x
    apply e.injective
    rw [hTx, he, hpin _ _ (show p j ∈ pins from mem_image.mpr ⟨j, mem_univ _, rfl⟩)]
  have hwords : ∀ A : Equiv.Perm (Fin n), A ∈ Subgroup.closure (Set.range F) →
      ∃ l : List (Fin 2), ∀ x, endpoint F l x = A x := by
    have happ (l t : List (Fin 2)) (x : Fin n) :
        endpoint F (l ++ t) x = endpoint F l (endpoint F t x) := by
      simp [endpoint, List.foldr_append]
    let P : Equiv.Perm (Fin n) → Prop := fun A =>
      ∃ l : List (Fin 2), ∀ x, endpoint F l x = A x
    have pone : P 1 := ⟨[], fun _ => rfl⟩
    have pmul (A B : Equiv.Perm (Fin n)) (ha : P A) (hb : P B) : P (A * B) := by
      obtain ⟨l, hl⟩ := ha
      obtain ⟨t, ht⟩ := hb
      refine ⟨l ++ t, fun x => ?_⟩
      rw [happ, ht, hl, Equiv.Perm.mul_apply]
    have ppow (A : Equiv.Perm (Fin n)) (ha : P A) (k : ℕ) : P (A ^ k) := by
      induction k with
      | zero => simpa using pone
      | succ k ih => rw [pow_succ]; exact pmul _ _ ih ha
    have pinv (A : Equiv.Perm (Fin n)) (ha : P A) : P A⁻¹ := by
      have hi : A ^ (orderOf A - 1) = A⁻¹ := by
        calc
          _ = A ^ (orderOf A - 1) * A * A⁻¹ := by simp [mul_assoc]
          _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos A), pow_orderOf_eq_one, one_mul]
      rw [← hi]
      exact ppow A ha _
    let G : Subgroup (Equiv.Perm (Fin n)) :=
      { carrier := {A | P A}
        one_mem' := pone
        mul_mem' := fun {A B} => pmul A B
        inv_mem' := fun {A} => pinv A }
    have hsub : Subgroup.closure (Set.range F) ≤ G := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨[i], fun _ => rfl⟩
    exact fun A hA => hsub hA
  have h01 : p 0 ≠ p 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (p.injective h)
  have h02 : p 0 ≠ p 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (p.injective h)
  have h12 : p 1 ≠ p 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (p.injective h)
  have hrep (r : Fin m) : ∃ l : List (Fin 2), (∀ x, endpoint F l x = T r x) ∧
      (r = p 0 → l = []) ∧ (r = p 1 → l = [0]) ∧ (r = p 2 → l = [1]) := by
    by_cases hr0 : r = p 0
    · subst r
      refine ⟨[], ?_, fun _ => rfl, fun h => (h01 h).elim, fun h => (h02 h).elim⟩
      intro x
      rw [hTp, hp0]
      rfl
    by_cases hr1 : r = p 1
    · subst r
      refine ⟨[0], ?_, fun h => (hr0 h).elim, fun _ => rfl, fun h => (h12 h).elim⟩
      intro x
      rw [hTp, hp1]
      rfl
    by_cases hr2 : r = p 2
    · subst r
      refine ⟨[1], ?_, fun h => (hr0 h).elim, fun h => (hr1 h).elim, fun _ => rfl⟩
      intro x
      rw [hTp, hp2]
      rfl
    obtain ⟨l, hl⟩ := hwords (T r) (hT r)
    exact ⟨l, hl, fun h => (hr0 h).elim, fun h => (hr1 h).elim, fun h => (hr2 h).elim⟩
  choose W hW hW0 hW1 hW2 using hrep
  refine ⟨univ.image W, mem_image.mpr ⟨p 0, mem_univ _, hW0 _ rfl⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mem_image.mpr ⟨p 1, mem_univ _, hW1 _ rfl⟩
    · exact mem_image.mpr ⟨p 2, mem_univ _, hW2 _ rfl⟩
  · intro x u
    have hiff (r : Fin m) : endpoint F (W r) x = u ↔
        (S r (e x).2, w (e x).2 r) = ((e u).2, (e x).1⁻¹ * (e u).1) := by
      rw [hW, ← e.injective.eq_iff, hTx]
      simp only [Prod.ext_iff, eq_inv_mul_iff_mul_eq, and_comm]
    obtain ⟨r, hr⟩ := (hbij (e x).2).surjective ((e u).2, (e x).1⁻¹ * (e u).1)
    refine ⟨W r, ⟨mem_image.mpr ⟨r, mem_univ _, rfl⟩, (hiff r).mpr hr⟩, ?_⟩
    rintro l ⟨hl, hlu⟩
    obtain ⟨t, _, rfl⟩ := mem_image.mp hl
    exact congrArg W ((hbij (e x).2).injective (((hiff t).mp hlu).trans hr.symm))