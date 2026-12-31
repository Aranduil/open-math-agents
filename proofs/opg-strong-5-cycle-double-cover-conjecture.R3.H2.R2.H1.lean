import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2
import Mathlib

-- Credit: reduction by @MonMothma1ABY, statement by @shc261392

-- Credit: @bigdegenenergy

/-!
Three even sets covering a bridgeless graph, one of them containing a prescribed circuit.

`d S` is the dimension of the space of binary vertex labels constant along every edge outside `S`
(the number of components after deletion of `S`). It is supermodular, so a Rado type shrinking
argument (`rado`) turns lists of colours into one colour per edge. The counting hypothesis
(`key`) holds when each cut that avoids `C` has at least three edges. Two-edge cuts are removed
first: one of the two edges is contracted (put in `Z`) and later copies the colour of the other.
-/

namespace OMA.P_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2_H1

open Finset
open OMA.S_opg_strong_5_cycle_double_cover_conjecture

section Lin

lemma dim_le {W ι : Type} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    [Fintype ι] (A B : Submodule (ZMod 2) W) (φ : W →ₗ[ZMod 2] (ι → ZMod 2))
    (h : ∀ p ∈ A, φ p = 0 → p ∈ B) :
    Module.finrank (ZMod 2) A ≤ Module.finrank (ZMod 2) B + Fintype.card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict A)
  have h2 : Module.finrank (ZMod 2) (LinearMap.range (φ.domRestrict A)) ≤ Fintype.card ι := by
    have := Submodule.finrank_le (LinearMap.range (φ.domRestrict A))
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker (φ.domRestrict A)) ≤
      Module.finrank (ZMod 2) B := by
    rw [← Submodule.finrank_map_subtype_eq A (LinearMap.ker (φ.domRestrict A))]
    apply Submodule.finrank_mono
    rintro p ⟨q, hq, rfl⟩
    exact h _ q.2 (by simpa using hq)
  omega

end Lin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Labels constant along every edge outside `S`. -/
def fr (l r : E → V) (S : Finset E) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {p | ∀ e ∉ S, p (l e) = p (r e)}
  add_mem' := by
    intro a b ha hb e he
    simp only [Pi.add_apply]
    rw [ha e he, hb e he]
  zero_mem' := by intro e _; rfl
  smul_mem' := by
    intro c x hx e he
    simp only [Pi.smul_apply]
    rw [hx e he]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma mem_fr {l r : E → V} {S : Finset E} {p : V → ZMod 2} :
    p ∈ fr l r S ↔ ∀ e ∉ S, p (l e) = p (r e) := Iff.rfl

noncomputable def d (l r : E → V) (S : Finset E) : ℕ := Module.finrank (ZMod 2) (fr l r S)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma fr_mono (l r : E → V) {S T : Finset E} (h : S ⊆ T) : fr l r S ≤ fr l r T :=
  fun _ hp e he => hp e (fun h' => he (h h'))

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma d_mono (l r : E → V) {S T : Finset E} (h : S ⊆ T) : d l r S ≤ d l r T :=
  Submodule.finrank_mono (fr_mono l r h)

omit [DecidableEq V] [Fintype E] in
lemma d_super (l r : E → V) (S T : Finset E) :
    d l r S + d l r T ≤ d l r (S ∪ T) + d l r (S ∩ T) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (fr l r S) (fr l r T)
  have h1 : fr l r S ⊓ fr l r T ≤ fr l r (S ∩ T) := by
    rintro p ⟨a, b⟩ e he
    by_cases hS : e ∈ S
    · exact b e (fun hT => he (mem_inter.2 ⟨hS, hT⟩))
    · exact a e hS
  have h2 : fr l r S ⊔ fr l r T ≤ fr l r (S ∪ T) :=
    sup_le (fr_mono l r subset_union_left) (fr_mono l r subset_union_right)
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  unfold d
  omega

/-- Difference of two labels. -/
def dif (v w : V) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun p := p v - p w
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' c p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [DecidableEq V] [Fintype E] in
lemma d_insert (l r : E → V) (e : E) (S : Finset E) : d l r (insert e S) ≤ d l r S + 1 := by
  have := dim_le (ι := Unit) (fr l r (insert e S)) (fr l r S)
    (LinearMap.pi (φ := fun _ : Unit => ZMod 2) fun _ => dif (l e) (r e)) (by
      intro p hp h0 e' he'
      by_cases h : e' = e
      · subst h
        have := congrFun h0 ()
        exact sub_eq_zero.1 this
      · exact hp e' (by simp [h, he']))
  simpa [d] using this

omit [DecidableEq V] [Fintype E] in
lemma d_union (l r : E → V) (S R : Finset E) : d l r (S ∪ R) ≤ d l r S + R.card := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert e R he ih =>
    rw [union_insert, card_insert_of_notMem he]
    have := d_insert l r e (S ∪ R)
    omega

omit [DecidableEq V] in
/-- Shrinking lists of colours to one colour per edge. -/
lemma rado (l r : E → V) (b : ℕ) : ∀ (n : ℕ) (g : E → Finset (Fin 3)), ∑ e, (g e).card = n →
    (∀ J : Finset E, ∑ i, d l r (J.filter fun e => i ∈ g e) ≤ b + ∑ e ∈ J, ((g e).card - 1)) →
    ∃ g' : E → Finset (Fin 3), (∀ e, g' e ⊆ g e) ∧ (∀ e, (g' e).card ≤ 1) ∧
      (∀ e, (g e).Nonempty → (g' e).Nonempty) ∧
      ∑ i, d l r (univ.filter fun e => i ∈ g' e) ≤ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hg
  by_cases hall : ∀ e, (g e).card ≤ 1
  · refine ⟨g, fun e => Subset.refl _, hall, fun e h => h, ?_⟩
    have h := hg univ
    rwa [sum_eq_zero (s := univ) (f := fun e => (g e).card - 1)
      (fun e _ => by have := hall e; omega), add_zero] at h
  push Not at hall
  obtain ⟨e, he⟩ := hall
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 he
  -- removing colour `z` at `e`
  have step : ∀ z ∈ g e, (∀ J : Finset E,
      ∑ i, d l r (J.filter fun e' => i ∈ Function.update g e ((g e).erase z) e') ≤
        b + ∑ e' ∈ J, ((Function.update g e ((g e).erase z) e').card - 1)) →
      ∃ g' : E → Finset (Fin 3), (∀ e, g' e ⊆ g e) ∧ (∀ e, (g' e).card ≤ 1) ∧
      (∀ e, (g e).Nonempty → (g' e).Nonempty) ∧
      ∑ i, d l r (univ.filter fun e => i ∈ g' e) ≤ b := by
    intro z hz hc
    have hlt : ∑ e', (Function.update g e ((g e).erase z) e').card < n := by
      rw [← hn]
      apply sum_lt_sum
      · intro e' _
        by_cases h : e' = e
        · subst h; simpa using card_le_card (erase_subset z (g e'))
        · simp [h]
      · exact ⟨e, mem_univ _, by simpa using card_erase_lt_of_mem hz⟩
    obtain ⟨g', h1, h2, h3, h4⟩ := ih _ hlt _ rfl hc
    refine ⟨g', ?_, h2, ?_, h4⟩
    · intro e'
      by_cases h : e' = e
      · subst h
        exact (h1 e').trans (by simpa using erase_subset z (g e'))
      · simpa [h] using h1 e'
    · intro e' hne
      apply h3
      by_cases h : e' = e
      · subst h
        rw [Function.update_self, ← card_pos, card_erase_of_mem hz]
        omega
      · simpa [h] using hne
  by_cases c1 : ∀ J : Finset E,
      ∑ i, d l r (J.filter fun e' => i ∈ Function.update g e ((g e).erase x) e') ≤
        b + ∑ e' ∈ J, ((Function.update g e ((g e).erase x) e').card - 1)
  · exact step x hx c1
  by_cases c2 : ∀ J : Finset E,
      ∑ i, d l r (J.filter fun e' => i ∈ Function.update g e ((g e).erase y) e') ≤
        b + ∑ e' ∈ J, ((Function.update g e ((g e).erase y) e').card - 1)
  · exact step y hy c2
  exfalso
  have viol : ∀ z ∈ g e, ∀ J : Finset E,
      ¬ (∑ i, d l r (J.filter fun e' => i ∈ Function.update g e ((g e).erase z) e') ≤
        b + ∑ e' ∈ J, ((Function.update g e ((g e).erase z) e').card - 1)) →
      e ∈ J ∧ b + ∑ e' ∈ J, ((g e').card - 1) ≤
        ∑ i, d l r (J.filter fun e' => i ∈ Function.update g e ((g e).erase z) e') := by
    intro z hz J hJ
    have heJ : e ∈ J := by
      by_contra heJ
      apply hJ
      have h := hg J
      have e1 : ∀ e' ∈ J, Function.update g e ((g e).erase z) e' = g e' := by
        intro e' he'
        have : e' ≠ e := fun h => heJ (h ▸ he')
        simp [this]
      rw [sum_congr rfl (fun e' he' => by rw [e1 e' he'] :
        ∀ e' ∈ J, (Function.update g e ((g e).erase z) e').card - 1 = (g e').card - 1)]
      have e2 : ∀ i, (J.filter fun e' => i ∈ Function.update g e ((g e).erase z) e') =
          J.filter fun e' => i ∈ g e' := by
        intro i
        exact filter_congr (fun e' he' => by rw [e1 e' he'])
      simpa only [e2] using h
    refine ⟨heJ, ?_⟩
    have s1 := add_sum_erase J (fun e' => (g e').card - 1) heJ
    have s2 := add_sum_erase J
      (fun e' => (Function.update g e ((g e).erase z) e').card - 1) heJ
    have s3 : ∑ e' ∈ J.erase e, ((Function.update g e ((g e).erase z) e').card - 1) =
        ∑ e' ∈ J.erase e, ((g e').card - 1) :=
      sum_congr rfl (fun e' he' => by simp [ne_of_mem_erase he'])
    simp only [Function.update_self, card_erase_of_mem hz] at s2
    omega
  push Not at c1 c2
  obtain ⟨J1, hJ1⟩ := c1
  obtain ⟨J2, hJ2⟩ := c2
  obtain ⟨m1, v1⟩ := viol x hx J1 (not_le.2 hJ1)
  obtain ⟨m2, v2⟩ := viol y hy J2 (not_le.2 hJ2)
  have hU := hg (J1 ∪ J2)
  have hI := hg ((J1 ∩ J2).erase e)
  have hc1 := sum_union_inter (s₁ := J1) (s₂ := J2) (f := fun e' => (g e').card - 1)
  have hc2 := add_sum_erase (J1 ∩ J2) (fun e' => (g e').card - 1) (mem_inter.2 ⟨m1, m2⟩)
  have hsup : ∑ i, d l r (J1.filter fun e' => i ∈ Function.update g e ((g e).erase x) e') +
      ∑ i, d l r (J2.filter fun e' => i ∈ Function.update g e ((g e).erase y) e') ≤
      ∑ i, d l r ((J1 ∪ J2).filter fun e' => i ∈ g e') +
      ∑ i, (d l r (((J1 ∩ J2).erase e).filter fun e' => i ∈ g e') +
        if i ∈ ((g e).erase x).erase y then 1 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    refine (d_super l r _ _).trans (add_le_add (d_mono l r ?_) ?_)
    · intro e' he'
      simp only [mem_union, mem_filter] at he' ⊢
      by_cases h : e' = e
      · subst h
        simp only [Function.update_self, mem_erase] at he'
        tauto
      · simp only [Function.update_of_ne h] at he'
        tauto
    · split_ifs with hi
      · refine (d_mono l r (T := insert e (((J1 ∩ J2).erase e).filter fun e' => i ∈ g e')) ?_).trans
          (d_insert l r _ _)
        intro e' he'
        by_cases h : e' = e
        · subst h; exact mem_insert_self _ _
        · simp only [mem_inter, mem_filter, Function.update_of_ne h] at he'
          simp only [mem_insert, mem_filter, mem_erase, mem_inter]
          tauto
      · apply d_mono
        intro e' he'
        by_cases h : e' = e
        · subst h
          simp only [mem_inter, mem_filter, Function.update_self, mem_erase] at he' hi
          tauto
        · simp only [mem_inter, mem_filter, Function.update_of_ne h] at he'
          simp only [mem_filter, mem_erase, mem_inter]
          tauto
  rw [sum_add_distrib (s := univ) (g := fun i => if i ∈ ((g e).erase x).erase y then 1 else 0),
    sum_boole, filter_mem_eq_inter, univ_inter,
    card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx] at hsup
  simp only [Nat.cast_id] at hsup hc1 hc2
  omega

omit [Fintype E] [DecidableEq E] in
lemma even_sum (ends : E → Sym2 V) (l r : E → V) (hlr : ∀ e, ends e = s(l e, r e))
    (hloop : ∀ e, ¬ (ends e).IsDiag) (C : Finset E) (hC : IsEven ends C) (p : V → ZMod 2) :
    ∑ e ∈ C, (p (l e) + p (r e)) = 0 := by
  have h1 : ∀ e, p (l e) + p (r e) = ∑ v, if v ∈ ends e then p v else 0 := by
    intro e
    have hne : l e ≠ r e := by
      intro h
      apply hloop e
      rw [hlr, h]
      exact Sym2.mk_isDiag_iff.2 rfl
    rw [← sum_filter]
    have : univ.filter (fun v => v ∈ ends e) = {l e, r e} := by
      ext v; simp [hlr]
    rw [this, sum_pair hne]
  simp_rw [h1]
  rw [sum_comm]
  apply sum_eq_zero
  intro v _
  rw [← sum_filter, sum_const, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 (hC v), zero_mul]

omit [DecidableEq E] in
lemma fr_sum (ends : E → Sym2 V) (l r : E → V) (hlr : ∀ e, ends e = s(l e, r e))
    (hloop : ∀ e, ¬ (ends e).IsDiag) (C : Finset E) (hC : IsEven ends C) (p : V → ZMod 2)
    (hp : p ∈ fr l r C) : ∑ e, (p (l e) + p (r e)) = 0 := by
  rw [← even_sum ends l r hlr hloop C hC p]
  symm
  apply sum_subset (subset_univ _)
  intro e _ he
  rw [hp e he]
  exact CharTwo.add_self_eq_zero _

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma circ_conn (ends : E → Sym2 V) (l r : E → V) (hlr : ∀ e, ends e = s(l e, r e))
    (C : Finset E) (hC : IsCircuit ends C) (p : V → ZMod 2)
    (hp : ∀ e ∈ C, p (l e) = p (r e)) (e : E) (he : e ∈ C) : ∀ f ∈ C, p (l f) = p (l e) := by
  have h := hC.2.2 (C.filter fun f => p (l f) = p (l e)) (filter_subset _ _)
    ⟨e, mem_filter.2 ⟨he, rfl⟩⟩ (by
      intro v
      have hv : ∀ f ∈ C, v ∈ ends f → p v = p (l f) := by
        intro f hf hvf
        rw [hlr, Sym2.mem_iff] at hvf
        rcases hvf with h | h
        · rw [h]
        · rw [h, hp f hf]
      by_cases hc : p v = p (l e)
      · have : (C.filter fun f => p (l f) = p (l e)).filter (fun f => v ∈ ends f) =
            C.filter fun f => v ∈ ends f := by
          ext f
          simp only [mem_filter]
          constructor
          · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
          · rintro ⟨a, b⟩; exact ⟨⟨a, by rw [← hv f a b, hc]⟩, b⟩
        rw [this]
        exact hC.2.1 v
      · have : (C.filter fun f => p (l f) = p (l e)).filter (fun f => v ∈ ends f) = ∅ := by
          ext f
          simp only [mem_filter, notMem_empty, iff_false]
          rintro ⟨⟨a, b⟩, c⟩
          exact hc (by rw [hv f a c, b])
        rw [this]
        simp)
  intro f hf
  rw [← h] at hf
  exact (mem_filter.1 hf).2

/-- The counting inequality. -/
lemma key (l r : E → V) (C K : Finset E) (x : V)
    (hx : ∀ p ∈ fr l r K, ∀ e ∈ C, p (l e) = p x ∧ p (r e) = p x)
    (hcut : ∀ p ∈ fr l r K, (univ.filter fun e => p (l e) ≠ p (r e)).Nonempty →
      3 ≤ (univ.filter fun e => p (l e) ≠ p (r e)).card) :
    d l r (C ∪ K) + 2 * d l r K ≤ d l r C + 2 * d l r ∅ + 2 * K.card := by
  classical
  let cl : V → Finset V := fun v => univ.filter fun w => ∀ p ∈ fr l r K, p v = p w
  have mcl : ∀ v w, w ∈ cl v ↔ ∀ p ∈ fr l r K, p v = p w := fun v w => by simp [cl]
  have self : ∀ v, v ∈ cl v := fun v => (mcl v v).2 fun _ _ => rfl
  have cleq : ∀ v w, w ∈ cl v → cl w = cl v := by
    intro v w h
    ext u
    rw [mcl, mcl]
    have h' := (mcl v w).1 h
    exact ⟨fun k p hp => (h' p hp).trans (k p hp), fun k p hp => (h' p hp).symm.trans (k p hp)⟩
  let ind : Finset V → V → ZMod 2 := fun P w => if w ∈ P then 1 else 0
  have ends_iff : ∀ e ∉ K, ∀ v, (l e ∈ cl v ↔ r e ∈ cl v) := by
    intro e he v
    rw [mcl, mcl]
    exact ⟨fun k p hp => (k p hp).trans (hp e he), fun k p hp => (k p hp).trans (hp e he).symm⟩
  have hind : ∀ v, ind (cl v) ∈ fr l r K := by
    intro v e he
    simp only [ind, ends_iff e he v]
  let δ : Finset V → Finset E := fun P => univ.filter fun e => ind P (l e) ≠ ind P (r e)
  have mδ : ∀ P e, e ∈ δ P ↔ ¬ (l e ∈ P ↔ r e ∈ P) := by
    intro P e
    simp only [δ, ind, mem_filter, mem_univ, true_and]
    by_cases h1 : l e ∈ P <;> by_cases h2 : r e ∈ P <;> simp [h1, h2]
  let PP : Finset (Finset V) := (univ.image cl).filter fun P => x ∉ P ∧ (δ P).Nonempty
  have mPP : ∀ v, cl v ∈ PP ↔ x ∉ cl v ∧ (δ (cl v)).Nonempty := by
    intro v
    simp only [PP, mem_filter, mem_image, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨v, rfl⟩, h⟩⟩
  have exrep : ∀ P : PP, ∃ v, cl v = P.1 := by
    intro P
    have := (mem_filter.1 P.2).1
    simpa using this
  choose rep hrep using exrep
  let φ : (V → ZMod 2) →ₗ[ZMod 2] (PP → ZMod 2) :=
    LinearMap.pi (φ := fun _ : PP => ZMod 2) fun P => dif (rep P) x
  have hφ : ∀ p, φ p = 0 → ∀ P : PP, p (rep P) = p x := by
    intro p h P
    have := congrFun h P
    exact sub_eq_zero.1 this
  let R : Finset E := K.filter fun e => ¬ (cl (l e) ∈ PP ∧ cl (r e) ∈ PP)
  -- labels are constant on parts
  have const1 : ∀ p ∈ fr l r K, φ p = 0 → ∀ v, cl v ∈ PP → p v = p x := by
    intro p hp h0 v hv
    rw [← hφ p h0 ⟨cl v, hv⟩]
    have h : v ∈ cl (rep ⟨cl v, hv⟩) := by rw [hrep]; exact self v
    exact ((mcl _ _).1 h p hp).symm
  have const2 : ∀ p ∈ fr l r (C ∪ K), φ p = 0 → ∀ v, cl v ∈ PP → p v = p x := by
    intro p hp h0 v hv
    rw [← hφ p h0 ⟨cl v, hv⟩]
    have h : v ∈ cl (rep ⟨cl v, hv⟩) := by rw [hrep]; exact self v
    have hr : rep ⟨cl v, hv⟩ ∈ cl v := by
      have := self (rep ⟨cl v, hv⟩)
      rwa [hrep] at this
    have hq : (fun w => if w ∈ cl v then p w else 0) ∈ fr l r K := by
      intro e he
      simp only
      by_cases hc : e ∈ C
      · have hxv := ((mPP v).1 hv).1
        have a1 : l e ∉ cl v := by
          intro ha
          apply hxv
          rw [mcl] at ha ⊢
          exact fun p hp => (ha p hp).trans (hx p hp e hc).1
        have a2 : r e ∉ cl v := fun ha => a1 ((ends_iff e he v).2 ha)
        simp [a1, a2]
      · have hpe : p (l e) = p (r e) := hp e (by simp [hc, he])
        simp only [ends_iff e he v, hpe]
    have := (mcl _ _).1 h _ hq
    simp only [hr, self v, if_true] at this
    exact this.symm
  have i1 : d l r K ≤ d l r ∅ + PP.card := by
    have := dim_le (fr l r K) (fr l r ∅) φ (by
      intro p hp h0 e _
      by_cases he : e ∈ K
      · by_cases hd : e ∈ δ (cl (l e)) ∨ e ∈ δ (cl (r e))
        · have aux : ∀ v, (δ (cl v)).Nonempty → p v = p x := by
            intro v hv
            by_cases hxv : x ∈ cl v
            · exact (mcl _ _).1 hxv p hp
            · exact const1 p hp h0 v ((mPP v).2 ⟨hxv, hv⟩)
          have hne : r e ∉ cl (l e) := by
            intro h
            have h2 := cleq _ _ h
            rw [h2, or_self, mδ] at hd
            exact hd ⟨fun _ => h, fun _ => self _⟩
          have hne' : l e ∉ cl (r e) := by
            intro h
            apply hne
            rw [cleq _ _ h]
            exact self _
          rw [aux (l e) ⟨e, (mδ _ _).2 (by simp [self, hne])⟩,
            aux (r e) ⟨e, (mδ _ _).2 (by simp [self, hne'])⟩]
        · push Not at hd
          have := hd.1
          rw [mδ, not_not] at this
          exact (mcl _ _).1 (this.1 (self _)) p hp
      · exact hp e he)
    simpa [d] using this
  have i2 : d l r (C ∪ K) ≤ d l r (C ∪ R) + PP.card := by
    have := dim_le (fr l r (C ∪ K)) (fr l r (C ∪ R)) φ (by
      intro p hp h0 e he
      rw [mem_union, not_or] at he
      by_cases hK : e ∈ K
      · have : cl (l e) ∈ PP ∧ cl (r e) ∈ PP := by
          by_contra hcon
          exact he.2 (mem_filter.2 ⟨hK, hcon⟩)
        rw [const2 p hp h0 _ this.1, const2 p hp h0 _ this.2]
      · exact hp e (by simp [he.1, hK]))
    simpa [d] using this
  have i3 := d_union l r C R
  have i4 : 3 * PP.card + R.card ≤ 2 * K.card := by
    have a1 : 3 * PP.card ≤ ∑ P ∈ PP, (δ P).card := by
      rw [mul_comm, ← smul_eq_mul]
      apply card_nsmul_le_sum
      intro P hP
      obtain ⟨v, hv⟩ : ∃ v, cl v = P := ⟨rep ⟨P, hP⟩, hrep ⟨P, hP⟩⟩
      subst hv
      exact hcut _ (hind v) ((mPP v).1 hP).2
    have a2 : ∀ P ∈ PP, δ P = K.filter fun e => e ∈ δ P := by
      intro P hP
      ext e
      simp only [mem_filter]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      by_contra he
      have := hrep ⟨P, hP⟩
      simp only at this
      rw [← this, mδ] at h
      exact h (ends_iff e he _)
    have a3 : ∑ P ∈ PP, (δ P).card = ∑ e ∈ K, (PP.filter fun P => e ∈ δ P).card := by
      rw [sum_congr rfl (fun P hP => congrArg card (a2 P hP))]
      simp only [card_filter]
      exact sum_comm
    have a4 : ∀ e ∈ K, (PP.filter fun P => e ∈ δ P).card +
        (if ¬ (cl (l e) ∈ PP ∧ cl (r e) ∈ PP) then 1 else 0) ≤ 2 := by
      intro e _
      have sub : ∀ P ∈ PP.filter (fun P => e ∈ δ P), P = cl (l e) ∨ P = cl (r e) := by
        intro P hP
        rw [mem_filter] at hP
        obtain ⟨hP, h⟩ := hP
        have hr := hrep ⟨P, hP⟩
        simp only at hr
        rw [mδ] at h
        by_cases h1 : l e ∈ P
        · left; rw [← hr] at h1 ⊢; exact (cleq _ _ h1).symm
        · right
          have h2 : r e ∈ P := by tauto
          rw [← hr] at h2 ⊢; exact (cleq _ _ h2).symm
      by_cases hc : ¬ (cl (l e) ∈ PP ∧ cl (r e) ∈ PP)
      · rw [if_pos hc]
        have : (PP.filter fun P => e ∈ δ P).card ≤ 1 := by
          rw [card_le_one]
          intro P hP Q hQ
          have mP := (mem_filter.1 hP).1
          have mQ := (mem_filter.1 hQ).1
          rcases sub P hP with h | h <;> rcases sub Q hQ with h' | h'
          · rw [h, h']
          · exact absurd ⟨h ▸ mP, h' ▸ mQ⟩ hc
          · exact absurd ⟨h' ▸ mQ, h ▸ mP⟩ hc
          · rw [h, h']
        omega
      · rw [if_neg hc]
        have : PP.filter (fun P => e ∈ δ P) ⊆ {cl (l e), cl (r e)} := by
          intro P hP
          simpa using sub P hP
        have := (card_le_card this).trans card_le_two
        omega
    have a5 := sum_le_sum a4
    rw [sum_add_distrib, ← a3, ← card_filter, sum_const, smul_eq_mul] at a5
    change _ + R.card ≤ _ at a5
    omega
  omega

lemma z2 : ∀ a b c e : ZMod 2, a ≠ b → c ≠ e → a + c = b + e := by decide
lemma z2' : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide

theorem colour (ends : E → Sym2 V) (l r : E → V) (hlr : ∀ e, ends e = s(l e, r e))
    (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (C : Finset E) (hC : IsCircuit ends C) :
    ∀ (n : ℕ) (Z : Finset E), Zᶜ.card = n → Disjoint Z C →
      ∃ col : E → Fin 3, (∀ e ∈ C, col e = 0) ∧
        ∀ i (p : V → ZMod 2), (∀ e, col e ≠ i → p (l e) = p (r e)) →
          (∀ e ∈ Z, p (l e) = p (r e)) → ∑ e, (p (l e) + p (r e)) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hn hZC
  by_cases h2 : ∃ e f, e ≠ f ∧ e ∉ Z ∧ f ∉ Z ∧ e ∉ C ∧
      ∃ q : V → ZMod 2, ∀ e', q (l e') ≠ q (r e') ↔ e' = e ∨ e' = f
  · obtain ⟨e, f, hef, heZ, hfZ, heC, q, hq⟩ := h2
    have hlt : (insert e Z)ᶜ.card < n := by
      rw [← hn]
      apply card_lt_card
      rw [compl_insert]
      exact erase_ssubset (mem_compl.2 heZ)
    obtain ⟨col, c1, c2⟩ := ih _ hlt (insert e Z) rfl (by
      rw [disjoint_insert_left]; exact ⟨heC, hZC⟩)
    refine ⟨Function.update col e (col f), ?_, ?_⟩
    · intro e' he'
      have : e' ≠ e := fun h => heC (h ▸ he')
      simp [this, c1 e' he']
    · intro i p hp hpZ
      by_cases hpe : p (l e) = p (r e)
      · apply c2 i p
        · intro e' he'
          by_cases h : e' = e
          · rw [h, hpe]
          · exact hp e' (by simpa [h] using he')
        · intro e' he'
          rcases mem_insert.1 he' with h | h
          · rw [h, hpe]
          · exact hpZ e' h
      · have hfi : col f = i := by
          by_contra h
          exact hpe (hp e (by simpa using h))
        have qc : ∀ e', e' ≠ e → e' ≠ f → q (l e') = q (r e') := by
          intro e' h h'
          by_contra hcon
          rcases (hq e').1 hcon with k | k
          · exact h k
          · exact h' k
        have h := c2 i (p + q) (by
          intro e' he'
          simp only [Pi.add_apply]
          have hf : e' ≠ f := fun h => he' (h ▸ hfi)
          by_cases h : e' = e
          · subst h
            exact z2 _ _ _ _ hpe ((hq e').2 (Or.inl rfl))
          · rw [hp e' (by simpa [h] using he'), qc e' h hf]) (by
          intro e' he'
          simp only [Pi.add_apply]
          by_cases h : e' = e
          · subst h
            exact z2 _ _ _ _ hpe ((hq e').2 (Or.inl rfl))
          · have hz : e' ∈ Z := (mem_insert.1 he').resolve_left h
            rw [hpZ e' hz, qc e' h (fun h => hfZ (h ▸ hz))])
        have hqs : ∑ e', (q (l e') + q (r e')) = 0 := by
          have : ∑ e' ∈ ({e, f} : Finset E), (q (l e') + q (r e')) =
              ∑ e', (q (l e') + q (r e')) := by
            apply sum_subset (subset_univ _)
            intro e' _ he'
            simp only [mem_insert, mem_singleton, not_or] at he'
            rw [qc e' he'.1 he'.2]
            exact CharTwo.add_self_eq_zero _
          rw [← this, sum_pair hef, z2' _ _ ((hq e).2 (Or.inl rfl)),
            z2' _ _ ((hq f).2 (Or.inr rfl))]
          decide
        have hs : ∑ e', ((p + q) (l e') + (p + q) (r e')) =
            ∑ e', (p (l e') + p (r e')) + ∑ e', (q (l e') + q (r e')) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro e' _
          simp only [Pi.add_apply]
          ring
        rw [hs, hqs, add_zero] at h
        exact h
  · have hkey : ∀ K : Finset E, (∀ e ∈ K, e ∉ Z ∧ e ∉ C) →
        d l r (C ∪ K) + 2 * d l r K ≤ d l r C + 2 * d l r ∅ + 2 * K.card := by
      intro K hK
      obtain ⟨e0, he0⟩ := hC.1
      apply key l r C K (l e0)
      · intro p hp e he
        have hpC : ∀ e ∈ C, p (l e) = p (r e) := fun e he => hp e (fun h => (hK e h).2 he)
        have := circ_conn ends l r hlr C hC p hpC e0 he0 e he
        exact ⟨this, by rw [← hpC e he, this]⟩
      · intro p hp hne
        have hsub : ∀ e, p (l e) ≠ p (r e) → e ∈ K := by
          intro e he
          by_contra h
          exact he (hp e h)
        have hpos := hne.card_pos
        have n1 : (univ.filter fun e => p (l e) ≠ p (r e)).card ≠ 1 := by
          intro h1
          obtain ⟨e, he⟩ := card_eq_one.1 h1
          have hm : ∀ e', p (l e') ≠ p (r e') ↔ e' = e := by
            intro e'
            have := congrArg (fun S => e' ∈ S) he
            simpa using this
          have path := hbr e (l e) (r e) (hlr e)
          have hall : ∀ w, Relation.ReflTransGen
              (fun a b => ∃ e', e' ≠ e ∧ ends e' = s(a, b)) (l e) w → p (l e) = p w := by
            intro w hw
            induction hw with
            | refl => rfl
            | tail _ hs ih' =>
              obtain ⟨e', hne', hs⟩ := hs
              have hc : p (l e') = p (r e') := by
                by_contra hcon
                exact hne' ((hm e').1 hcon)
              rw [hlr, Sym2.eq_iff] at hs
              rcases hs with ⟨a, b⟩ | ⟨a, b⟩
              · rw [ih', ← a, ← b, hc]
              · rw [ih', ← a, ← b, hc]
          exact (hm e).2 rfl (hall _ path)
        have n2 : (univ.filter fun e => p (l e) ≠ p (r e)).card ≠ 2 := by
          intro h1
          obtain ⟨e, f, hef, he⟩ := card_eq_two.1 h1
          have hm : ∀ e', p (l e') ≠ p (r e') ↔ e' = e ∨ e' = f := by
            intro e'
            have := congrArg (fun S => e' ∈ S) he
            simpa using this
          have ke := hK e (hsub e ((hm e).2 (Or.inl rfl)))
          have kf := hK f (hsub f ((hm f).2 (Or.inr rfl)))
          exact h2 ⟨e, f, hef, ke.1, kf.1, ke.2, p, hm⟩
        omega
    let g : E → Finset (Fin 3) := fun e => if e ∈ Z then ∅ else if e ∈ C then {0} else univ
    obtain ⟨g', g1, g2, g3, g4⟩ := rado l r (d l r C + 2 * d l r ∅) _ g rfl (by
      intro J
      let K : Finset E := J.filter fun e => e ∉ Z ∧ e ∉ C
      have hK := hkey K (fun e he => (mem_filter.1 he).2)
      have s1 : ∑ e ∈ J, ((g e).card - 1) = 2 * K.card := by
        rw [card_filter, mul_sum]
        apply sum_congr rfl
        intro e _
        by_cases h1 : e ∈ Z <;> by_cases h2 : e ∈ C <;> simp [g, h1, h2]
      have s2 : ∀ i, (J.filter fun e => i ∈ g e) ⊆ C ∪ K := by
        intro i e he
        rw [mem_filter] at he
        by_cases h1 : e ∈ Z
        · simp [g, h1] at he
        · by_cases h2 : e ∈ C
          · simp [h2]
          · simp [K, h1, h2, he.1]
      have s3 : ∀ i, i ≠ 0 → (J.filter fun e => i ∈ g e) ⊆ K := by
        intro i hi e he
        rw [mem_filter] at he
        by_cases h1 : e ∈ Z
        · simp [g, h1] at he
        · by_cases h2 : e ∈ C
          · simp [g, h1, h2, hi] at he
          · simp [K, h1, h2, he.1]
      rw [s1, Fin.sum_univ_three]
      have t0 := d_mono l r (s2 0)
      have t1 := d_mono l r (s3 1 (by decide))
      have t2 := d_mono l r (s3 2 (by decide))
      omega)
    have gne : ∀ e, e ∉ Z → (g' e).Nonempty := by
      intro e he
      apply g3
      by_cases h2 : e ∈ C <;> simp [g, he, h2]
    let S : Fin 3 → Finset E := fun i => univ.filter fun e => i ∈ g' e
    have CS : C ⊆ S 0 := by
      intro e he
      have hz : e ∉ Z := fun h => (disjoint_left.1 hZC h) he
      obtain ⟨c, hc⟩ := gne e hz
      have := g1 e hc
      simp only [g, hz, he, if_true, if_false, mem_singleton] at this
      subst this
      simp [S, hc]
    rw [Fin.sum_univ_three] at g4
    change d l r (S 0) + d l r (S 1) + d l r (S 2) ≤ _ at g4
    have t0 := d_mono l r CS
    have t1 := d_mono l r (empty_subset (S 1))
    have t2 := d_mono l r (empty_subset (S 2))
    have e0 : fr l r C = fr l r (S 0) :=
      Submodule.eq_of_le_of_finrank_le (fr_mono l r CS) (by change d l r _ ≤ d l r _; omega)
    have e1 : fr l r ∅ = fr l r (S 1) :=
      Submodule.eq_of_le_of_finrank_le (fr_mono l r (empty_subset _))
        (by change d l r _ ≤ d l r _; omega)
    have e2 : fr l r ∅ = fr l r (S 2) :=
      Submodule.eq_of_le_of_finrank_le (fr_mono l r (empty_subset _))
        (by change d l r _ ≤ d l r _; omega)
    have fin : ∀ i, ∀ p ∈ fr l r (S i), ∑ e, (p (l e) + p (r e)) = 0 := by
      have hE := fr_sum ends l r hlr hloop ∅ (by intro v; simp)
      intro i p hp
      fin_cases i
      · exact fr_sum ends l r hlr hloop C hC.2.1 p (e0 ▸ hp)
      · exact hE p (e1 ▸ hp)
      · exact hE p (e2 ▸ hp)
    refine ⟨fun e => if h : (g' e).Nonempty then h.choose else 0, ?_, ?_⟩
    · intro e he
      have hz : e ∉ Z := fun h => (disjoint_left.1 hZC h) he
      have hne := gne e hz
      simp only [hne, dif_pos]
      have := g1 e hne.choose_spec
      simpa only [g, hz, he, if_true, if_false, mem_singleton] using this
    · intro i p hp hpZ
      apply fin i p
      intro e he
      by_cases hz : e ∈ Z
      · exact hpZ e hz
      · apply hp
        have hne := gne e hz
        simp only [hne, dif_pos]
        intro h
        apply he
        simp only [S, mem_filter, mem_univ, true_and]
        rw [← h]
        exact hne.choose_spec

end OMA.P_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2_H1

theorem OMA.solution : OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2.H1 := by
  intro V E _ _ _ _ ends l r hlr hloop _ hbr C hC _
  obtain ⟨col, h1, h2⟩ :=
    OMA.P_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2_H1.colour
      ends l r hlr hloop hbr C hC _ ∅ rfl (Finset.disjoint_empty_left _)
  exact ⟨col, h1, fun i p hp => h2 i p hp (by simp)⟩
