import OMAStatements.S_mo_432133_c2

-- Reduction mo-432133-c2.R1 of Diameter of Cayley graphs whose generators intersect all large cosets
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_432133_c2_R1

open Finset Module Submodule OMA.S_mo_432133_c2
open scoped Pointwise

/- This uses the geodesic cube and quotient ideas of @skyflyingdragonflash
   (notes 3304307, 3305744 and 3306820), and the affine cuts in the
   dictionary argument of @TheWaler (3400062). The new step is to use any
   slow growing subset of a ball and multiply relative volumes in quotients. -/

/-- A covering question for sets with hereditary growth. It suffices to
cover a single affine slice by a bounded number of exceptional subspaces.
One can use the growth assumption repeatedly. If Y lies in sA, contains
zero and has size at least 2^(k^j s), then k^j Y has size at least
|Y|^(2^j). In particular the same restriction applies within every span. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ t N : ℕ, ∀ n : ℕ, N < n →
    ∀ A : Finset (Fin n → ZMod 2), 0 ∈ A →
    (∀ s : ℕ, 0 < s → ∀ Y : Finset (Fin n → ZMod 2),
      0 ∈ Y → Y ⊆ s • A → 2^(k*s) ≤ Y.card → Y.card^2 < (k • Y).card) →
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), n - Module.finrank (ZMod 2) U ≤ t ∧
      ∃ (v : Fin n → ZMod 2) (D : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))),
        D.card ≤ t ∧ (∀ W ∈ D, Module.finrank (ZMod 2) W + 2*t ≤ n) ∧
        ∀ a ∈ A, a - v ∈ U → ∃ W ∈ D, a ∈ W

/-- A weak inverse statement. On paper this follows from Gowers, Green,
Manners and Tao, On a conjecture of Marton, arXiv:2311.05762, Theorem 1.2.
Take q = 13(p+1). Their cover of X by cosets of a subgroup of size at most
|X| uses at most |X|^(1/(p+1)) cosets, since 2 ≤ |X|^(1/q). Translate
the largest intersection by one of its elements to obtain T. -/
def H2 : Prop :=
  ∀ p : ℕ, 0 < p → ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, ∀ X : Finset (Fin n → ZMod 2),
    2^q ≤ X.card → (X + X).card ^ q ≤ X.card ^ (q + 1) →
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2),
      X.card ≤ 2^(2 * Module.finrank (ZMod 2) U) ∧
      ∃ T : Finset (Fin n → ZMod 2), T ⊆ X + X ∧ (∀ x ∈ T, x ∈ U) ∧
        2^(p * Module.finrank (ZMod 2) U) ≤ T.card ^ (p + 1)


variable {n t k s p q : ℕ} {A B Y : Finset (Fin n → ZMod 2)}

lemma add_twice (s : ℕ) (A : Finset (Fin n → ZMod 2)) : (2*s) • A = s • A + s • A := by
  rw [two_mul, add_nsmul]

/-- Detect a doubling with small relative growth by telescoping q inequalities. -/
lemma slow (hY : (0 : Fin n → ZMod 2) ∈ Y) (hq : 0 < q) (hk : 2^q ≤ k)
    (hc : (k • Y).card ≤ Y.card^2) :
    ∃ i < q, ((2^i : ℕ) • Y + (2^i : ℕ) • Y).card ^ q ≤
      ((2^i : ℕ) • Y).card ^ (q+1) := by
  by_contra! hh
  have hm (i : ℕ) : Y.card ≤ ((2^i : ℕ) • Y).card := by
    have h := nsmul_subset_nsmul (Subset.refl Y) hY (show 1 ≤ 2^i from (show 0 < (2:ℕ)^i by positivity))
    rw [one_nsmul] at h
    exact card_le_card h
  have ht (i : ℕ) (hi : i < q) :
      Y.card ^ (q+i+1) < ((2^(i+1) : ℕ) • Y).card ^ q := by
    induction i with
    | zero =>
      simpa [two_smul] using hh 0 hi
    | succ i ih =>
      rw [show q+(i+1)+1 = (q+i+1)+1 by omega, pow_succ]
      apply lt_of_le_of_lt (Nat.mul_le_mul (ih (by omega)).le (hm _))
      rw [← pow_succ, pow_succ 2 (i+1), mul_comm _ 2, add_twice]
      exact hh (i+1) hi
  have he := ht (q-1) (by omega)
  rw [show q+(q-1)+1 = 2*q by omega, Nat.sub_add_cancel hq, pow_mul] at he
  have hu := (card_le_card (nsmul_subset_nsmul (Subset.refl Y) hY hk)).trans hc
  exact he.not_ge (Nat.pow_le_pow_left hu q)

lemma cut (L W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : finrank (ZMod 2) W < finrank (ZMod 2) L) (v : Fin n → ZMod 2) :
    ∃ (P : Submodule (ZMod 2) (Fin n → ZMod 2)) (w : Fin n → ZMod 2),
      finrank (ZMod 2) L ≤ finrank (ZMod 2) P + 1 ∧
      ∀ x, x - w ∈ P → x - v ∈ L ∧ x ∉ W := by
  have hn : ¬ L ≤ W := fun le => h.not_ge (Submodule.finrank_mono le)
  obtain ⟨x,hx,hxw⟩ := Set.not_subset.mp hn
  obtain ⟨f,hfx,hf⟩ := Submodule.exists_le_ker_of_notMem (show x ∉ W from hxw)
  have hm : finrank (ZMod 2) L ≤ finrank (ZMod 2) (L ⊓ f.ker : Submodule (ZMod 2) (Fin n → ZMod 2)) + 1 := by
    have h₁ := L.finrank_sup_add_finrank_inf_eq f.ker
    have h₂ := f.finrank_range_add_finrank_ker
    have h₃ := (L ⊔ f.ker : Submodule (ZMod 2) (Fin n → ZMod 2)).finrank_le
    have h₄ := f.range.finrank_le
    rw [Module.finrank_self] at h₄
    omega
  have hw : ∃ w, w - v ∈ L ∧ f w ≠ 0 := by
    by_cases hv : f v = 0
    · exact ⟨x+v, by simpa, by simpa [hv] using hfx⟩
    · exact ⟨v, by simp, hv⟩
  obtain ⟨w,hw,hnw⟩ := hw
  refine ⟨L ⊓ f.ker, w, hm, ?_⟩
  intro z hz
  obtain ⟨hl,hz'⟩ := mem_inf.mp hz
  refine ⟨by simpa using L.add_mem hl hw, fun hzw => hnw ?_⟩
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hz'
  exact hz'.symm.trans (LinearMap.mem_ker.mp (hf hzw))

/-- One consistent affine constraint removes a low rank exceptional subspace. -/
lemma prune (D : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2)
    (hD : ∀ W ∈ D, finrank (ZMod 2) W + D.card ≤ finrank (ZMod 2) L) :
    ∃ (P : Submodule (ZMod 2) (Fin n → ZMod 2)) (w : Fin n → ZMod 2),
      finrank (ZMod 2) L ≤ finrank (ZMod 2) P + D.card ∧
      ∀ x, x - w ∈ P → x - v ∈ L ∧ ∀ W ∈ D, x ∉ W := by
  classical
  induction D using Finset.induction_on generalizing L v with
  | empty => exact ⟨L,v,by simp,by simp⟩
  | @insert W D hW ih =>
    rw [card_insert_of_notMem hW] at hD ⊢
    obtain ⟨P,w,hp,he⟩ := cut L W (by have := hD W (mem_insert_self W D); omega) v
    obtain ⟨Q,z,hq,hz⟩ := ih P w (by
      intro B hb
      have := hD B (mem_insert_of_mem hb)
      omega)
    refine ⟨Q,z,by omega,?_⟩
    intro a ha
    obtain ⟨hap,hav⟩ := hz a ha
    have hg := he a hap
    refine ⟨hg.1,?_⟩
    intro B hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hg.2
    exact hav B hb

/-- Find many points in a subspace without requiring the whole subspace. -/
lemma layer (h₁ : H1) (h₂ : H2) (hp : 0 < p) :
    ∃ t : ℕ, ∀ n : ℕ, t < n → ∀ A : Finset (Fin n → ZMod 2), 0 ∈ A → IsBlocking n t A →
      ∃ (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : ℕ) (T : Finset (Fin n → ZMod 2)), 0 < finrank (ZMod 2) U ∧
        p*r ≤ finrank (ZMod 2) U ∧ T ⊆ r • A ∧ (∀ x ∈ T, x ∈ U) ∧
        2^(p * finrank (ZMod 2) U) ≤ T.card ^ (p + 1) := by
  obtain ⟨q,hq,hq'⟩ := h₂ p hp
  let k := q + 2*p*2^q
  obtain ⟨b,N,hb⟩ := h₁ k (by unfold k; positivity)
  refine ⟨2*b + N, ?_⟩
  intro n hn A h0 hA
  have he : ¬(∀ s : ℕ, 0 < s → ∀ Y : Finset (Fin n → ZMod 2), 0 ∈ Y → Y ⊆ s • A →
      2^(k*s) ≤ Y.card → Y.card^2 < (k • Y).card) := by
    intro hh
    obtain ⟨U,hu,v,D,hD,hd,hv⟩ := hb n (by omega) A h0 hh
    obtain ⟨P,w,hp',hw⟩ := prune D U v (by
      intro W hW
      have := hd W hW
      omega)
    have hc : n - finrank (ZMod 2) P ≤ 2*b + N := by omega
    obtain ⟨x,hx,hxp⟩ := hA P hc w
    obtain ⟨hxu,hxw⟩ := hw x hxp
    obtain ⟨W,hW,he⟩ := hv x hx hxu
    exact hxw W hW he
  push Not at he
  obtain ⟨s,hs,Y,hy,hsub,hc,hd⟩ := he
  have hk : 2^q ≤ k :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*p by omega)).trans (Nat.le_add_left _ _)
  obtain ⟨i,hi,hi'⟩ := slow hy hq hk hd
  let X := (2^i : ℕ) • Y
  have hx : Y ⊆ X := by
    simpa only [one_nsmul] using nsmul_subset_nsmul (Subset.refl Y) hy
      (show 1 ≤ (2:ℕ)^i from (by change 0 < (2:ℕ)^i; positivity))
  have hx' := hc.trans (card_le_card hx)
  have hk' : q ≤ k*s := (Nat.le_add_right q _).trans (Nat.le_mul_of_pos_right k hs)
  obtain ⟨U,hu,T,ht,htu,hc'⟩ := hq' n X
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans hx') hi'
  have hd' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hx'.trans hu)
  change k*s ≤ 2 * finrank (ZMod 2) U at hd'
  refine ⟨U, (2*2^i)*s, T, ?_, ?_, ?_, htu, hc'⟩
  · have hl : q ≤ 2 * finrank (ZMod 2) U := hk'.trans hd'
    exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le hq hl)
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ q by omega)
    rw [pow_succ, mul_comm _ 2] at hpow
    have hb' : 2 * (p * (2 * 2^i * s)) ≤ k * s := by
      rw [show 2 * (p * (2 * 2^i * s)) = (2*p*(2*2^i))*s by ring]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hpow).trans (Nat.le_add_left _ _))
    exact Nat.le_of_mul_le_mul_left (hb'.trans hd') (by decide : 0 < 2)
  · have hx0 : 0 ∈ s • A := hsub hy
    have hl := nsmul_subset_nsmul hsub hx0 (le_refl (2^i : ℕ))
    rw [← smul_smul, add_twice]
    exact ht.trans (add_subset_add hl hl)

lemma image_blocks {m : ℕ} (hA : IsBlocking n t A) (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    Function.Surjective f → IsBlocking m t (A.image f) := by
  intro hf U hu v
  obtain ⟨w,rfl⟩ := hf v
  let g := U.mkQ.comp f
  have hg := g.finrank_range_add_finrank_ker
  have hd := U.finrank_quotient_add_finrank
  have hl := g.range.finrank_le
  rw [finrank_pi, Fintype.card_fin] at hg hd
  change finrank (ZMod 2) g.range ≤ finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U) at hl
  have hb : n - finrank (ZMod 2) g.ker ≤ t := by
    exact (Nat.sub_eq_of_eq_add hg.symm).le.trans (hl.trans ((Nat.sub_eq_of_eq_add hd.symm).symm.le.trans hu))
  obtain ⟨x,hx,hx'⟩ := hA g.ker hb w
  refine ⟨f x, mem_image_of_mem f hx, ?_⟩
  rw [← map_sub, ← U.ker_mkQ]
  exact hx'

/-- Lift one representative per quotient point, then add all of B in the kernel. -/
lemma lift_count {m r : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hs : B ⊆ s • A) (hf : ∀ b ∈ B, f b = 0) :
    B.card * (r • A.image f).card ≤ ((s+r) • A).card := by
  classical
  rw [← image_nsmul, add_nsmul]
  let D := (r • A).image f
  have hh (v : D) : ∃ y ∈ r • A, f y = v.val := mem_image.mp v.property
  choose g hg he using hh
  have hh' : (B ×ˢ (univ : Finset D)).card ≤ (s • A + r • A).card := by
    apply card_le_card_of_injOn (fun z => z.1 + g z.2)
    · intro z hz
      exact mem_add.mpr ⟨_, hs (mem_product.mp hz).1, _, hg z.2, rfl⟩
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy (hxy : x + g i = y + g j)
      have h := congrArg f hxy
      rw [map_add, map_add, hf x (mem_product.mp hx).1, hf y (mem_product.mp hy).1,
        zero_add, zero_add, he, he] at h
      obtain rfl : i = j := Subtype.ext h
      exact Prod.ext (add_right_cancel hxy) rfl
  simpa only [card_product,card_univ,Fintype.card_coe] using hh'

/-- Accumulate the relative volumes. Only the last quotient costs an extra step. -/
lemma vol (h₁ : H1) (h₂ : H2) (hp : 0 < p) :
    ∃ t : ℕ, ∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 2), 0 ∈ A → IsBlocking n t A →
      ∃ r : ℕ, p*r ≤ n+p ∧ 2^(p*n) ≤ (r • A).card ^ (p+1) := by
  obtain ⟨t,ht⟩ := layer h₁ h₂ hp
  refine ⟨t, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A h0 ha
    by_cases hn : n ≤ t
    · have hfull : A = univ := by
        apply eq_univ_of_forall
        intro x
        obtain ⟨a,h,e⟩ := ha ⊥ (by simpa using hn) x
        rw [mem_bot, sub_eq_zero] at e
        exact e ▸ h
      refine ⟨1, by omega, ?_⟩
      rw [one_nsmul, hfull, card_univ, show Fintype.card (Fin n → ZMod 2) = 2^n by simp [ZMod.card],
        ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    obtain ⟨U,s,T,hu,hs,hts,htu,hc⟩ := ht n (by omega) A h0 ha
    let m := finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ U)
    let e : ((Fin n → ZMod 2) ⧸ U) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
      (Module.finBasis (ZMod 2) ((Fin n → ZMod 2) ⧸ U)).equivFun
    let f := e.toLinearMap.comp U.mkQ
    have he : m + finrank (ZMod 2) U = n := by
      simpa only [finrank_pi,Fintype.card_fin] using U.finrank_quotient_add_finrank
    have hsur : Function.Surjective f := e.surjective.comp U.mkQ_surjective
    obtain ⟨r,hr,hr'⟩ := ih m (by omega) (A.image f) (by simpa using mem_image_of_mem f h0)
      (image_blocks ha f hsur)
    have hzero (x) (hx : x ∈ T) : f x = 0 := by
      change e (U.mkQ x) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (htu x hx), map_zero]
    have hh := lift_count (r := r) f hts hzero
    refine ⟨s+r, by rw [mul_add]; omega, ?_⟩
    apply le_trans _ (Nat.pow_le_pow_left hh (p+1))
    rw [mul_pow, show p*n = p*finrank (ZMod 2) U + p*m by rw [←mul_add, add_comm, he], pow_add]
    exact Nat.mul_le_mul hc hr'

lemma bit (x : ZMod 2) : x = 0 ∨ x = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x

lemma extract {I : Type} [Fintype I] (a : I → Fin n → ZMod 2) (x : I → ZMod 2) :
    ∃ l : List (Fin n → ZMod 2), l.length = (univ.filter fun i => x i ≠ 0).card ∧
      (∀ v ∈ l, ∃ i, a i = v) ∧ l.sum = ∑ i, x i • a i := by
  classical
  let s := univ.filter (fun i => x i ≠ 0)
  refine ⟨s.toList.map a, by simp [s], ?_, ?_⟩
  · intro v hv
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hv
    exact ⟨i, hi⟩
  · rw [← List.sum_toFinset a s.nodup_toList, Finset.toList_toFinset]
    change ∑ i ∈ s, a i = ∑ i, x i • a i
    unfold s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rcases bit (x i) with e | e <;> simp [e]

variable {l : List (Fin n → ZMod 2)}

/-- Any shortcut on a subset of a shortest walk would shorten the walk itself. -/
lemma exact_cost
    (h : (∀ a ∈ l, a ∈ A) ∧ ∀ m : List (Fin n → ZMod 2),
      (∀ a ∈ m, a ∈ A) → m.sum = l.sum → l.length ≤ m.length)
    (x : Fin l.length → ZMod 2) (m : List (Fin n → ZMod 2))
    (hm : (∀ a ∈ m, a ∈ A)) (he : m.sum = ∑ i, x i • l.get i) :
    (univ.filter fun i => x i ≠ 0).card ≤ m.length := by
  let s := univ.filter (fun i => x i ≠ 0)
  have hs : (∑ i, x i • l.get i) = ∑ i ∈ s, l.get i := by
    unfold s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rcases bit (x i) with e | e <;> simp [e]
  have hp : ∀ a ∈ m ++ sᶜ.toList.map l.get, a ∈ A := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hm a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact h.1 _ (List.get_mem _ _)
  have hh := h.2 _ hp (by
    rw [List.sum_append, he, hs, ← List.sum_toFinset l.get sᶜ.nodup_toList,
      toList_toFinset, sum_add_sum_compl, ← List.sum_ofFn, List.ofFn_get])
  rw [List.length_append, List.length_map, length_toList, card_compl, Fintype.card_fin] at hh
  have hb := card_le_univ s
  rw [Fintype.card_fin] at hb
  change s.card ≤ _
  omega

lemma walk {x : Fin n → ZMod 2} (hx : x ∈ s • A) :
    ∃ l : List (Fin n → ZMod 2), (∀ a ∈ l, a ∈ A) ∧ l.sum = x ∧ l.length = s := by
  obtain ⟨f,hf⟩ := mem_nsmul.mp hx
  refine ⟨List.ofFn (fun i => (f i).val), ?_, hf, List.length_ofFn⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact (f i).property

lemma shortest (ha : IsBlocking n t A) (ht : 0 < t) (v : Fin n → ZMod 2) :
    ∃ l : List (Fin n → ZMod 2), ((∀ a ∈ l, a ∈ A) ∧
      ∀ m : List (Fin n → ZMod 2), (∀ a ∈ m, a ∈ A) → m.sum = l.sum → l.length ≤ m.length) ∧
      l.sum = v := by
  classical
  have hu : span (ZMod 2) (Set.range (fun a : A => a.val)) = ⊤ := by
    by_contra h
    obtain ⟨W,hw,hs⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
    obtain ⟨x,hx⟩ := not_forall.mp (mt Submodule.eq_top_iff'.mpr hw.1)
    have hm : W ⊔ span (ZMod 2) {x} = ⊤ := by
      apply hw.2
      refine lt_of_le_of_ne le_sup_left ?_
      intro he
      exact hx (he.symm ▸ (show x ∈ W ⊔ span (ZMod 2) {x} from
        mem_sup_right (Submodule.mem_span_singleton_self x)))
    have hr := finrank_sup_span_singleton hx
    rw [hm, finrank_top, finrank_pi, Fintype.card_fin] at hr
    have hd : n - finrank (ZMod 2) W ≤ t := by omega
    obtain ⟨a,ha',e⟩ := ha W hd x
    have hw' : a ∈ W := hs (subset_span (Set.mem_range.mpr ⟨⟨a,ha'⟩,rfl⟩))
    apply hx
    simpa using W.sub_mem hw' e
  have hv : v ∈ span (ZMod 2) (Set.range (fun a : A => a.val)) := by rw [hu]; trivial
  obtain ⟨x,he⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
  obtain ⟨l,_,hl,he'⟩ := extract (fun a : A => a.val) x
  have hh : ∃ d, ∃ m : List (Fin n → ZMod 2), (∀ a ∈ m, a ∈ A) ∧ m.sum = v ∧ m.length = d := by
    refine ⟨l.length, l, ?_, he'.trans he, rfl⟩
    intro a h
    obtain ⟨i,rfl⟩ := hl a h
    exact i.property
  obtain ⟨m,hp,hm,hd⟩ := Nat.find_spec hh
  exact ⟨m, ⟨hp, fun z hz heq => hd.le.trans
    (Nat.find_min' hh ⟨z,hz,heq.trans hm,rfl⟩)⟩, hm⟩

lemma without_zero (h : ∀ a ∈ l, a ∈ insert 0 A) :
    ∃ m : List (Fin n → ZMod 2), (∀ a ∈ m, a ∈ A) ∧ m.sum = l.sum ∧ m.length ≤ l.length := by
  induction l with
  | nil => exact ⟨[], by simp, rfl, le_rfl⟩
  | cons a l ih =>
    obtain ⟨m,hp,he,hm⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases mem_insert.mp (h a (by simp)) with rfl | ha
    · exact ⟨m,hp,by simpa using he, by simp; omega⟩
    · refine ⟨a :: m, ?_, by simp [he], by simpa using hm⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha
      exact hp v hv

/-- Weight a binary word by two for each zero coordinate. -/
lemma sphere (d R : ℕ) :
    (univ.filter (fun x : Fin d → ZMod 2 => (univ.filter fun i => x i ≠ 0).card ≤ R)).card * 2^d ≤ 2^R * 3^d := by
  let g := fun (_ : Fin d) (u : ZMod 2) => if u = 0 then 2 else (1:ℕ)
  have hsum (i : Fin d) : ∑ u : ZMod 2, g i u = 3 := by
    change (∑ u : ZMod 2, if u = 0 then 2 else (1:ℕ)) = 3
    decide
  have hh := Fintype.prod_sum (κ := fun _ : Fin d => (ZMod 2)) g
  simp only [hsum, prod_const, card_univ, Fintype.card_fin] at hh
  rw [hh, mul_sum, ← smul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg
    (s := univ.filter fun x : Fin d → ZMod 2 => (univ.filter fun i => x i ≠ 0).card ≤ R) (fun _ => Nat.zero_le _))
  apply sum_le_sum
  intro x hx
  have hu : (univ.filter fun i => x i ≠ 0).card ≤ R := (mem_filter.mp hx).2
  have hp : (∏ i, g i (x i)) = 2 ^ (univ.filter fun i => x i = 0).card := by
    rw [← prod_const, prod_filter]
  rw [hp, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
  rw [card_univ, Fintype.card_fin] at hc
  exact hc.ge.trans ((Nat.add_le_add_left hu _).trans (Nat.add_comm _ _).le)

lemma cube_slice
    (h : (∀ a ∈ l, a ∈ A) ∧ ∀ m : List (Fin n → ZMod 2),
      (∀ a ∈ m, a ∈ A) → m.sum = l.sum → l.length ≤ m.length)
    (r : ℕ) (z : Fin n → ZMod 2) :
    (univ.filter (fun x : Fin l.length → ZMod 2 => z + (∑ i, x i • l.get i) ∈ r • A)).card * 2^l.length ≤
      2^(2*r) * 3^l.length := by
  let S := univ.filter (fun x : Fin l.length → ZMod 2 => z + (∑ i, x i • l.get i) ∈ r • A)
  by_cases hs : S.Nonempty
  · obtain ⟨y,hy⟩ := hs
    refine le_trans (Nat.mul_le_mul_right _ ?_) (sphere l.length (2*r))
    apply card_le_card_of_injOn (fun x => x + y) _ (add_left_injective y).injOn
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hk : (∑ i, (x+y) i • l.get i) ∈ (2*r) • A := by
      rw [add_twice]
      refine mem_add.mpr ⟨_, (mem_filter.mp hx).2, _, (mem_filter.mp hy).2, ?_⟩
      have hz : z + z = 0 := by ext i; exact CharTwo.add_self_eq_zero (z i)
      rw [add_add_add_comm, hz, zero_add]
      simp only [Pi.add_apply, add_smul, sum_add_distrib]
    obtain ⟨m,hm,he,hl⟩ := walk hk
    exact (exact_cost h _ m hm he).trans hl.le
  · rw [show univ.filter (fun x : Fin l.length → ZMod 2 => z + (∑ i, x i • l.get i) ∈ r • A) = ∅ from
      not_nonempty_iff_eq_empty.mp hs, card_empty, zero_mul]
    exact Nat.zero_le _

/-- Double count incidences of the ball with translates of the geodesic cube. -/
lemma cube
    (h : (∀ a ∈ l, a ∈ A) ∧ ∀ m : List (Fin n → ZMod 2),
      (∀ a ∈ m, a ∈ A) → m.sum = l.sum → l.length ≤ m.length)
    (r : ℕ) :
    (r • A).card * 4^l.length ≤ 2^n * (2^(2*r) * 3^l.length) := by
  let f := fun z : Fin n → ZMod 2 => if z ∈ r • A then (1:ℕ) else 0
  have hf (x : Fin l.length → ZMod 2) : ∑ z, f (z + (∑ i, x i • l.get i)) = (r • A).card := by
    refine (Equiv.sum_comp (Equiv.addRight ((∑ i, x i • l.get i))) f).trans ?_
    simp [f]
  have hu := sum_le_sum (s := univ) (fun z _ => cube_slice h r z)
  simp only [←sum_mul,card_filter] at hu
  change (∑ z, ∑ x : Fin l.length → ZMod 2, f (z + (∑ i, x i • l.get i))) * 2^l.length ≤ _ at hu
  rw [sum_comm] at hu
  simp_rw [hf] at hu
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    smul_eq_mul] at hu
  rw [show (4:ℕ) = 2*2 by rfl, mul_pow, ← mul_assoc, mul_comm (r • A).card]
  rwa [mul_assoc (2^n)] at hu

lemma compare_powers (u w : ℕ) (h : 4^u ≤ 2^w * 3^u) : u ≤ 3*w := by
  have h₁ := Nat.pow_le_pow_left (show 2*3^3 ≤ 4^3 by decide) u
  rw [mul_pow, ← pow_mul, ← pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_left h 3
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm u 3, mul_comm w 3] at h₂
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right (h₁.trans h₂) (by positivity))

lemma combine {d r b : ℕ} (hpn : p ≤ n) (hr : p*r ≤ n+p) (hv : 2^(p*n) ≤ b^(p+1))
    (hb : b * 4^d ≤ 2^n * (2^(2*r) * 3^d)) (hp : 0 < p) : p*d ≤ 15*n := by
  rw [← mul_assoc, ← pow_add] at hb
  have hh := Nat.pow_le_pow_left hb (p+1)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    show (n+2*r)*(p+1) = p*n + (n+2*r*(p+1)) by ring, pow_add 2 (p*n), mul_assoc (2^(p*n))] at hh
  have ht := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ hv).trans hh) (by positivity : 0 < 2^(p*n))
  have hh' := compare_powers _ _ ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
  linarith only [Nat.mul_le_mul_left p hh',
    Nat.mul_le_mul_right (p+1) (show p*r ≤ 2*n by omega), Nat.zero_le n]

theorem main : H1 → H2 → type_of% @OMA.S_mo_432133_c2.main := by
  intro h₁ h₂ ε hε
  obtain ⟨p,hp⟩ := exists_nat_gt (15 / ε)
  have hpr : 0 < (p : ℝ) := lt_trans (by positivity) hp
  have hp' : 0 < p := by exact_mod_cast hpr
  obtain ⟨t,ht⟩ := vol h₁ h₂ hp'
  refine ⟨t+1,p,?_⟩
  intro n hn A ha v
  have hb : IsBlocking n (t+1) (insert 0 A) := by
    intro U hu w
    obtain ⟨x,hx,hw⟩ := ha U hu w
    exact ⟨x,mem_insert_of_mem hx,hw⟩
  obtain ⟨r,hr,hv⟩ := ht n _ (mem_insert_self _ _) (fun U hu => hb U (by omega))
  obtain ⟨l,hl,hs⟩ := shortest hb (by omega) v
  have hd := combine hn.le hr hv (cube hl r) hp'
  obtain ⟨m,hm,he,hle⟩ := without_zero hl.1
  refine ⟨l.length,m,?_,hle,hm,he.trans hs⟩
  have hd' : (p : ℝ) * l.length ≤ 15 * (n : ℝ) := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_lt_mul_iff_right₀ hpr).mp
  exact hd'.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hp) hn')

end OMA.R_mo_432133_c2_R1
