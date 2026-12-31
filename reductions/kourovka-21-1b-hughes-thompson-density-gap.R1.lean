import OMAStatements.S_kourovka_21_1b_hughes_thompson_density_gap

/-!
Hughes-Thompson indices and twisted products
===========================================

Problem 21.1(b) in the Kourovka Notebook, posed by A. Abdollahi and
M. Soleimani Malekan. See their Question 1.5 in arXiv 2012.13886.
Statement by @cenyejinxi. Mathematics and Lean formalization here by
Astra (OpenAI Codex), with computing resources from @JohnnyHBomb.

All theorems before H1 through H4 state their assumptions explicitly.
In particular the following are unconditional.

* nonsquarefree_unbounded. Every positive nonsquarefree n has unbounded
  nontrivial Hughes-Thompson indices. Write its p-part as p*m, with p
  dividing m. Rotated first diagonals in unitriangular groups of dimension
  m+1 give a cyclically marked group. Place copies over an elementary
  abelian shift group and factor out the central arrays of product one.
  Every nonzero shift has n-th power one after factoring, and a pulse on
  the base still has nontrivial n-th power. This adapts the shift and
  central quotient idea of V. Yankovskiy, arXiv 2612.39889, especially
  Proposition 4, to control the subgroup index itself.

* uniform_word_gap. For words in homomorphisms and constants with
  nilpotent target of class at most k, a nonidentity fails with probability
  at least 2^(-k). Build a cube of dimension k+1 with a given edge and
  fill one translated face at a time. Each face costs at most 2^k points.
  A commutator of two face generators is supported on the intersection,
  and the allowed entry at the final corner is trivial. The mixed version
  gives invariance along the k-th upper central term in arbitrary groups.
  For ordinary powers fixed_class_sup answers Question 12.5 of the same
  preprint, and fixed_class_sharp proves equality for n = k a power of two.

* concrete_three. The finite group bound c 3 ≤ 7/8 follows by eight
  translates, a two-Engel argument with Hall-Witt, and the class-three
  cube bound. Compare Theorem 3.1 of Abdollahi and Soleimani Malekan and
  Theorem 4.4 of Soleimani Malekan, Abdollahi and Ebrahimi in Journal of
  Group Theory 23 (2020). cubic_gap needs no order condition on the twist.

The remaining steps apply only after these exclusions, except for H1.

H1 is the restricted Burnside theorem in a finite marked form. This is
a known theorem of Zelmanov, left as a formalization task. Tag random
generators by independent coordinates over a prime field. The index
hypothesis forces a bad word with a nonzero tag. H1 bounds its length.
On a p-group a word whose letter count is prime to p is bijective in
that letter by induction through central quotients.

H2 is an ordinary order statistic on mixed groups. Passing to minimal
images isolates a prime central line. Normal Hall complements allow
descent via a projected tag test and centralizers. In the residual case
count orders divisible by the square of that prime. For prime n the
entire mixed case disappears.

H3 asks for a count on an upper central quotient, for genuinely outer
actions with one fixed prime line. The depth k can be chosen as a function
of n. Theorem higher_twisted_gap handles every action becoming inner at
fixed depth by a second cube construction. On one face apply successive
iterates of the corrected twist, and on the opposite face do nothing.
The quotient by functions supported in the distinguished face that are
permitted cubes turns the twisted product into an ordinary power test
with central powers. A missing corner witnesses nontriviality. See also
prime_groups_inner and prime_inner_central.

H4 concerns a centerless group with a unique minimal nontrivial invariant
normal subgroup W. Only count the actions on W that have an ambient lift
failing the order test. Within every active fiber, translation by any good
element leaves a twisted test on the centralizer with central values, so
the estimate proved using the first three steps controls its density.
-/

namespace OMA.R_kourovka_21_1b_hughes_thompson_density_gap_R1

open OMA.S_kourovka_21_1b_hughes_thompson_density_gap
open Set

namespace PowerTest

theorem smaller_quotient {G : Type} [Group G] [Finite G]
    (N : Subgroup G) (hN : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  rw [← N.index_eq_card]
  have hi : 0 < N.index := by rw [N.index_eq_card]; exact Nat.card_pos
  have hc : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hN
  calc
    _ = N.index * 1 := (Nat.mul_one _).symm
    _ < N.index * Nat.card N := Nat.mul_lt_mul_of_pos_left hc hi
    _ = _ := N.index_mul_card

theorem central_change {I G : Type} [BEq I] [LawfulBEq I] [Group G] (j : I)
    (f g : I → G) (h : ∀ a, a ≠ j → g a = f a)
    (z : G) (hz : z ∈ Subgroup.center G) (hj : g j = f j * z) (w : List I) :
    (w.map g).prod = (w.map f).prod * z ^ w.count j := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.count_cons]
    by_cases e : a = j
    · subst a
      rw [if_pos (beq_self_eq_true j), hj, pow_succ', mul_assoc, mul_assoc, ← mul_assoc z,
        ← Subgroup.mem_center_iff.mp hz _, mul_assoc]
    · rw [if_neg (fun hb => e (eq_of_beq hb)), Nat.add_zero, h a e, mul_assoc]

theorem recover_letter {I : Type} [BEq I] [LawfulBEq I] {p : ℕ} [hp : Fact p.Prime]
    (j : I) (w : List I) (hw : ¬ p ∣ w.count j)
    {G : Type} [Group G] [Finite G] (hG : IsPGroup p G)
    (f g : I → G) (h : ∀ a, a ≠ j → g a = f a)
    (he : (w.map g).prod = (w.map f).prod) : g j = f j := by
  induction hc : Nat.card G using Nat.strong_induction_on generalizing G with
  | h m ih =>
    rcases subsingleton_or_nontrivial G with hsub | hnt
    · exact Subsingleton.elim _ _
    let N := Subgroup.center G
    let q := QuotientGroup.mk' N
    have hq : (w.map (q ∘ g)).prod = (w.map (q ∘ f)).prod := by
      simpa only [map_list_prod, List.map_map] using congrArg q he
    have hlt := smaller_quotient N (ne_of_gt hG.bot_lt_center)
    rw [hc] at hlt
    have eq : q (g j) = q (f j) :=
      ih _ hlt (hG.to_quotient N) (q ∘ f) (q ∘ g) (fun a ha => congrArg q (h a ha)) hq rfl
    let z := (f j)⁻¹ * g j
    have hz : z ∈ Subgroup.center G := by
      change z ∈ N
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]
      change q ((f j)⁻¹ * g j) = 1
      rw [map_mul, map_inv, eq, inv_mul_cancel]
    have hj : g j = f j * z := by simp [z]
    have hz1 : z ^ w.count j = 1 := by
      have hh := (central_change j f g h z hz hj w).symm.trans he
      exact mul_left_cancel (hh.trans (mul_one _).symm)
    have hone : z = 1 := by
      apply (hG.powEquiv (hp.out.coprime_iff_not_dvd.mpr hw)).injective
      simp only [IsPGroup.powEquiv_apply, hz1, one_pow]
    rw [hj, hone, mul_one]

theorem finite_tests (d B : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
      IsPGroup p G → ∀ (b : G) (S : Set G),
      (∀ x : Fin d → G, ∃ (w : List (Option (Fin d))) (i : Fin d),
        w.length ≤ B ∧ ¬ p ∣ w.count (some i) ∧
        (w.map (fun a => a.elim b x)).prod ∈ S) →
      Nat.card G ≤ L * Nat.card S := by
  classical
  let W : Finset (List (Option (Fin d))) :=
    (Finset.range (B + 1)).biUnion fun k =>
      (Finset.univ : Finset (Fin k → Option (Fin d))).image List.ofFn
  have inc : ∀ w : List (Option (Fin d)), w.length ≤ B → w ∈ W := by
    intro w hw
    exact Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get _⟩⟩
  refine ⟨Nat.card (↥W × Fin d) + 1, by omega, ?_⟩
  intro p hp G iG iF hG b S hS
  choose w i hw hi hbad using hS
  let code : ((Fin d → G) × G) → (↥W × Fin d) × S × (Fin d → G) :=
    fun ⟨x, t⟩ => ((⟨w x, inc _ (hw x)⟩, i x),
      ⟨((w x).map (fun a => a.elim b x)).prod, hbad x⟩, Function.update x (i x) t)
  have hinj : Function.Injective code := by
    rintro ⟨x,t⟩ ⟨y,s⟩ he
    have h₁ : w x = w y := congrArg (fun v => v.1.1.val) he
    have h₂ : i x = i y := congrArg (fun v => v.1.2) he
    have h₃ : ((w x).map (fun a => a.elim b x)).prod =
        ((w y).map (fun a => a.elim b y)).prod := congrArg (fun v => v.2.1.val) he
    have h₄ : Function.update x (i x) t = Function.update y (i y) s :=
      congrArg (fun v => v.2.2) he
    rw [← h₂] at h₄
    rw [← h₁] at h₃
    have ht : t = s := by simpa using congrFun h₄ (i x)
    have hxy : ∀ j, j ≠ i x → x j = y j := by
      intro j hj
      simpa [Function.update_of_ne hj] using congrFun h₄ j
    have hx : x (i x) = y (i x) := by
      refine recover_letter (some (i x)) (w x) (hi x) hG
        (fun a => a.elim b y) (fun a => a.elim b x) ?_ h₃
      rintro (_ | j) hne
      · rfl
      · exact hxy j (by simpa using hne)
    exact Prod.ext (funext (fun j => if e : j = i x then by subst j; exact hx else hxy j e)) ht
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, Nat.card_prod (↥W × Fin d), Nat.card_prod (↥S), mul_comm, ← mul_assoc] at hc
  have ha := Nat.le_of_mul_le_mul_right hc (Nat.card_pos (α := Fin d → G))
  exact ha.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

end PowerTest

namespace PowerTest

theorem positive_word {I G : Type} [Group G] [Finite G] (f : I → G)
    (g : G) (hg : g ∈ Subgroup.closure (range f)) :
    ∃ w : List I, (w.map f).prod = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨[i], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨u,hu⟩ := ihx
    obtain ⟨v,hv⟩ := ihy
    exact ⟨u ++ v, by rw [List.map_append, List.prod_append, hu, hv]⟩
  | inv x _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(List.replicate (orderOf x - 1) w).flatten, ?_⟩
    rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate, hw,
      List.prod_replicate]
    apply mul_eq_one_iff_eq_inv.mp
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]

theorem short_word {I G : Type} [Group G] [Finite G] (f : I → G)
    (g : G) (hg : g ∈ Subgroup.closure (range f)) :
    ∃ w : List I, (w.map f).prod = g ∧
      w.length ≤ Nat.card (Subgroup.closure (range f)) := by
  classical
  let H := Subgroup.closure (range f)
  have h : ∃ r, ∃ w : List I, w.length = r ∧ (w.map f).prod = g := by
    obtain ⟨w,hw⟩ := positive_word f g hg
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,hw,he⟩ := Nat.find_spec h
  refine ⟨w, he, ?_⟩
  let t : Fin w.length → H := fun i =>
    ⟨((w.take i.val).map f).prod, H.list_prod_mem (by
      intro x hx
      obtain ⟨a, -, ha⟩ := List.mem_map.mp hx
      exact Subgroup.subset_closure (show x ∈ range f from ⟨a,ha⟩))⟩
  have ord : ∀ i j : Fin w.length, t i = t j → j.val ≤ i.val := by
    intro i j hij
    have hprod : ((w.take i.val).map f).prod = ((w.take j.val).map f).prod :=
      congrArg Subtype.val hij
    have hmin : Nat.find h ≤ (w.take i.val ++ w.drop j.val).length := by
      apply Nat.find_min' h
      exact ⟨_, rfl, by rw [List.map_append, List.prod_append, hprod, ← List.prod_append,
        ← List.map_append, List.take_append_drop, he]⟩
    rw [List.length_append, List.length_take, List.length_drop] at hmin
    omega
  have hi : Function.Injective t := fun i j e =>
    Fin.ext (le_antisymm (ord j i e.symm) (ord i j e))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective t hi

end PowerTest

namespace PowerTest

theorem marked_failure {n k : ℕ}
    (ht : ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k)
    {A T : Type} [Group A] [Finite A] [Group T] [Finite T] (q : A →* T)
    (a : A) (ha : a ^ n ≠ 1) (v : Fin (k + 1) → A) (hv : Function.Injective (q ∘ v)) :
    ∃ y : A, y ^ n ≠ 1 ∧ q y ≠ 1 := by
  have hn : hughesThompson n A ≠ ⊥ := by
    intro he
    have hm : a ∈ hughesThompson n A := Subgroup.subset_closure ha
    rw [he, Subgroup.mem_bot] at hm
    exact ha (by rw [hm, one_pow])
  by_contra! hf
  have hl : hughesThompson n A ≤ q.ker :=
    (Subgroup.closure_le _).mpr fun y hy => MonoidHom.mem_ker.mpr (hf y hy)
  have hb := (Subgroup.index_antitone hl).trans (ht _ hn)
  rw [Subgroup.index_ker] at hb
  let z : Fin (k + 1) → q.range := fun i => ⟨q (v i), v i, rfl⟩
  have hi : Function.Injective z := fun i j hij => hv (congrArg Subtype.val hij)
  have he := (Nat.card_le_card_of_injective z hi).trans hb
  rw [Nat.card_fin] at he
  omega

theorem tag_exponent {p n d : ℕ} (hd : p ∣ n)
    (t : Fin d → Multiplicative (ZMod p)) : t ^ n = 1 := by
  funext j
  rw [Pi.pow_apply, Pi.one_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n p).mpr hd, zero_mul]
  rfl

theorem count_tag {p d : ℕ} {G : Type} [Group G]
    (f : Option (Fin d) → G × (Fin d → Multiplicative (ZMod p)))
    (hf : ∀ a i, (f a).2 i =
      Multiplicative.ofAdd (if a = some i then (1 : ZMod p) else 0))
    (w : List (Option (Fin d))) (i : Fin d) :
    Multiplicative.toAdd ((w.map f).prod.2 i) = (w.count (some i) : ZMod p) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Prod.snd_mul, Pi.mul_apply, hf, toAdd_mul, ih,
      List.count_cons, Nat.cast_add, add_comm]
    by_cases h : a = some i <;> simp [h]

theorem first_product {A T I : Type} [Group A] [Group T] (f : I → A × T) (w : List I) :
    (w.map f).prod.1 = (w.map (fun a => (f a).1)).prod := by
  simpa only [List.map_map, Function.comp_def, MonoidHom.coe_fst] using
    map_list_prod (MonoidHom.fst A T) (w.map f)

theorem short_test {n k p B : ℕ} [Fact p.Prime] (hd : p ∣ n)
    (ht : ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k)
    (hb : ∀ (K : Type) [Group K] [Finite K] (f : Option (Fin (k+1)) → K),
      (∀ y : K, y ^ (n*n) = 1) → Nat.card (Subgroup.closure (range f)) ≤ B)
    {G : Type} [Group G] [Finite G] (hexp : ∀ t : G, t ^ (n*n) = 1)
    (b : G) (hbad : b ^ n ≠ 1) (x : Fin (k + 1) → G) :
    ∃ (w : List (Option (Fin (k+1)))) (i : Fin (k+1)),
      w.length ≤ B ∧ ¬ p ∣ w.count (some i) ∧
        (w.map (fun a => a.elim b x)).prod ^ n ≠ 1 := by
  let T := Fin (k+1) → Multiplicative (ZMod p)
  let f : Option (Fin (k+1)) → G × T := fun a =>
    (a.elim b x, fun i => Multiplicative.ofAdd (if a = some i then (1 : ZMod p) else 0))
  let H := Subgroup.closure (range f)
  let q : H →* T := (MonoidHom.snd G T).comp H.subtype
  let u : Option (Fin (k+1)) → H := fun a => ⟨f a, Subgroup.subset_closure (mem_range_self a)⟩
  have hi : Function.Injective (q ∘ (fun i => u (some i))) := by
    intro i j hij
    have e : (f (some i)).2 i = (f (some j)).2 i := congrFun hij i
    by_contra h
    have ee := congrArg Multiplicative.toAdd e
    simp [f, Ne.symm h] at ee
  have h0 : u none ^ n ≠ 1 := by
    intro e
    exact hbad (congrArg (fun y : H => y.val.1) e)
  obtain ⟨y,hy,hq⟩ := marked_failure ht q _ h0 (fun i => u (some i)) hi
  obtain ⟨w, hw, hl⟩ := short_word f y.val y.property
  have hm : Nat.card H ≤ B := hb (G × T) f (by
    rintro ⟨g,t⟩
    rw [Prod.pow_mk, hexp, tag_exponent (dvd_mul_of_dvd_left hd n)]
    rfl)
  have hwbad : (w.map (fun a => a.elim b x)).prod ^ n ≠ 1 := by
    intro he
    apply hy
    apply Subtype.ext
    change y.val ^ n = (1 : G × T)
    rw [← hw]
    apply Prod.ext
    · change (w.map f).prod.1 ^ n = 1
      rw [first_product]
      exact he
    · exact tag_exponent hd _
  have hni : ∃ i, ¬ p ∣ w.count (some i) := by
    by_contra! hh
    apply hq
    change y.val.2 = 1
    rw [← hw]
    funext i
    apply Multiplicative.toAdd.injective
    rw [count_tag f (fun a j => rfl), (ZMod.natCast_eq_zero_iff _ _).mpr (hh i)]
    rfl
  obtain ⟨i,hi⟩ := hni
  exact ⟨w, i, hl.trans hm, hi, hwbad⟩

theorem bounded_exponent_gap (rb : ∀ e d : ℕ, 0 < e → ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K]
      (f : Option (Fin d) → K), (∀ y : K, y ^ e = 1) →
      Nat.card (Subgroup.closure (range f)) ≤ B)
    {n k : ℕ} (hn : 0 < n)
    (ht : ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) :
    ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
      IsPGroup p G → (∀ y : G, y ^ (n*n) = 1) →
      (∃ b : G, b ^ n ≠ 1) → Nat.card G ≤ L * Nat.card {y : G | y ^ n ≠ 1} := by
  obtain ⟨B,hb⟩ := rb (n*n) (k+1) (Nat.mul_pos hn hn)
  obtain ⟨L,hL,hcover⟩ := finite_tests (k+1) B
  refine ⟨L,hL,?_⟩
  rintro p hp G iG iF hG hexp ⟨b,hbad⟩
  have hd : p ∣ n := by
    by_contra h
    have hcop := hp.out.coprime_iff_not_dvd.mpr h
    apply hbad
    apply (hG.powEquiv hcop).injective
    rw [IsPGroup.powEquiv_apply, ← pow_mul, hexp, IsPGroup.powEquiv_apply, one_pow]
  exact hcover p G hG b _ (short_test hd ht hb hexp b hbad)

end PowerTest

namespace PowerTest

theorem split_card {A : Type} [Finite A] (S : Set A) :
    Nat.card S + Nat.card (Sᶜ : Set A) = Nat.card A := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]

theorem pull_gap {G A : Type} [Group G] [Group A] [Finite G] [Finite A]
    (q : G →* A) (hq : Function.Surjective q)
    (S : Set G) (T : Set A) (h : ∀ x, q x ∈ T → x ∈ S)
    {L : ℕ} (hl : Nat.card A ≤ L * Nat.card T) : Nat.card G ≤ L * Nat.card S := by
  choose t ht using (show Function.Surjective q from hq)
  let f : T × q.ker → S := fun v => ⟨t v.1.val * v.2.val,
    h _ (by rw [map_mul, ht, MonoidHom.mem_ker.mp v.2.property, mul_one]; exact v.1.property)⟩
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have he : t a.val * b.val = t c.val * d.val := congrArg Subtype.val e
    have eq := congrArg q he
    rw [map_mul, ht, MonoidHom.mem_ker.mp b.property, mul_one,
      map_mul, ht, MonoidHom.mem_ker.mp d.property, mul_one] at eq
    have hac : a = c := Subtype.ext eq
    subst c
    have hbd : b = d := Subtype.ext (mul_left_cancel he)
    rw [hbd]
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at hh
  rw [← q.ker.index_mul_card, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hq,
    Subgroup.card_top]
  exact (Nat.mul_le_mul_right _ hl).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left L hh)

theorem transport_power {G A : Type} [Group G] [Group A] {φ : MulAut G} {ψ : MulAut A}
    (q : G →* A) (h : ∀ x, q (φ x) = ψ (q x)) (i : ℕ) (x : G) :
    q ((φ ^ i) x) = (ψ ^ i) (q x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, h, ih]

theorem transport_norm {G A : Type} [Group G] [Group A] {φ : MulAut G} {ψ : MulAut A}
    (q : G →* A) (h : ∀ x, q (φ x) = ψ (q x)) (n : ℕ) (x : G) :
    q (((List.range n).map fun i => (φ ^ i) x).prod) =
      ((List.range n).map fun i => (ψ ^ i) (q x)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => transport_power q h i x)

theorem pull_norm {G A : Type} [Group G] [Group A] [Finite G] [Finite A]
    {φ : MulAut G} {ψ : MulAut A} (q : G →* A) (hq : Function.Surjective q)
    (h : ∀ x, q (φ x) = ψ (q x)) {n L : ℕ}
    (hl : Nat.card A ≤ L * Nat.card ((X n ψ)ᶜ : Set A)) :
    Nat.card G ≤ L * Nat.card ((X n φ)ᶜ : Set G) := by
  refine pull_gap q hq _ _ ?_ hl
  intro x hx hgood
  apply hx
  change ((List.range n).map fun i => (ψ ^ i) (q x)).prod = 1
  rw [← transport_norm q h, show ((List.range n).map fun i => (φ ^ i) x).prod = 1 from hgood,
    map_one]

end PowerTest

namespace PowerTest

theorem cyclic_product {D A : Type} [CommGroup D] [Fintype D] [CommGroup A]
    {p : ℕ} [Fact p.Prime] (a : D) (ha : a ≠ 1) (hp : a ^ p = 1)
    (z : D → A) (he : ∀ x, z x ^ p = 1) (hz : ∀ x, z (a * x) = z x) :
    ∏ x, z x = 1 := by
  classical
  let S : Subgroup D :=
    { carrier := {b | ∀ x, z (b*x) = z x}
      one_mem' := by simp
      mul_mem' := by
        intro b c hb hc x
        rw [mul_assoc, hb, hc]
      inv_mem' := by
        intro b hb x
        simpa using (hb (b⁻¹*x)).symm }
  let H := Subgroup.zpowers a
  have hl : H ≤ S := (Subgroup.zpowers_le.mpr hz)
  let q := QuotientGroup.mk' H
  let := Fintype.ofFinite (D ⧸ H)
  let := Fintype.ofFinite H
  have cardH : Fintype.card H = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, orderOf_eq_prime hp ha]
  let f : (D ⧸ H) × H → D := fun b => b.2.val * b.1.out
  have hq : ∀ b, q (f b) = b.1 := by
    rintro ⟨b,h⟩
    change q (h.val * b.out) = b
    have h1 : q h.val = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
    rw [map_mul, h1, one_mul]
    exact QuotientGroup.out_eq' b
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨b,h⟩ ⟨c,l⟩ e
      have hb : b = c := (hq _).symm.trans ((congrArg q e).trans (hq _))
      subst c
      change h.val * b.out = l.val * b.out at e
      have : h = l := Subtype.ext (mul_right_cancel e)
      rw [this]
    · intro x
      have h : x * (q x).out⁻¹ ∈ H := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q (x * (q x).out⁻¹) = 1
        rw [map_mul, map_inv, show q (q x).out = q x from QuotientGroup.out_eq' _,
          mul_inv_cancel]
      exact ⟨⟨q x, ⟨_,h⟩⟩, by simp [f]⟩
  rw [← Fintype.prod_equiv (Equiv.ofBijective f hf) (fun b => z b.1.out) z
    (fun b => (hl b.2.property b.1.out).symm), Fintype.prod_prod_type]
  apply Fintype.prod_eq_one
  intro c
  change (∏ _ : H, z c.out) = 1
  rw [Finset.prod_const, Finset.card_univ, cardH, he]

theorem wreath_right {A D : Type} [Group A] [Group D] (g : A ≀ᵣ D) (r : ℕ) :
    (g ^ r).right = g.right ^ r := map_pow RegularWreathProduct.rightHom g r

theorem wreath_left {A D : Type} [Group A] [Group D] (g : A ≀ᵣ D)
    (h : g.right = 1) (r : ℕ) (d : D) : (g ^ r).left d = (g.left d) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', RegularWreathProduct.mul_left, Pi.mul_apply, h, inv_one,
      one_mul, ih]

theorem wreath_period {A D : Type} [Group A] [Group D] (g : A ≀ᵣ D) (r : ℕ)
    (h : (g ^ r).right = 1) (hc : ∀ d, (g ^ r).left d ∈ Subgroup.center A)
    (d : D) : (g ^ r).left (g.right * d) = (g ^ r).left d := by
  have he := congrArg (fun y : A ≀ᵣ D => y.left (g.right * d)) ((Commute.refl g).pow_right r).eq
  simp only [RegularWreathProduct.mul_left, Pi.mul_apply, h, inv_one, one_mul,
    inv_mul_cancel_left] at he
  rw [Subgroup.mem_center_iff.mp (hc d) _] at he
  exact (mul_right_cancel he).symm

end PowerTest

namespace PowerTest

open scoped IsMulCommutative

theorem central_relations (A D : Type) [Group A] [Group D] [Fintype D] :
    ∃ N : Subgroup (A ≀ᵣ D), N.Normal ∧
      ∀ g : A ≀ᵣ D, g ∈ N ↔ g.right = 1 ∧
        ∃ z : D → Subgroup.center A, (∀ i, g.left i = (z i).val) ∧ ∏ i, z i = 1 := by
  let N : Subgroup (A ≀ᵣ D) :=
    { carrier := {g | g.right = 1 ∧
        ∃ z : D → Subgroup.center A, (∀ i, g.left i = (z i).val) ∧ ∏ i, z i = 1}
      one_mem' := ⟨rfl, fun _ => 1, fun _ => rfl, by simp⟩
      mul_mem' := by
        rintro g h ⟨hg, z, hz, he⟩ ⟨hh, w, hw, hf⟩
        refine ⟨by simp [hg,hh], fun i => z i * w i, ?_, ?_⟩
        · intro i
          simp [hg,hz,hw]
        · rw [Finset.prod_mul_distrib, he, hf, one_mul]
      inv_mem' := by
        rintro g ⟨hg,z,hz,he⟩
        refine ⟨by simp [hg], fun i => (z i)⁻¹, ?_, ?_⟩
        · intro i
          simp [hg,hz]
        · rw [Finset.prod_inv_distrib, he, inv_one] }
  refine ⟨N, ⟨?_⟩, fun _ => Iff.rfl⟩
  rintro g ⟨hg,z,hz,he⟩ t
  refine ⟨by simp [hg], fun i => z (t.right⁻¹ * i), ?_, ?_⟩
  · intro i
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply, RegularWreathProduct.mul_right, hg,
      mul_one, RegularWreathProduct.inv_left, Pi.inv_apply, mul_inv_cancel_left, hz]
    rw [Subgroup.mem_center_iff.mp (z _).property _, mul_inv_cancel_right]
  · exact (Fintype.prod_equiv (Equiv.mulLeft t.right⁻¹) _ z (fun _ => rfl)).trans he

theorem constant_array {A D T : Type} [Group A] [Group D] [Group T]
    (b : A →* T) :
    ∃ H : Subgroup (A ≀ᵣ D), ∀ g, g ∈ H ↔ ∃ t, ∀ d, b (g.left d) = t := by
  refine ⟨{ carrier := {g | ∃ t, ∀ d, b (g.left d) = t}
            one_mem' := ⟨1, by simp⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, fun _ => Iff.rfl⟩
  · rintro g h ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v, fun d => by simp [hu,hv]⟩
  · rintro g ⟨u,hu⟩
    exact ⟨u⁻¹, fun d => by simp [hu]⟩

theorem array_pow {A D T : Type} [Group A] [Group D] [Group T]
    (b : A →* T) (g : A ≀ᵣ D) (t : T) (h : ∀ d, b (g.left d) = t)
    (m : ℕ) (d : D) : b ((g ^ m).left d) = t ^ m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', RegularWreathProduct.mul_left, Pi.mul_apply, map_mul, h, ih]

theorem moving_array {p m : ℕ} [Fact p.Prime] {A D T : Type}
    [Group A] [CommGroup D] [Fintype D] [Group T] (b : A →* T)
    (hD : ∀ d : D, d ^ p = 1) (hT : ∀ t : T, t ^ p = 1)
    (hc : ∀ y : A, b y = 1 → y ^ m ∈ Subgroup.center A ∧ (y ^ m) ^ p = 1)
    {N : Subgroup (A ≀ᵣ D)} (hN : ∀ g : A ≀ᵣ D, g ∈ N ↔ g.right = 1 ∧
        ∃ z : D → Subgroup.center A, (∀ i, g.left i = (z i).val) ∧ ∏ i, z i = 1)
    (g : A ≀ᵣ D) (hg : ∃ t, ∀ d, b (g.left d) = t) (hr : g.right ≠ 1) :
    g ^ (p*m) ∈ N := by
  obtain ⟨t,ht⟩ := hg
  have he : (g ^ p).right = 1 := (wreath_right _ _).trans (hD _)
  have he' : (g ^ (p*m)).right = 1 := by rw [pow_mul, wreath_right, he, one_pow]
  have hz : ∀ i, (g ^ (p*m)).left i ∈ Subgroup.center A ∧
      ((g ^ (p*m)).left i) ^ p = 1 := by
    intro i
    rw [pow_mul, wreath_left _ he]
    apply hc
    rw [array_pow b g t ht, hT]
  let z : D → Subgroup.center A := fun i => ⟨_,(hz i).1⟩
  refine (hN _).mpr ⟨he', z, fun _ => rfl, cyclic_product g.right hr (hD _) z ?_ ?_⟩
  · exact fun i => Subtype.ext (hz i).2
  · exact fun i => Subtype.ext (wreath_period g _ he' (fun j => (hz j).1) i)

theorem still_array {n : ℕ} {A D T : Type}
    [Group A] [Group D] [Fintype D] [Group T] (b : A →* T)
    (x t : A) (hx : x ^ n ≠ 1) (ht : t ^ n = 1) (hxt : b x = b t)
    {N : Subgroup (A ≀ᵣ D)} (hN : ∀ g : A ≀ᵣ D, g ∈ N ↔ g.right = 1 ∧
        ∃ z : D → Subgroup.center A, (∀ i, g.left i = (z i).val) ∧ ∏ i, z i = 1) :
    ∃ g : A ≀ᵣ D, (∃ u, ∀ d, b (g.left d) = u) ∧ g ^ n ∉ N := by
  classical
  let g : A ≀ᵣ D := ⟨fun i => if i = 1 then x else t, 1⟩
  refine ⟨g, ⟨b t, ?_⟩, ?_⟩
  · intro i
    by_cases e : i = 1 <;> simp [g, e, hxt]
  · intro h
    obtain ⟨-,z,hz,he⟩ := (hN _).mp h
    have hz1 : ∀ i, i ≠ 1 → z i = 1 := by
      intro i hi
      apply Subtype.ext
      rw [← hz, wreath_left _ (show g.right = 1 from rfl)]
      simpa [g,hi] using ht
    rw [Fintype.prod_eq_single 1 hz1] at he
    have eq := hz 1
    rw [wreath_left _ (show g.right = 1 from rfl), he] at eq
    exact hx (by simpa [g] using eq)

end PowerTest

namespace PowerTest

theorem build_large_index {n : ℕ} (k : ℕ) {G D : Type}
    [Group G] [Finite G] [Group D] [Finite D] (N : Subgroup G) [N.Normal]
    (f : G →* D) (hf : N ≤ f.ker) (g : G) (hg : g ^ n ∉ N)
    (v : Fin (k+1) → G) (hv : Function.Injective (f ∘ v))
    (he : ∀ y, f y ≠ 1 → y ^ n ∈ N) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      hughesThompson n G ≠ ⊥ ∧ k < (hughesThompson n G).index := by
  by_contra! hall
  let q := QuotientGroup.mk' N
  let F := QuotientGroup.lift N f hf
  have hbad : (q g) ^ n ≠ 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply]
    exact fun e => hg ((QuotientGroup.eq_one_iff _).mp e)
  have hi : Function.Injective (F ∘ (q ∘ v)) := by
    intro i j hij
    apply hv
    simpa only [Function.comp_apply, F, q, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
      using hij
  obtain ⟨x,hx,hne⟩ := marked_failure hall F _ hbad (q ∘ v) hi
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
  apply hx
  rw [← map_pow, QuotientGroup.mk'_apply]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply he
  simpa only [F, QuotientGroup.mk'_apply, QuotientGroup.lift_mk] using hne

open scoped IsMulCommutative

theorem amplify {p m : ℕ} [Fact p.Prime] (k : ℕ) {A T : Type}
    [Group A] [Finite A] [Group T] (b : A →* T) (hT : ∀ u : T, u ^ p = 1)
    (hc : ∀ y : A, b y = 1 → y ^ m ∈ Subgroup.center A ∧ (y ^ m) ^ p = 1)
    (x t : A) (hx : x ^ (p*m) ≠ 1) (ht : t ^ (p*m) = 1) (hxt : b x = b t) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      hughesThompson (p*m) G ≠ ⊥ ∧ k < (hughesThompson (p*m) G).index := by
  classical
  let D := Fin (k+1) → Multiplicative (ZMod p)
  have hD : ∀ d : D, d ^ p = 1 := tag_exponent (dvd_refl _)
  obtain ⟨N,hNn,hN⟩ := central_relations A D
  obtain ⟨H,hH⟩ := constant_array (D := D) b
  obtain ⟨g,hg,hgne⟩ := still_array b x t hx ht hxt hN
  let f := (RegularWreathProduct.rightHom (D := A) (Q := D)).comp H.subtype
  let M := N.comap H.subtype
  have hn : M.Normal := hNn.comap _
  have hf : M ≤ f.ker := fun y hy => ((hN y.val).mp hy).1
  let z : Fin (k+1) → D := fun i j =>
    Multiplicative.ofAdd (if i = j then (1 : ZMod p) else 0)
  let v : Fin (k+1) → H := fun i => ⟨RegularWreathProduct.inl (z i),
    (hH _).mpr ⟨1, fun _ => map_one b⟩⟩
  have hi : Function.Injective (f ∘ v) := by
    intro i j hij
    have h : z i i = z j i := congrFun hij i
    by_contra he
    have hh := congrArg Multiplicative.toAdd h
    simp [z, Ne.symm he] at hh
  refine build_large_index (n := p*m) k M f hf ⟨g,(hH _).mpr hg⟩ hgne v hi ?_
  exact fun y hy => moving_array b hD hT hc hN y.val ((hH _).mp y.property) hy

end PowerTest

namespace PowerTest

theorem vanish_mul {m p d e : ℕ}
    {M N : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)}
    (hM : ∀ i j, j.val < i.val + d → M i j = 0)
    (hN : ∀ i j, j.val < i.val + e → N i j = 0) :
    ∀ i j, j.val < i.val + (d+e) → (M*N) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : r.val < i.val + d
  · rw [hM i r h, zero_mul]
  · rw [hN r j (by omega), mul_zero]

theorem vanish_pow {m p : ℕ}
    {M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)}
    (hM : ∀ i j, j.val < i.val + 1 → M i j = 0) (k : ℕ) :
    ∀ i j, j.val < i.val + k → (M ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne (by intro h; subst j; omega)]
  | succ k ih =>
    rw [pow_succ]
    exact vanish_mul ih hM

theorem first_band {m p : ℕ}
    {M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)}
    (hM : ∀ i j, j.val < i.val + 1 → M i j = 0) (u : ℕ → ZMod p)
    (hu : ∀ i j, j.val = i.val + 1 → M i j = u i.val)
    (k : ℕ) (i j : Fin (m+1)) (hij : j.val = i.val + k) :
    (M ^ k) i j = ∏ r ∈ Finset.range k, u (i.val + r) := by
  induction k generalizing j with
  | zero =>
    have : j = i := Fin.ext hij
    simp [this]
  | succ k ih =>
    let l : Fin (m+1) := ⟨i.val+k, by omega⟩
    rw [pow_succ, Matrix.mul_apply, Finset.prod_range_succ, Finset.sum_eq_single l]
    · rw [ih l rfl, hu l j (by dsimp [l]; omega)]
    · intro r _ hr
      by_cases h : r.val < i.val + k
      · rw [vanish_pow hM k i r h, zero_mul]
      · have hne : r.val ≠ i.val+k := fun h' => hr (Fin.ext h')
        rw [hM r j (by omega), mul_zero]
    · simp

theorem matrix_top {m p : ℕ}
    {M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)}
    (hM : ∀ i j, j.val < i.val + 1 → M i j = 0) (u : ℕ → ZMod p)
    (hu : ∀ i j, j.val = i.val + 1 → M i j = u i.val)
    (i j : Fin (m+1)) :
    (M ^ m) i j = if i.val = 0 ∧ j.val = m then
      ∏ r ∈ Finset.range m, u r else 0 := by
  split_ifs with h
  · rw [first_band hM u hu m i j (by omega)]
    simp [h.1]
  · exact vanish_pow hM m i j (by omega)

theorem finite_closed {A : Type} [Group A] [Finite A] (P : A → Prop)
    (e : P 1) (h : ∀ a b, P a → P b → P (a*b)) :
    ∃ H : Subgroup A, ∀ a, a ∈ H ↔ P a := by
  let f : {a // P a} → A := Subtype.val
  refine ⟨Subgroup.closure (range f), fun a => ⟨?_, fun ha =>
    Subgroup.subset_closure (show a ∈ range f from ⟨⟨a,ha⟩,rfl⟩)⟩⟩
  intro ha
  obtain ⟨w,hw⟩ := positive_word f a ha
  rw [← hw]
  clear hw
  induction w with
  | nil => exact e
  | cons u w ih => exact h _ _ u.property ih

theorem multiply_edge {m p : ℕ}
    {M N : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)}
    (hM : ∀ i j, j.val < i.val + 1 → (M-1) i j = 0)
    (hN : ∀ i j, j.val < i.val + 1 → (N-1) i j = 0)
    (i j : Fin (m+1)) (h : j.val ≤ i.val+1) :
    (M*N-1) i j = (M-1) i j + (N-1) i j := by
  have he : M*N-1 = (M-1)*(N-1) + ((M-1)+(N-1)) := by
    rw [sub_one_mul, mul_sub_one]
    abel
  rw [he, Matrix.add_apply, vanish_mul hM hN i j (by omega), zero_add, Matrix.add_apply]

theorem frobenius_shift {R : Type} [Ring R] {m p : ℕ} [Fact p.Prime] [CharP R p]
    {a : ℕ} (h : m = p ^ a) (M : R) : M ^ m - 1 = (M-1) ^ m := by
  rw [h, sub_pow_char_pow_of_commute p a (Commute.one_right _), one_pow]

theorem top_commutes {m p : ℕ} [Fact p.Prime] {a : ℕ} (h : m = p ^ a)
    {M N : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)}
    (hM : ∀ i j, j.val < i.val + 1 → (M-1) i j = 0)
    (hN : ∀ i j, j.val < i.val + 1 → (N-1) i j = 0) :
    N * M ^ m = M ^ m * N := by
  have hp := frobenius_shift h M
  have h1 : (N-1)*(M^m-1) = 0 := by
    rw [hp]
    exact Matrix.ext fun i j => vanish_mul hN (vanish_pow hM m) i j (by omega)
  have h2 : (M^m-1)*(N-1) = 0 := by
    rw [hp]
    exact Matrix.ext fun i j => vanish_mul (vanish_pow hM m) hN i j (by omega)
  rw [sub_one_mul, mul_sub_one] at h1 h2
  have u := sub_eq_zero.mp h1
  have v := sub_eq_zero.mp h2
  exact (sub_eq_iff_eq_add.mp u).trans (by rw [sub_eq_iff_eq_add.mp v]; abel)

theorem last_power {m p : ℕ} [hp : Fact p.Prime] {a : ℕ} (h : m = p ^ a)
    {M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)}
    (hM : ∀ i j, j.val < i.val + 1 → (M-1) i j = 0) :
    (M ^ m) ^ p = 1 := by
  have hm : 0 < m := h.symm ▸ pow_pos hp.out.pos _
  have hh : m < m * p := by
    simpa using Nat.mul_lt_mul_of_pos_left hp.out.one_lt hm
  have he : (M-1) ^ (m*p) = 0 :=
    Matrix.ext fun i j => vanish_pow hM (m*p) i j (by omega)
  have eq : m*p = p^(a+1) := by rw [pow_succ, h]
  rw [eq, sub_pow_char_pow_of_commute p (a+1) (Commute.one_right _), one_pow] at he
  rw [← pow_mul, eq, sub_eq_zero.mp he]

end PowerTest

namespace PowerTest

open scoped commutatorElement

theorem matrix_class {m p : ℕ} {U : Type} [Group U]
    (v : U → Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p)) (hv : Function.Injective v)
    (he : v 1 = 1) (hm : ∀ x y, v (x*y) = v x * v y)
    (ht : ∀ x i j, j.val < i.val + 1 → (v x - 1) i j = 0) :
    Subgroup.upperCentralSeries U m = ⊤ := by
  have h₀ : ∀ x i j, j.val < i.val + 0 → v x i j = 0 := by
    intro x i j hij
    have h := ht x i j (by omega)
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by intro h; subst j; omega), sub_zero] at h
    exact h
  have step : ∀ (k d : ℕ), m < k+d → ∀ x, (∀ i j, j.val < i.val + d →
        (v x-1) i j = 0) → x ∈ Subgroup.upperCentralSeries U k := by
    intro k
    induction k with
    | zero =>
      intro d hd x hx
      apply Subgroup.mem_bot.mpr
      apply hv
      rw [he]
      exact sub_eq_zero.mp (Matrix.ext (fun i j => hx i j (by omega)))
    | succ k ih =>
      intro d hd x hx
      apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
      intro y
      apply ih (d+1) (by omega)
      have hdiff : (v x-1)*(v y-1) - (v y-1)*(v x-1) = v (x*y) - v (y*x) := by
        rw [hm,hm,sub_one_mul,sub_one_mul,mul_sub_one,mul_sub_one]
        abel
      have hb : ∀ i j, j.val < i.val + (d+1) → (v (x*y) - v (y*x)) i j = 0 := by
        intro i j hij
        rw [← hdiff,Matrix.sub_apply,vanish_mul hx (ht y) i j hij,
          vanish_mul (ht y) hx i j (by omega),sub_zero]
      have heq : v ⁅x,y⁆ - 1 = (v (x*y) - v (y*x)) * v (x⁻¹*y⁻¹) := by
        rw [sub_mul, ← hm, ← hm, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right,
          mul_inv_cancel,he,commutatorElement_def]
      rw [heq]
      exact vanish_mul (d := d+1) (e := 0) hb (h₀ _)
  exact top_unique (fun x _ => step m 1 (by omega) x (ht x))

theorem triangle_model {m p : ℕ} [Fact p.Prime] {a : ℕ} (h : m = p ^ a) :
    ∃ (U : Type) (_ : Group U) (_ : Finite U) (L : U → ℕ → ZMod p),
      Subgroup.upperCentralSeries U m = ⊤ ∧
      (∀ j, j < m → L 1 j = 0) ∧
      (∀ x y j, j < m → L (x*y) j = L x j + L y j) ∧
      (∀ u : ℕ → ZMod p, ∃ x, ∀ j, j < m → L x j = u j) ∧
      (∀ x : U, x ^ m ∈ Subgroup.center U ∧ (x ^ m) ^ p = 1) ∧
      (∀ x y : U, x ^ m = y ^ m ↔
        (∏ j ∈ Finset.range m, L x j) = ∏ j ∈ Finset.range m, L y j) := by
  let P : (Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p))ˣ → Prop :=
    fun g => ∀ i j, j.val < i.val + 1 → (g.val-1) i j = 0
  have h1 : P 1 := by intro i j _; simp
  have hmul : ∀ g t, P g → P t → P (g*t) := by
    intro g t hg ht i j hij
    rw [Units.val_mul, multiply_edge hg ht i j (by omega), hg i j hij, ht i j hij, zero_add]
  obtain ⟨U,hU⟩ := finite_closed P h1 hmul
  let v : U → Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p) := fun x => x.val.val
  have hv : Function.Injective v := fun _ _ he => Subtype.ext (Units.ext he)
  have ht : ∀ x i j, j.val < i.val + 1 → (v x - 1) i j = 0 :=
    fun x => (hU _).mp x.property
  let L : U → ℕ → ZMod p := fun x i =>
    if hi : i < m then (v x - 1) ⟨i, by omega⟩ ⟨i+1, by omega⟩ else 0
  have hl : ∀ x (i j : Fin (m+1)), j.val = i.val + 1 → (v x - 1) i j = L x i.val := by
    intro x i j hij
    dsimp only [L]
    rw [dif_pos (show i.val < m by omega)]
    have h' : j = (⟨i.val+1, by omega⟩ : Fin (m+1)) := Fin.ext hij
    exact congrArg ((v x - 1) i) h'
  have hpow : ∀ x : U, ∀ r : ℕ, v (x ^ r) = (v x)^r := fun x r =>
    Units.val_pow_eq_pow_val x.val r
  refine ⟨U, inferInstance, inferInstance, L, matrix_class v hv rfl (fun _ _ => rfl) ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [L,hi,v]
  · intro x y i hi
    dsimp only [L]
    rw [dif_pos hi, dif_pos hi, dif_pos hi]
    exact multiply_edge (ht x) (ht y) _ _ (by simp)
  · intro u
    let M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p) :=
      Matrix.of fun i j => if j.val = i.val+1 then u i.val else 0
    have hM : ∀ i j, j.val < i.val + 1 → M i j = 0 := by
      intro i j hij
      simp [M, ne_of_lt hij]
    have hn : IsNilpotent M := ⟨m+1, Matrix.ext fun i j =>
      vanish_pow hM _ i j (by omega)⟩
    let a := hn.isUnit_add_one.unit
    have ha : a.val - 1 = M := by rw [show a.val = M+1 from hn.isUnit_add_one.unit_spec,
      add_sub_cancel_right]
    have hu : a ∈ U := (hU a).mpr fun i j hij => by rw [ha]; exact hM i j hij
    refine ⟨⟨a,hu⟩, ?_⟩
    intro i hi
    dsimp only [L,v]
    rw [dif_pos hi, ha]
    simp [M]
  · intro x
    constructor
    · apply Subgroup.mem_center_iff.mpr
      intro y
      apply hv
      change v y * v (x^m) = v (x^m) * v y
      rw [hpow]
      exact top_commutes h (ht x) (ht y)
    · apply hv
      rw [hpow, hpow, last_power h (ht x)]
      rfl
  · intro x y
    have form : ∀ t : U, ∀ i j : Fin (m+1), (v (t^m)-1) i j =
        if i.val = 0 ∧ j.val = m then ∏ r ∈ Finset.range m, L t r else 0 := by
      intro t i j
      rw [hpow, frobenius_shift h, matrix_top (ht t) (L t) (hl t)]
    constructor
    · intro he
      have hh := form x 0 (Fin.last m)
      rw [he, form y] at hh
      simpa using hh.symm
    · intro he
      apply hv
      apply sub_left_inj (a := (1 : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p))) |>.mp
      exact Matrix.ext fun i j => by rw [form, form, he]

end PowerTest

namespace PowerTest

theorem cyclic_shift {m p : ℕ} [Fact p.Prime] (hd : p ∣ m)
    (u : ZMod p → ZMod p) (i : ZMod p) :
    (∏ j ∈ Finset.range m, u (i+j)) = ∏ j ∈ Finset.range m, u (j : ZMod p) := by
  have step : ∀ b : ZMod p, (∏ j ∈ Finset.range m, u (b+1+j)) =
      ∏ j ∈ Finset.range m, u (b+j) := by
    intro b
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun j : ℕ => u (b+j))]
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro j _
        congr 1
        push_cast
        abel
      · have eq : (m : ZMod p) + 1 = 0 := by
          simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
        rw [add_right_comm, add_assoc, eq, Nat.cast_zero]
  have aux : ∀ r : ℕ, (∏ j ∈ Finset.range m, u ((r : ZMod p)+j)) =
      ∏ j ∈ Finset.range m, u (j : ZMod p) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.cast_succ, step, ih]
  simpa using aux i.val

theorem rotated_subgroup {m p : ℕ} [Fact p.Prime] {U : Type} [Group U] [Finite U]
    (L : U → ℕ → ZMod p)
    (h1 : ∀ j, j < m → L 1 j = 0)
    (hmul : ∀ x y j, j < m → L (x*y) j = L x j + L y j) :
    ∃ A : Subgroup (U ≀ᵣ Multiplicative (ZMod p)), ∀ g, g ∈ A ↔
      ∃ u : ZMod p → ZMod p, ∀ i j, j < m →
        L (g.left i) j = u (Multiplicative.toAdd i + j) := by
  refine finite_closed _ ⟨fun _ => 0, fun _ j hj => h1 j hj⟩ ?_
  rintro g t ⟨u,hu⟩ ⟨v,hv⟩
  refine ⟨fun a => u a + v (-Multiplicative.toAdd g.right + a), ?_⟩
  intro i j hj
  rw [RegularWreathProduct.mul_left, Pi.mul_apply, hmul _ _ j hj, hu _ _ hj,
    hv _ _ hj, toAdd_mul, toAdd_inv, add_assoc]

theorem rotated_powers {m p : ℕ} [Fact p.Prime] {U : Type} [Group U]
    (hd : p ∣ m) (L : U → ℕ → ZMod p)
    (he : ∀ x y : U, x ^ m = y ^ m ↔
        (∏ j ∈ Finset.range m, L x j) = ∏ j ∈ Finset.range m, L y j)
    (g : U ≀ᵣ Multiplicative (ZMod p)) (hg : ∃ u : ZMod p → ZMod p, ∀ i j, j < m →
        L (g.left i) j = u (Multiplicative.toAdd i + j))
    (i j : Multiplicative (ZMod p)) : (g.left i)^m = (g.left j)^m := by
  obtain ⟨u,hu⟩ := hg
  have aux : ∀ t, (∏ r ∈ Finset.range m, L (g.left t) r) =
      ∏ r ∈ Finset.range m, u (r : ZMod p) := by
    intro t
    rw [← cyclic_shift hd u (Multiplicative.toAdd t)]
    exact Finset.prod_congr rfl fun r hr => hu t r (Finset.mem_range.mp hr)
  exact (he _ _).mpr ((aux i).trans (aux j).symm)

theorem exponent_mod {p : ℕ} (i : Multiplicative (ZMod p)) : i ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]

theorem pulse {m p : ℕ} [Fact p.Prime] {U : Type} [Group U] (L : U → ℕ → ZMod p)
    (h1 : ∀ j, j < m → L 1 j = 0)
    (hmul : ∀ x y j, j < m → L (x*y) j = L x j + L y j)
    (x : U ≀ᵣ Multiplicative (ZMod p))
    (hx : ∀ i j, j < m → L (x.left i) j =
      if Multiplicative.toAdd i + j = 0 then 1 else 0)
    (hr : x.right = Multiplicative.ofAdd 1) (j : ℕ) (hj : j < m) :
    L ((x ^ p).left 1) j = 1 := by
  have acc : ∀ r : ℕ, L ((x ^ r).left 1) j =
      ∑ i ∈ Finset.range r, if (i : ZMod p) = (j : ZMod p) then (1 : ZMod p) else 0 := by
    intro r
    induction r with
    | zero => simp [h1 _ hj]
    | succ r ih =>
      rw [pow_succ, RegularWreathProduct.mul_left, Pi.mul_apply, hmul _ _ j hj,
        ih, wreath_right, hr, mul_one, hx _ _ hj, toAdd_inv, toAdd_pow, nsmul_eq_mul,
        show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod p)) = 1 from rfl,
        mul_one, Finset.sum_range_succ]
      simp only [neg_add_eq_zero]
  rw [acc, Finset.sum_eq_single_of_mem (j : ZMod p).val
    (Finset.mem_range.mpr (ZMod.val_lt _))]
  · simp
  · intro i hi hne
    have h : (i : ZMod p) ≠ (j : ZMod p) := by
      intro eq
      apply hne
      rw [← eq, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    exact if_neg h

theorem pulse_witness {m p : ℕ} [Fact p.Prime] {U : Type} [Group U] (L : U → ℕ → ZMod p)
    (hm : 0 < m) (h1 : ∀ j, j < m → L 1 j = 0)
    (hmul : ∀ x y j, j < m → L (x*y) j = L x j + L y j)
    (hu : ∀ u : ℕ → ZMod p, ∃ x, ∀ j, j < m → L x j = u j)
    (he : ∀ x y : U, x ^ m = y ^ m ↔
        (∏ j ∈ Finset.range m, L x j) = ∏ j ∈ Finset.range m, L y j)
    {A : Subgroup (U ≀ᵣ Multiplicative (ZMod p))} (hA : ∀ g : U ≀ᵣ Multiplicative (ZMod p), g ∈ A ↔
      ∃ u : ZMod p → ZMod p, ∀ i j, j < m →
        L (g.left i) j = u (Multiplicative.toAdd i + j)) :
    ∃ x t : A, x ^ (p*m) ≠ 1 ∧ t ^ p = 1 ∧ x.val.right = t.val.right := by
  classical
  let u : ZMod p → ZMod p := fun a => if a = 0 then 1 else 0
  choose f hf using fun i : Multiplicative (ZMod p) =>
    hu (fun j => u (Multiplicative.toAdd i + j))
  let c : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  let x : U ≀ᵣ Multiplicative (ZMod p) := ⟨f, c⟩
  let t : U ≀ᵣ Multiplicative (ZMod p) := RegularWreathProduct.inl c
  have hx : x ∈ A := (hA _).mpr ⟨u,hf⟩
  have ht : t ∈ A := (hA _).mpr ⟨fun _ => 0, fun _ j hj => h1 j hj⟩
  refine ⟨⟨x,hx⟩, ⟨t,ht⟩, ?_, ?_, rfl⟩
  · intro h
    have eq : (x ^ (p*m)).left 1 = 1 := congrArg (fun y : A => y.val.left 1) h
    have ep : (x ^ p).right = 1 := (wreath_right x _).trans (exponent_mod _)
    rw [pow_mul, wreath_left _ ep] at eq
    have e := (he ((x ^ p).left 1) 1).mp (eq.trans (one_pow _).symm)
    have hL : (∏ j ∈ Finset.range m, L ((x ^ p).left 1) j) = 1 := by
      exact Finset.prod_eq_one fun j hj =>
        pulse L h1 hmul x hf rfl j (Finset.mem_range.mp hj)
    have hR : (∏ j ∈ Finset.range m, L 1 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hm) (h1 0 hm)
    exact one_ne_zero (hL.symm.trans (e.trans hR))
  · apply Subtype.ext
    change (RegularWreathProduct.inl c : U ≀ᵣ Multiplicative (ZMod p)) ^ p = 1
    rw [← map_pow, exponent_mod, map_one]

end PowerTest

namespace PowerTest

theorem array_seed {p m : ℕ} [hp : Fact p.Prime] {a : ℕ} (h : m = p ^ a) (hd : p ∣ m) :
    ∃ (A : Type) (_ : Group A) (_ : Finite A) (b : A →* Multiplicative (ZMod p)),
      (∀ y : A, b y = 1 → y ^ m ∈ Subgroup.center A ∧ (y ^ m) ^ p = 1) ∧
      ∃ x t : A, x ^ (p*m) ≠ 1 ∧ t ^ p = 1 ∧ b x = b t := by
  have hm : 0 < m := h.symm ▸ pow_pos hp.out.pos _
  obtain ⟨U,iG,iF,L,_,h1,hmul,hu,hc,he⟩ := triangle_model h
  obtain ⟨A,hA⟩ := rotated_subgroup L h1 hmul
  let b : A →* Multiplicative (ZMod p) := RegularWreathProduct.rightHom.comp A.subtype
  refine ⟨A, inferInstance, inferInstance, b, ?_,
    pulse_witness L hm h1 hmul hu he hA⟩
  intro y hy
  change y.val.right = 1 at hy
  have hR : (y.val^m).right = 1 := by rw [wreath_right, hy, one_pow]
  have hL : ∀ i, (y.val^m).left i = (y.val.left 1)^m :=
    fun i => (wreath_left _ hy _ _).trans
      (rotated_powers hd L he y.val ((hA _).mp y.property) i 1)
  constructor
  · apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    change g.val * y.val ^ m = y.val ^ m * g.val
    apply RegularWreathProduct.ext
    · funext i
      simp only [RegularWreathProduct.mul_left, Pi.mul_apply, hL, hR, inv_one, one_mul]
      exact Subgroup.mem_center_iff.mp (hc _).1 _
    · simp [hR]
  · apply Subtype.ext
    change (y.val ^ m) ^ p = 1
    apply RegularWreathProduct.ext
    · funext i
      rw [wreath_left _ hR, hL, (hc _).2]
      rfl
    · rw [wreath_right, hR, one_pow]
      rfl

theorem extend_seed {p m r : ℕ} [hp : Fact p.Prime] {a : ℕ}
    (h : m = p ^ a) (hd : p ∣ m) (hr : ¬ p ∣ r) (k : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      hughesThompson (p*(m*r)) G ≠ ⊥ ∧ k < (hughesThompson (p*(m*r)) G).index := by
  obtain ⟨A,iG,iF,b,hc,x,t,hx,ht,hxt⟩ := array_seed h hd
  have hnew : ∀ y : A, b y = 1 → y ^ (m*r) ∈ Subgroup.center A ∧
      (y ^ (m*r)) ^ p = 1 := by
    intro y hy
    rw [pow_mul]
    refine ⟨(Subgroup.center A).pow_mem (hc y hy).1 _, ?_⟩
    rw [← pow_mul, Nat.mul_comm r, pow_mul, (hc y hy).2, one_pow]
  have hx1 : (x ^ (p*m)) ^ p = 1 := by
    rw [pow_mul]
    exact (hc (x^p) (by rw [map_pow, exponent_mod])).2
  have hx2 : x ^ (p*(m*r)) ≠ 1 := by
    rw [← Nat.mul_assoc, pow_mul, ne_eq, ← orderOf_dvd_iff_pow_eq_one, orderOf_eq_prime hx1 hx]
    exact hr
  exact amplify k b exponent_mod hnew x t hx2 (by rw [pow_mul, ht, one_pow]) hxt

theorem nonsquarefree_unbounded {n : ℕ} (hn : 0 < n) (h : ¬ Squarefree n) (k : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      hughesThompson n G ≠ ⊥ ∧ k < (hughesThompson n G).index := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hp2⟩ := h
  have hpf : Fact p.Prime := ⟨hp⟩
  have h2 := (hp.pow_dvd_iff_le_factorization hn.ne').mp (show p^2 ∣ n by rwa [sq])
  let a := n.factorization p - 1
  have hd : p ∣ p^a := dvd_pow_self _ (by dsimp [a]; omega)
  let r := n / p ^ n.factorization p
  have hr : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hn.ne'
  have he : p * (p^a * r) = n := by
    rw [← Nat.mul_assoc, ← pow_succ', show a+1 = n.factorization p by dsimp [a]; omega]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  simpa only [he] using extend_seed rfl hd hr k

theorem squarefree_of_index {n k : ℕ} (hn : 0 < n) (ht : ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) : Squarefree n := by
  by_contra h
  obtain ⟨G,iG,iF,hne,hgt⟩ := nonsquarefree_unbounded hn h k
  exact (ht G hne).not_gt hgt

end PowerTest

namespace PowerTest

theorem minimal_image {n : ℕ} {G : Type} [Group G] [Finite G]
    (φ : MulAut G) (hp : φ ^ n = 1) (hb : X n φ ≠ univ) :
    ∃ (A : Type) (_ : Group A) (_ : Finite A) (ψ : MulAut A) (f : G →* A),
      Function.Surjective f ∧ (∀ x, f (φ x) = ψ (f x)) ∧
      ψ ^ n = 1 ∧ X n ψ ≠ univ ∧
      (∀ N : Subgroup A, N.Normal → N.map ψ.toMonoidHom = N → N ≠ ⊥ →
      ∀ x : A, ((List.range n).map fun i => (ψ ^ i) x).prod ∈ N) := by
  classical
  have h : ∃ r : ℕ, ∃ (A : Type) (_ : Group A) (_ : Finite A) (ψ : MulAut A) (f : G →* A),
      Function.Surjective f ∧ (∀ x, f (φ x) = ψ (f x)) ∧
      ψ ^ n = 1 ∧ X n ψ ≠ univ ∧ Nat.card A = r :=
    ⟨_, G, inferInstance, inferInstance, φ, MonoidHom.id G, Function.surjective_id,
      fun _ => rfl, hp, hb, rfl⟩
  obtain ⟨A,iA,iF,ψ,f,hf,ht,hn,he,hsize⟩ := Nat.find_spec h
  refine ⟨A,iA,iF,ψ,f,hf,ht,hn,he,?_⟩
  intro N hN hs hne x
  let q := QuotientGroup.mk' N
  let θ : MulAut (A ⧸ N) := QuotientGroup.congr N N ψ hs
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have ht' : ∀ y, q (ψ y) = θ (q y) := fun _ => rfl
  have hθ : θ ^ n = 1 := by
    ext z
    obtain ⟨y,rfl⟩ := hq z
    rw [← transport_power q ht', hn]
    rfl
  have hall : X n θ = univ := by
    by_contra hc
    have hl : Nat.find h ≤ Nat.card (A ⧸ N) := Nat.find_min' h
      ⟨_, inferInstance, inferInstance, θ, q.comp f, hq.comp hf,
        fun y => by rw [MonoidHom.comp_apply, ht, ht']; rfl, hθ,hc,rfl⟩
    exact (smaller_quotient N hne).not_ge (hsize ▸ hl)
  have hzero : q (((List.range n).map fun i => (ψ ^ i) x).prod) = 1 := by
    rw [transport_norm q ht']
    exact show q x ∈ X n θ by rw [hall]; exact mem_univ _
  exact (QuotientGroup.eq_one_iff _).mp hzero

theorem exists_failure {n : ℕ} {G : Type} [Group G] {φ : MulAut G}
    (h : X n φ ≠ univ) :
    ∃ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1 := by
  by_contra! hall
  exact h (eq_univ_of_forall hall)

theorem inherit_gap {n L : ℕ} {G : Type} [Group G] [Finite G]
    (φ : MulAut G) (hp : φ ^ n = 1) (hb : X n φ ≠ univ)
    (core : ∀ (A : Type) [Group A] [Finite A] (ψ : MulAut A) (f : G →* A),
      Function.Surjective f → (∀ x, f (φ x) = ψ (f x)) →
      ψ ^ n = 1 → X n ψ ≠ univ →
      (∀ N : Subgroup A, N.Normal → N.map ψ.toMonoidHom = N → N ≠ ⊥ →
      ∀ x : A, ((List.range n).map fun i => (ψ ^ i) x).prod ∈ N) →
      Nat.card A ≤ L * Nat.card ((X n ψ)ᶜ : Set A)) :
    Nat.card G ≤ L * Nat.card ((X n φ)ᶜ : Set G) := by
  obtain ⟨A,iA,iF,ψ,f,hf,ht,hn,he,hm⟩ := minimal_image φ hp hb
  exact pull_norm f hf ht (core A ψ f hf ht hn he hm)

end PowerTest

namespace PowerTest

theorem product_step {G : Type} [Group G] (φ : MulAut G) (n : ℕ) (x : G) :
    ((List.range (n+1)).map fun i => (φ ^ i) x).prod = ((List.range n).map fun i => (φ ^ i) x).prod * (φ ^ n) x := by
  simp [List.range_succ]

theorem center_aut {G : Type} [Group G] (φ : MulAut G)
    {z : G} (h : z ∈ Subgroup.center G) : φ z ∈ Subgroup.center G := by
  have ht := Subgroup.mem_map_of_mem φ.toMonoidHom h
  rw [Subgroup.characteristic_iff_map_eq.mp Subgroup.centerCharacteristic φ] at ht
  exact ht

theorem center_product {G : Type} [Group G] (φ : MulAut G) (n : ℕ) (x z : G)
    (hz : z ∈ Subgroup.center G) :
    ((List.range n).map fun i => (φ ^ i) (x*z)).prod = ((List.range n).map fun i => (φ ^ i) x).prod * ((List.range n).map fun i => (φ ^ i) z).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [product_step, ih, map_mul, product_step, product_step]
    have h : ((List.range n).map fun i => (φ ^ i) z).prod ∈ Subgroup.center G := by
      apply Subgroup.list_prod_mem
      intro y hy
      obtain ⟨i,-,rfl⟩ := List.mem_map.mp hy
      exact center_aut _ hz
    rw [mul_assoc, ← mul_assoc ((List.range n).map fun i => (φ ^ i) z).prod,
      ← Subgroup.mem_center_iff.mp h, mul_assoc, mul_assoc]

theorem central_translation {G : Type} [Group G] [Finite G] {n : ℕ} (φ : MulAut G)
    (z : G) (hz : z ∈ Subgroup.center G) (hb : ((List.range n).map fun i => (φ ^ i) z).prod ≠ 1) :
    Nat.card G ≤ 2 * Nat.card ((X n φ)ᶜ : Set G) := by
  have h : ∀ x, x ∈ X n φ → x*z ∈ (X n φ)ᶜ := by
    intro x hx hg
    change ((List.range n).map fun i => (φ ^ i) x).prod = 1 at hx
    change ((List.range n).map fun i => (φ ^ i) (x*z)).prod = 1 at hg
    rw [center_product φ n x z hz, hx, one_mul] at hg
    exact hb hg
  let t : X n φ → ((X n φ)ᶜ : Set G) := fun x => ⟨x.val*z,h _ x.property⟩
  have hi : Function.Injective t := fun x y he =>
    Subtype.ext (mul_right_cancel (show x.val*z = y.val*z from congrArg Subtype.val he))
  have hs := split_card (X n φ)
  have ht := Nat.card_le_card_of_injective t hi
  omega

theorem central_image {G : Type} [Group G] {n : ℕ} {φ : MulAut G}
    (h : ∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ →
      ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ N)
    (hc : Subgroup.center G ≠ ⊥) : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.center G :=
  h _ inferInstance
    (Subgroup.characteristic_iff_map_eq.mp Subgroup.centerCharacteristic φ) hc

end PowerTest

namespace PowerTest

theorem iterate_inner {G : Type} [Group G] (φ : MulAut G) (t : G) (n : ℕ) :
    (MulAut.conj t * φ) ^ n =
      MulAut.conj ((List.range n).map fun i => (φ ^ i) t).prod * φ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, product_step, pow_succ]
    ext x
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

theorem twist_formula {G : Type} [Group G] (φ : MulAut G) (t x : G) (n : ℕ) :
    ((List.range n).map fun i => ((MulAut.conj t * φ) ^ i) x).prod * ((List.range n).map fun i => (φ ^ i) t).prod = ((List.range n).map fun i => (φ ^ i) (x*t)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [product_step, product_step φ _ t, product_step φ _ (x*t), iterate_inner,
      MulAut.mul_apply, MulAut.conj_apply, map_mul, ← ih]
    group

end PowerTest

namespace PowerTest

theorem normal_central {G : Type} [Group G] (N : Subgroup G) (hl : N ≤ Subgroup.center G) :
    N.Normal := by
  constructor
  intro x hx g
  rw [Subgroup.mem_center_iff.mp (hl hx), mul_inv_cancel_right]
  exact hx

theorem central_surjection {G A : Type} [Group G] [Group A] (q : G →* A)
    (hq : Function.Surjective q) {x : G} (hx : x ∈ Subgroup.center G) :
    q x ∈ Subgroup.center A := by
  apply Subgroup.mem_center_iff.mpr
  intro a
  obtain ⟨b,rfl⟩ := hq a
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx]

end PowerTest

namespace PowerTest

theorem shift_gap {G : Type} [Group G] [Finite G] (t : G) (S : Set G)
    {L : ℕ} (hl : Nat.card G ≤ L * Nat.card (({x : G | x*t ∈ S} : Set G)ᶜ : Set G)) :
    Nat.card G ≤ L * Nat.card (Sᶜ : Set G) := by
  let f : (({x : G | x*t ∈ S} : Set G)ᶜ : Set G) → (Sᶜ : Set G) :=
    fun x => ⟨x.val*t,x.property⟩
  exact hl.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f (fun x y e =>
    Subtype.ext (mul_right_cancel (show x.val*t = y.val*t from congrArg Subtype.val e)))))

end PowerTest

namespace PowerTest

theorem fixed_product {G : Type} [Group G] {φ : MulAut G} (n : ℕ) {x : G} (h : φ x = x) :
    ((List.range n).map fun i => (φ ^ i) x).prod = x ^ n := by
  have hi : ∀ i : ℕ, (φ ^ i) x = x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', MulAut.mul_apply, ih, h]
  simp only [hi, List.map_const', List.prod_replicate, List.length_range]

theorem norm_fixed {G : Type} [Group G] {φ : MulAut G} {n : ℕ} (h : φ ^ n = 1)
    (x : G) (hc : ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.center G) :
    φ ((List.range n).map fun i => (φ ^ i) x).prod = ((List.range n).map fun i => (φ ^ i) x).prod := by
  have eq : x * φ ((List.range n).map fun i => (φ ^ i) x).prod = ((List.range (n+1)).map fun i => (φ ^ i) x).prod := by
    rw [map_list_prod, List.map_map, List.range_succ_eq_map, List.map_cons,
      List.prod_cons, List.map_map]
    change x * _ = x * _
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, pow_succ', MulAut.mul_apply]
  rw [product_step, h, MulAut.one_apply, ← Subgroup.mem_center_iff.mp hc] at eq
  exact mul_left_cancel eq

theorem fixed_prime {G : Type} [Group G] [Finite G] {n : ℕ} {φ : MulAut G}
    (hp : φ ^ n = 1) (hb : X n φ ≠ univ) (hc : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.center G)
    (hs : ∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ →
      ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ N)
    (hk : ∀ z : G, z ∈ Subgroup.center G → ((List.range n).map fun i => (φ ^ i) z).prod = 1) :
    ∃ (p : ℕ) (z : G), p.Prime ∧ p ∣ n ∧ orderOf z = p ∧
      z ∈ Subgroup.center G ∧ φ z = z ∧ (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → z ∈ N) ∧
      (∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.zpowers z) := by
  obtain ⟨x,hx⟩ := exists_failure hb
  let y := ((List.range n).map fun i => (φ ^ i) x).prod
  obtain ⟨p,hpr,hd⟩ := Nat.exists_prime_and_dvd (show orderOf y ≠ 1 from
    fun h => hx (orderOf_eq_one_iff.mp h))
  let z := y ^ (orderOf y / p)
  have he : orderOf z = p := orderOf_pow_orderOf_div (orderOf_pos y).ne' hd
  have hz : z ∈ Subgroup.center G := (Subgroup.center G).pow_mem (hc x) _
  have hf : φ z = z := by
    dsimp only [z]
    rw [map_pow, show φ y = y from norm_fixed hp x (hc x)]
  have hd' : p ∣ n := by
    rw [← he, orderOf_dvd_iff_pow_eq_one, ← fixed_product n hf]
    exact hk z hz
  have hm : ∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → z ∈ N :=
    fun N hN ht hne => N.pow_mem (hs N hN ht hne x) _
  have hne : z ≠ 1 := by
    intro h
    exact hpr.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr h))
  have hfix : φ.toMonoidHom z = z := hf
  exact ⟨p,z,hpr,hd',he,hz,hf,hm,hs (Subgroup.zpowers z)
    (normal_central _ (Subgroup.zpowers_le.mpr hz))
    (by rw [MonoidHom.map_zpowers, hfix]) (Subgroup.zpowers_ne_bot.mpr hne)⟩

theorem prime_line {G : Type} [Group G] [Finite G] {n p : ℕ} {φ : MulAut G} {z : G}
    (hsq : Squarefree n) (hp : p.Prime) (hd : p ∣ n) (ho : orderOf z = p)
    (hs : ∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → z ∈ N)
    (hk : ∀ z : G, z ∈ Subgroup.center G → ((List.range n).map fun i => (φ ^ i) z).prod = 1) :
    ∀ x : G, x ∈ Subgroup.center G → φ x = x → x ∈ Subgroup.zpowers z := by
  intro x hx hf
  have sub : ∀ r : ℕ, x ^ r ≠ 1 → Subgroup.zpowers z ≤ Subgroup.zpowers (x ^ r) := by
    intro r hr
    have hfix : φ.toMonoidHom (x ^ r) = x ^ r := by
      change φ (x ^ r) = _
      rw [map_pow, hf]
    exact Subgroup.zpowers_le.mpr (hs _
      (normal_central _ (Subgroup.zpowers_le.mpr ((Subgroup.center G).pow_mem hx _)))
      (by rw [MonoidHom.map_zpowers, hfix]) (Subgroup.zpowers_ne_bot.mpr hr))
  have he : x ^ p = 1 := by
    by_contra h
    obtain ⟨r,hr⟩ := hd
    have hu : (x ^ p) ^ r = 1 := by
      rw [← pow_mul, ← hr, ← fixed_product n hf]
      exact hk x hx
    have hv : z ^ r = 1 := by
      obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (sub p h (Subgroup.mem_zpowers z))
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
    have hd' : p ∣ r := ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hv
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
      (by rw [hr]; exact mul_dvd_mul_left _ hd')
  by_cases h : x = 1
  · exact h.symm ▸ (Subgroup.zpowers z).one_mem
  have hp' : Fact p.Prime := ⟨hp⟩
  have hl : Subgroup.zpowers z ≤ Subgroup.zpowers x := by
    simpa using sub 1 (by simpa using h)
  have hh : Subgroup.zpowers z = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge hl (by
      rw [Nat.card_zpowers, Nat.card_zpowers, ho, orderOf_eq_prime he h])
  rw [hh]
  exact Subgroup.mem_zpowers _

end PowerTest

namespace PowerTest

theorem projected_tests (rb : ∀ e d : ℕ, 0 < e → ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K]
      (f : Option (Fin d) → K), (∀ y : K, y ^ e = 1) →
      Nat.card (Subgroup.closure (range f)) ≤ B)
    {n k : ℕ} (hn : 0 < n) (ht : ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) :
    ∃ L : ℕ, 0 < L ∧ ∀ (q : ℕ) [Fact q.Prime] (G Q : Type) [Group G] [Finite G] [Group Q] [Finite Q]
      (π : G →* Q), Function.Surjective π → IsPGroup q Q → q ∣ n →
      (∀ y : G, y ^ (n*n) = 1) → (∃ y : G, π y = 1 ∧ y ^ n ≠ 1) →
      Nat.card Q ≤ L * Nat.card {v : Q | ∃ y : G, π y = v ∧ y ^ n ≠ 1} := by
  obtain ⟨B,hb⟩ := rb (n*n) (k+1) (Nat.mul_pos hn hn)
  obtain ⟨L,hL,hcover⟩ := finite_tests (k+1) B
  refine ⟨L,hL,?_⟩
  rintro q hq G Q iG fG iQ fQ π hs hQ hd hexp ⟨b,hb1,hbad⟩
  choose u hu using hs
  apply hcover q Q hQ 1
  intro x
  obtain ⟨w,i,hl,hc,hw⟩ := short_test hd ht hb hexp b hbad (u ∘ x)
  refine ⟨w,i,hl,hc,_,?_,hw⟩
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro (_ | j) _
  · exact hb1
  · exact hu _

theorem fiber_estimate {G Q : Type} [Group G] [Finite G] [Group Q] [Finite Q]
    (π : G →* Q) (hs : Function.Surjective π) (S : Set G) (T : Set Q)
    {L M : ℕ} (hT : Nat.card Q ≤ L * Nat.card T)
    (hS : ∀ v ∈ T, Nat.card π.ker ≤ M * Nat.card {x : G | π x = v ∧ x ∈ S}) :
    Nat.card G ≤ L * M * Nat.card S := by
  classical
  have hu : ∀ v : T, ∃ f : π.ker → Fin M × {x : G | π x = v.val ∧ x ∈ S},
      Function.Injective f := by
    intro v
    let := Fintype.ofFinite π.ker
    let := Fintype.ofFinite {x : G | π x = v.val ∧ x ∈ S}
    have h : Nat.card π.ker ≤ Nat.card (Fin M × {x : G | π x = v.val ∧ x ∈ S}) := by
      rw [Nat.card_prod, Nat.card_fin]
      exact hS _ v.property
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨e,e.injective⟩
  choose f hf using hu
  let g : T × π.ker → Fin M × S := fun x =>
    ((f x.1 x.2).1, ⟨(f x.1 x.2).2.val,(f x.1 x.2).2.property.2⟩)
  have hi : Function.Injective g := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have he : (f a x).2.val = (f b y).2.val := congrArg (fun t => t.2.val) e
    have hab : a = b := Subtype.ext
      ((f a x).2.property.1.symm.trans ((congrArg π he).trans (f b y).2.property.1))
    subst b
    have he' : (f a x).1 = (f a y).1 := congrArg (fun t => t.1) e
    have hxy := hf a (show f a x = f a y from Prod.ext he' (Subtype.ext he))
    rw [hxy]
  have h := Nat.card_le_card_of_injective g hi
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at h
  rw [← π.ker.index_mul_card, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]
  refine (Nat.mul_le_mul_right _ hT).trans ?_
  rw [Nat.mul_assoc, Nat.mul_assoc L M]
  exact Nat.mul_le_mul_left _ h

end PowerTest

namespace PowerTest

theorem equal_conjugates {G : Type} [Group G] {s u v : G}
    (h : MulAut.conj u s = MulAut.conj v s) : Commute (u⁻¹ * v) s := by
  have h' : s = MulAut.conj (u⁻¹*v) s := by
    rw [map_mul, MulAut.mul_apply, ← h, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, MulAut.one_apply]
  rw [MulAut.conj_apply] at h'
  exact (eq_mul_inv_iff_mul_eq.mp h').symm

theorem coset_count {n a M : ℕ} {G Q : Type} [Group G] [Finite G] [Group Q]
    (π : G →* Q) (t : G) (hn : t ^ n = 1) (ht : t ^ a = t)
    (hk : ∀ y : G, π y = 1 → y ^ a = 1)
    (C : Subgroup π.ker) (hC : ∀ u : π.ker, u ∈ C ↔ Commute u.val t)
    (hg : Nat.card C ≤ M * Nat.card {x : C | x ^ n ≠ 1}) :
    Nat.card π.ker ≤ M * Nat.card {x : G | π x = π t ∧ x ^ n ≠ 1} := by
  classical
  let r : (π.ker ⧸ C) → G := fun u => u.out.val
  let S := {x : C | x ^ n ≠ 1}
  let T := {x : G | π x = π t ∧ x ^ n ≠ 1}
  let s : S → G := fun x => x.val.val.val
  have hs : ∀ x : S, Commute (s x) t := fun x => (hC _).mp x.val.property
  have hπ : ∀ x : S, π (s x) = 1 := fun x => x.val.val.property
  have hπ' : ∀ u, π (r u) = 1 := fun u => u.out.property
  have hf : ∀ u (x : S), MulAut.conj (r u) (s x*t) ∈ T := by
    intro u x
    constructor
    · rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_inv, hπ', hπ]
      simp
    · intro he
      rw [← map_pow, (hs x).mul_pow, hn, mul_one] at he
      have h := (MulAut.conj (r u)).injective (he.trans (map_one _).symm)
      exact x.property (Subtype.ext (Subtype.ext h))
  let f : (π.ker ⧸ C) × S → T := fun v => ⟨_,hf v.1 v.2⟩
  have recover : ∀ u (x : S), (MulAut.conj (r u) (s x*t)) ^ a =
      MulAut.conj (r u) t := by
    intro u x
    rw [← map_pow, (hs x).mul_pow, hk _ (hπ x), ht, one_mul]
  have hi : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ e
    have he : MulAut.conj (r u) (s x*t) = MulAut.conj (r v) (s y*t) :=
      congrArg Subtype.val e
    have hconj := (recover u x).symm.trans ((congrArg (fun z => z ^ a) he).trans (recover v y))
    have hu : u.out⁻¹ * v.out ∈ C := (hC _).mpr (equal_conjugates hconj)
    have huv : u = v := by
      have h := QuotientGroup.eq.mpr hu
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h
    subst v
    have hxy : x = y := Subtype.ext (Subtype.ext (Subtype.ext
      (mul_right_cancel ((MulAut.conj (r u)).injective he))))
    rw [hxy]
  have hi' := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at hi'
  rw [← C.index_mul_card, C.index_eq_card]
  refine (Nat.mul_le_mul_left _ hg).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hi'

theorem power_multiple {G : Type} [Group G] {x : G} {i j : ℕ}
    (h : x ^ i = 1) (hd : i ∣ j) : x ^ j = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans hd)

theorem remove_prime {G : Type} [Group G] {x : G} {q d e : ℕ}
    (hd : x ^ d = 1) (he : x ^ e = 1) (hq : q ∣ e) (hc : q.Coprime d) :
    x ^ (e/q) = 1 := by
  have he' : orderOf x ∣ q*(e/q) := by
    rw [Nat.mul_div_cancel' hq]
    exact orderOf_dvd_iff_pow_eq_one.mpr he
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((hc.coprime_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hd)).symm.dvd_of_dvd_mul_left he')

theorem central_fiber {n e q d M : ℕ} {G Q : Type} [Group G] [Finite G] [Group Q]
    (π : G →* Q) (hQ : ∀ i : Q, i ^ q = 1) (hq : q.Prime) (hn : q ∣ n)
    (hc : q.Coprime d) (hg : ∀ x : G, x ^ (q*d) = 1)
    (hd : ∀ x : G, π x = 1 → x ^ d = 1)
    (he : ∀ x : G, x ^ e = 1) (hqe : q ∣ e)
    (hz : ∀ x : G, x ^ n ∈ Subgroup.center G)
    (hs : ∀ x : G, x ^ n ≠ 1 → (x^q)^n ≠ 1)
    (allSmall : ∀ (A : Type) [Group A] [Finite A], (∀ x : A, x ^ n ∈ Subgroup.center A) →
      (∀ x : A, x ^ (e/q) = 1) → (∃ x : A, x ^ n ≠ 1) →
      Nat.card A ≤ M * Nat.card {x : A | x ^ n ≠ 1})
    (g : G) (hbad : g ^ n ≠ 1) :
    Nat.card π.ker ≤ M * Nat.card {x : G | π x = π g ∧ x ^ n ≠ 1} := by
  let a := d ^ (q-1)
  have hda : d ∣ a := dvd_pow_self _ (by have := hq.two_le; omega)
  have ha : a ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hq hc.symm
  let t := g ^ a
  have hπ : π t = π g := by
    rw [show t = g^a from rfl, map_pow, pow_eq_pow_of_modEq ha (hQ _), pow_one]
  have ht : t ^ q = 1 := by
    dsimp only [t]
    rw [← pow_mul, Nat.mul_comm]
    exact power_multiple (hg g) (mul_dvd_mul_left _ hda)
  let C := (Subgroup.centralizer {t}).comap π.ker.subtype
  have hC : ∀ u : π.ker, u ∈ C ↔ Commute u.val t := fun _ =>
    Subgroup.mem_centralizer_singleton_iff
  have hgq : g^q ∈ π.ker := MonoidHom.mem_ker.mpr (by rw [map_pow, hQ])
  have hx : (⟨g^q,hgq⟩ : π.ker) ∈ C := (hC _).mpr ((Commute.refl g).pow_pow q a)
  have hb : ∃ x : C, x ^ n ≠ 1 := by
    refine ⟨⟨_,hx⟩, fun h => hs g hbad ?_⟩
    exact congrArg (fun z : C => z.val.val) h
  rw [← hπ]
  refine coset_count π t (power_multiple ht hn) (show t ^ a = t from
    (pow_eq_pow_of_modEq ha ht).trans (pow_one _)) (fun y hy => power_multiple (hd y hy) hda)
    C hC (allSmall C ?_ ?_ hb)
  · intro x
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp (hz x.val.val) y.val.val))
  · intro x
    exact Subtype.ext (Subtype.ext
      (remove_prime (hd x.val.val x.val.property) (he _) hqe hc))

end PowerTest

namespace PowerTest

theorem hall_numbers {p q n : ℕ} (hsq : Squarefree n) (hp : p.Prime)
    (hq : q.Prime) (hne : q ≠ p) (hd : q ∣ n) :
    q.Coprime ((n/q)*p) ∧ q*((n/q)*p) = n*p := by
  have h1 : ¬ q ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim hq.ne_one hne
  have h2 : ¬ q ∣ (n/q) := by
    intro h
    apply Nat.squarefree_iff_prime_squarefree.mp hsq q hq
    exact (mul_dvd_mul_left q h).trans (Nat.mul_div_cancel' hd).dvd
  exact ⟨(hq.coprime_iff_not_dvd.mpr h2).mul_right (hq.coprime_iff_not_dvd.mpr h1),
    by rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd]⟩

theorem hall_data {p q n e : ℕ} {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hnt : K ≠ ⊤) (hQ : IsPGroup q (G ⧸ K))
    (hk : ¬ q ∣ Nat.card K) (hsq : Squarefree n) (hp : p.Prime)
    (hq : q.Prime) (hne : q ≠ p) (hd : q ∣ n)
    (hexp : ∀ x : G, (x ^ n) ^ p = 1) (he : ∀ x : G, x ^ e = 1) :
    q ∣ e ∧ (∀ i : G ⧸ K, i ^ q = 1) ∧
      (∀ x : G, QuotientGroup.mk' K x = 1 → x ^ ((n/q)*p) = 1) ∧
      (∀ x : G, x ^ n ≠ 1 → (x^q)^n ≠ 1) := by
  have hq' : Fact q.Prime := ⟨hq⟩
  obtain ⟨hc,hnd⟩ := hall_numbers hsq hp hq hne hd
  have hu : ∀ x : G, x ^ (q*((n/q)*p)) = 1 := by
    intro x
    rw [hnd, pow_mul, hexp]
  have hqexp : ∀ i : G ⧸ K, i ^ q = 1 := by
    intro i
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K i
    have h := congrArg (QuotientGroup.mk' K) (hu x)
    rw [map_pow, pow_mul, map_one] at h
    apply (hQ.powEquiv hc).injective
    rw [IsPGroup.powEquiv_apply, IsPGroup.powEquiv_apply, one_pow]
    exact h
  refine ⟨?_,hqexp,?_,?_⟩
  · obtain ⟨x,hx⟩ : ∃ x : G, x ∉ K := by
      by_contra! hall
      exact hnt (top_unique fun x _ => hall x)
    have hne' : QuotientGroup.mk' K x ≠ 1 :=
      fun h => hx ((QuotientGroup.eq_one_iff _).mp h)
    rw [← orderOf_eq_prime (hqexp _) hne', orderOf_dvd_iff_pow_eq_one,
      ← map_pow, he, map_one]
  · intro x hx
    let y : K := ⟨x,(QuotientGroup.eq_one_iff _).mp hx⟩
    have ht : orderOf y ∣ q*((n/q)*p) :=
      orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext (hu x))
    have hcop := (hq.coprime_iff_not_dvd.mpr hk).coprime_dvd_right (orderOf_dvd_natCard y)
    have hv := orderOf_dvd_iff_pow_eq_one.mp (hcop.symm.dvd_of_dvd_mul_left ht)
    exact congrArg Subtype.val hv
  · intro x hbad h
    rw [← pow_mul, Nat.mul_comm, pow_mul] at h
    have hdq := orderOf_dvd_iff_pow_eq_one.mpr h
    have hdp := orderOf_dvd_iff_pow_eq_one.mpr (hexp x)
    rcases (Nat.dvd_prime hq).mp hdq with h1 | h1
    · exact hbad (orderOf_eq_one_iff.mp h1)
    · exact (hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_right (dvd_mul_left p (n/q)))) (h1 ▸ hdp)

theorem hall_descent {n L M e p : ℕ} {G : Type} [Group G] [Finite G]
    (hsq : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    (hexp : ∀ x : G, (x ^ n) ^ p = 1) (he : ∀ x : G, x ^ e = 1)
    (hz : ∀ x : G, x ^ n ∈ Subgroup.center G) (hb : ∃ x : G, x ^ n ≠ 1)
    (ht : ∀ (q : ℕ) [Fact q.Prime] (G Q : Type) [Group G] [Finite G] [Group Q] [Finite Q]
      (π : G →* Q), Function.Surjective π → IsPGroup q Q → q ∣ n →
      (∀ y : G, y ^ (n*n) = 1) → (∃ y : G, π y = 1 ∧ y ^ n ≠ 1) →
      Nat.card Q ≤ L * Nat.card {v : Q | ∃ y : G, π y = v ∧ y ^ n ≠ 1})
    (hhall : ∃ (q : ℕ) (K : Subgroup G) (_ : K.Normal), q.Prime ∧ q ∣ n ∧ q ≠ p ∧
        K ≠ ⊤ ∧ IsPGroup q (G ⧸ K) ∧ ¬ q ∣ Nat.card K)
    (ih : ∀ q : ℕ, q.Prime → q ∣ e → ∀ (A : Type) [Group A] [Finite A], (∀ x : A, x ^ n ∈ Subgroup.center A) →
      (∀ x : A, x ^ (e/q) = 1) → (∃ x : A, x ^ n ≠ 1) →
      Nat.card A ≤ M * Nat.card {x : A | x ^ n ≠ 1}) :
    Nat.card G ≤ L * M * Nat.card {x : G | x ^ n ≠ 1} := by
  obtain ⟨q,K,hN,hq,hqn,hne,hnt,hQ,hk⟩ := hhall
  obtain ⟨hqe,hqexp,hkexp,hgood⟩ := hall_data K hnt hQ hk hsq hp hq hne hqn hexp he
  let π := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hq' : Fact q.Prime := ⟨hq⟩
  have hn : ∀ x : G, x ^ (n*n) = 1 := by
    intro x
    rw [pow_mul]
    exact power_multiple (hexp x) hd
  obtain ⟨b,hb⟩ := hb
  have hT := ht q G (G ⧸ K) π hπ hQ hqn hn
    ⟨b^q, by rw [map_pow, hqexp], hgood b hb⟩
  refine fiber_estimate π hπ _ _ hT ?_
  rintro _ ⟨g,rfl,hbad⟩
  obtain ⟨hc,hm⟩ := hall_numbers hsq hp hq hne hqn
  have hg : ∀ x : G, x ^ (q*((n/q)*p)) = 1 := by
    intro x
    rw [hm, pow_mul, hexp]
  exact central_fiber π hqexp hq hqn hc hg hkexp he hqe hz hgood (ih q hq hqe) g hbad

end PowerTest

namespace PowerTest

theorem plain_power {G : Type} [Group G] (x : G) (n : ℕ) :
    ((List.range n).map fun i => ((1 : MulAut G) ^ i) x).prod = x ^ n :=
  fixed_product n (show (1 : MulAut G) x = x from rfl)

theorem ordinary_set {G : Type} [Group G] (n : ℕ) :
    ((X n (1 : MulAut G))ᶜ : Set G) = {x : G | x ^ n ≠ 1} := by
  ext x
  simp only [X, mem_compl_iff, mem_ofPred_eq, plain_power, ne_eq]

theorem scale_bound {a b l r : ℕ} (h : a ≤ l*b) (hl : l ≤ r) :
    a ≤ r*b := h.trans (Nat.mul_le_mul_right _ hl)

theorem ordinary_transfer {n L : ℕ} (hsq : Squarefree n) (hL : 2 ≤ L)
    {G : Type} [Group G] [Finite G] (hz : ∀ x : G, x ^ n ∈ Subgroup.center G)
    (hb : ∃ x : G, x ^ n ≠ 1)
    (hd : ∀ (A : Type) [Group A] [Finite A] (f : G →* A), Function.Surjective f →
      ∀ (p : ℕ) (z : A), p.Prime → p ∣ n → orderOf z = p →
      Subgroup.center A = Subgroup.zpowers z →
      (∀ N : Subgroup A, N.Normal → N ≠ ⊥ → z ∈ N) →
      (∀ x : A, x ^ n ∈ Subgroup.center A) → (∀ x : A, (x ^ n) ^ p = 1) →
      (∃ x : A, x ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {x : A | x ^ n ≠ 1}) :
    Nat.card G ≤ L * Nat.card {x : G | x ^ n ≠ 1} := by
  have he : X n (1 : MulAut G) ≠ univ := by
    intro hall
    obtain ⟨x,hx⟩ := hb
    have hm : x ∈ X n (1 : MulAut G) := by rw [hall]; exact mem_univ _
    exact hx ((plain_power x n).symm.trans hm)
  rw [← ordinary_set]
  refine inherit_gap _ (one_pow _) he ?_
  intro A iA fA ψ f hf ht hp he' hs
  have eq : ψ = 1 := by
    ext x
    obtain ⟨g,rfl⟩ := hf x
    exact (ht g).symm
  subst ψ
  have hc : ∀ y : A, ((List.range n).map fun i => ((1 : MulAut A) ^ i) y).prod ∈
      Subgroup.center A := by
    intro y
    obtain ⟨g,rfl⟩ := hf y
    rw [plain_power, ← map_pow]
    exact central_surjection f hf (hz g)
  by_cases hk : ∀ z : A, z ∈ Subgroup.center A →
      ((List.range n).map fun i => ((1 : MulAut A) ^ i) z).prod = 1
  · obtain ⟨p,z,hpr,hpn,ho,hz',-,hm,-⟩ := fixed_prime hp he' hc hs hk
    have hl := prime_line hsq hpr hpn ho hm hk
    have hc' : Subgroup.center A = Subgroup.zpowers z :=
      le_antisymm (fun x hx => hl x hx rfl) (Subgroup.zpowers_le.mpr hz')
    have soc : ∀ N : Subgroup A, N.Normal → N ≠ ⊥ → z ∈ N := by
      intro N hN hne
      apply hm N hN _ hne
      exact Subgroup.map_id N
    have hxp : ∀ x : A, x ^ n ∈ Subgroup.center A := by simpa only [plain_power] using hc
    have hn : ∀ x : A, (x ^ n) ^ p = 1 := by
      intro x
      have h := hxp x
      rw [hc'] at h
      obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp h
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← ho, pow_orderOf_eq_one, one_zpow]
    rw [ordinary_set]
    refine hd A f hf p z hpr hpn ho hc' soc hxp hn ?_
    simpa only [plain_power] using exists_failure he'
  · push Not at hk
    obtain ⟨z,hz',hb'⟩ := hk
    exact scale_bound (central_translation _ z hz' hb') hL

theorem failure_order {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime) (hpn : p ∣ n)
    {G : Type} [Group G] {x : G} (he : (x^n)^p = 1) :
    x ^ n ≠ 1 ↔ p*p ∣ orderOf x := by
  have hd : orderOf x ∣ n*p := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul, he])
  rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hn
    have hx : p ∣ orderOf x := by
      by_contra h
      exact hn ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd)
    obtain ⟨r,hr⟩ := hx
    rw [hr, Nat.mul_comm n] at hd
    have h := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    rw [hr] at hn ⊢
    by_contra hne
    have hpr : ¬ p ∣ r := fun h' => hne (mul_dvd_mul_left _ h')
    have hrn : r ∣ p*(n/p) := (Nat.mul_div_cancel' hpn).symm ▸ h
    have hd' := (hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left hrn
    exact hn ((mul_dvd_mul_left _ hd').trans (Nat.mul_div_cancel' hpn).dvd)
  · exact fun h h' => Nat.squarefree_iff_prime_squarefree.mp hsq p hp (h.trans h')

theorem prime_power_description {p : ℕ} {G : Type} [Group G]
    (hp : p.Prime) (h : ∀ x : G, (x ^ p) ^ p = 1) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  refine ⟨p,hp,fun x => ⟨2,?_⟩⟩
  rw [sq, pow_mul, h]

end PowerTest

namespace PowerTest

theorem central_descent {n P L M B : ℕ} (hsq : Squarefree n) (hB : 2 ≤ B)
    (hpB : P ≤ B) (hlB : L ≤ B) (hmB : M ≤ B)
    (hp : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
      IsPGroup p G → (∀ y : G, y ^ (n*n) = 1) →
      (∃ b : G, b ^ n ≠ 1) → Nat.card G ≤ P * Nat.card {y : G | y ^ n ≠ 1})
    (ht : ∀ (q : ℕ) [Fact q.Prime] (G Q : Type) [Group G] [Finite G] [Group Q] [Finite Q]
      (π : G →* Q), Function.Surjective π → IsPGroup q Q → q ∣ n →
      (∀ y : G, y ^ (n*n) = 1) → (∃ y : G, π y = 1 ∧ y ^ n ≠ 1) →
      Nat.card Q ≤ L * Nat.card {v : Q | ∃ y : G, π y = v ∧ y ^ n ≠ 1})
    (hm : ¬ n.Prime → ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (z : G),
      p.Prime → p ∣ n → orderOf z = p →
      Subgroup.center G = Subgroup.zpowers z →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → z ∈ N) →
      (∀ x : G, x ^ n ∈ Subgroup.center G) →
      (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) →
      (¬ ∃ (q : ℕ) (K : Subgroup G) (_ : K.Normal), q.Prime ∧ q ∣ n ∧ q ≠ p ∧
        K ≠ ⊤ ∧ IsPGroup q (G ⧸ K) ∧ ¬ q ∣ Nat.card K) →
      (∃ x : G, p*p ∣ orderOf x) →
      Nat.card G ≤ M * Nat.card {x : G | p*p ∣ orderOf x}) :
    ∀ e : ℕ, 0 < e → ∀ (A : Type) [Group A] [Finite A], (∀ x : A, x ^ n ∈ Subgroup.center A) →
      (∀ x : A, x ^ e = 1) → (∃ x : A, x ^ n ≠ 1) →
      Nat.card A ≤ B ^ (e+1) * Nat.card {x : A | x ^ n ≠ 1} := by
  have hb : 0 < B := by omega
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro he G iG fG hz hexp hbad
    have hle : B ≤ B ^ (e+1) := Nat.le_self_pow (by omega) _
    refine ordinary_transfer hsq (hB.trans hle) hz hbad ?_
    intro A iA fA f hf p z hpr hd ho hcenter hsoc hc hxp hn
    by_cases ha : ∃ p : ℕ, p.Prime ∧ IsPGroup p A
    · obtain ⟨r,hr,hA⟩ := ha
      have hr' : Fact r.Prime := ⟨hr⟩
      refine scale_bound (hp r A hA ?_ hn) (hpB.trans hle)
      intro x
      rw [pow_mul]
      exact power_multiple (hxp x) hd
    have hnp : ¬ n.Prime := by
      intro h
      have heq := ((Nat.dvd_prime h).mp hd).resolve_left hpr.ne_one
      rw [heq] at hxp
      exact ha (prime_power_description h hxp)
    by_cases hhall : ∃ (q : ℕ) (K : Subgroup A) (_ : K.Normal), q.Prime ∧ q ∣ n ∧ q ≠ p ∧
        K ≠ ⊤ ∧ IsPGroup q (A ⧸ K) ∧ ¬ q ∣ Nat.card K
    · have he' : ∀ x : A, x ^ e = 1 := by
        intro x
        obtain ⟨g,rfl⟩ := hf x
        rw [← map_pow, hexp, map_one]
      refine scale_bound (hall_descent (M := B^e) hsq hpr hd hxp he' hc hn ht hhall ?_)
        (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hlB)
      intro q hq hqe U iU fU hc' he'' hn'
      have lt := Nat.div_lt_self he hq.one_lt
      refine scale_bound (ih (e/q) lt (Nat.div_pos (Nat.le_of_dvd he hqe) hq.pos)
        U hc' he'' hn') (Nat.pow_le_pow_right hb lt)
    · have hh : {x : A | x ^ n ≠ 1} = {x : A | p*p ∣ orderOf x} := by
        ext x
        exact failure_order hsq hpr hd (hxp x)
      rw [hh]
      refine scale_bound (hm hnp A p z hpr hd ho hcenter hsoc hc ha hhall ?_) (hmB.trans hle)
      obtain ⟨x,hx⟩ := hn
      exact ⟨x,(failure_order hsq hpr hd (hxp x)).mp hx⟩

theorem ordinary_prime_case (rb : ∀ e d : ℕ, 0 < e → ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K]
      (f : Option (Fin d) → K), (∀ y : K, y ^ e = 1) →
      Nat.card (Subgroup.closure (range f)) ≤ B)
    {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) (ht : ∃ k : ℕ, 0 < k ∧ ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ (A : Type) [Group A] [Finite A], (∀ y : A, y^n ∈ Subgroup.center A) →
      (∃ p : ℕ, p.Prime ∧ IsPGroup p A) →
      (∃ y : A, y ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {y : A | y ^ n ≠ 1} := by
  obtain ⟨k,-,hk⟩ := ht
  obtain ⟨P,-,hP⟩ := bounded_exponent_gap rb hn hk
  refine ⟨P+2,by omega,?_⟩
  rintro G iG fG hz ⟨p,hp,hG⟩ hb
  have hp' : Fact p.Prime := ⟨hp⟩
  refine ordinary_transfer hsq (by omega) hz hb ?_
  intro A iA fA f hf r z hpr hd ho _ _ _ hxp hn'
  refine scale_bound (hP p A (hG.of_surjective f hf) ?_ hn') (by omega)
  intro x
  rw [pow_mul]
  exact power_multiple (hxp x) hd

theorem central_bound (rb : ∀ e d : ℕ, 0 < e → ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K]
      (f : Option (Fin d) → K), (∀ y : K, y ^ e = 1) →
      Nat.card (Subgroup.closure (range f)) ≤ B)
    {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) (ht : ∃ k : ℕ, 0 < k ∧ ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k)
    (mix : ¬ n.Prime → ∃ M : ℕ, ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (z : G),
      p.Prime → p ∣ n → orderOf z = p →
      Subgroup.center G = Subgroup.zpowers z →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → z ∈ N) →
      (∀ x : G, x ^ n ∈ Subgroup.center G) →
      (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) →
      (¬ ∃ (q : ℕ) (K : Subgroup G) (_ : K.Normal), q.Prime ∧ q ∣ n ∧ q ≠ p ∧
        K ≠ ⊤ ∧ IsPGroup q (G ⧸ K) ∧ ¬ q ∣ Nat.card K) →
      (∃ x : G, p*p ∣ orderOf x) →
      Nat.card G ≤ M * Nat.card {x : G | p*p ∣ orderOf x}) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ (A : Type) [Group A] [Finite A], (∀ y : A, y^n ∈ Subgroup.center A) →
      (∃ y : A, y ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {y : A | y ^ n ≠ 1} := by
  obtain ⟨k,-,hk⟩ := ht
  obtain ⟨P,-,hP⟩ := bounded_exponent_gap rb hn hk
  obtain ⟨L,-,hL⟩ := projected_tests rb hn hk
  obtain ⟨M,hm⟩ : ∃ M, ¬ n.Prime → ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (z : G),
      p.Prime → p ∣ n → orderOf z = p →
      Subgroup.center G = Subgroup.zpowers z →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → z ∈ N) →
      (∀ x : G, x ^ n ∈ Subgroup.center G) →
      (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) →
      (¬ ∃ (q : ℕ) (K : Subgroup G) (_ : K.Normal), q.Prime ∧ q ∣ n ∧ q ≠ p ∧
        K ≠ ⊤ ∧ IsPGroup q (G ⧸ K) ∧ ¬ q ∣ Nat.card K) →
      (∃ x : G, p*p ∣ orderOf x) →
      Nat.card G ≤ M * Nat.card {x : G | p*p ∣ orderOf x} := by
    by_cases h : n.Prime
    · exact ⟨0,fun hc => (hc h).elim⟩
    · obtain ⟨M,hm⟩ := mix h
      exact ⟨M,fun _ => hm⟩
  let B := P + L + M + 2
  have he : 2 ≤ B := by unfold B; omega
  have hh : 2 ≤ B ^ (n*n+1) := he.trans (Nat.le_self_pow (by omega) _)
  have hu := central_descent hsq he (show P ≤ B by unfold B; omega)
    (show L ≤ B by unfold B; omega) (show M ≤ B by unfold B; omega) hP hL hm
  refine ⟨_,hh,?_⟩
  intro G iG fG hc hb
  refine ordinary_transfer hsq hh hc hb ?_
  intro A iA fA f hf r z hpr hd ho _ _ hcen hxp hn'
  refine hu _ (Nat.mul_pos hn hn) A hcen ?_ hn'
  intro x
  rw [pow_mul]
  exact power_multiple (hxp x) hd

end PowerTest

namespace PowerTest

theorem fixed_map {G : Type} [Group G] [Finite G] (φ : MulAut G)
    (N : Subgroup G) (h : ∀ x ∈ N, φ x ∈ N) : N.map φ.toMonoidHom = N := by
  apply Subgroup.eq_of_le_of_card_ge
  · exact Subgroup.map_le_iff_le_comap.mpr h
  · exact (Subgroup.card_map_of_injective (f := φ.toMonoidHom) φ.injective).ge

theorem monolith {G : Type} [Group G] [Finite G] {n : ℕ} {φ : MulAut G}
    (hb : X n φ ≠ univ)
    (hs : ∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ →
      ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ N) :
    ∃ W : Subgroup G, W ≠ ⊥ ∧ W.Normal ∧ W.map φ.toMonoidHom = W ∧
      (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → W ≤ N) ∧ (∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ W) := by
  let T : Set (Subgroup G) := {N | N.Normal ∧ N.map φ.toMonoidHom = N ∧ N ≠ ⊥}
  let W := sInf T
  have he : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ W := by
    intro x
    apply Subgroup.mem_sInf.mpr
    rintro N ⟨hN,ha,hne⟩
    exact hs N hN ha hne _
  refine ⟨W, ?_, ⟨?_⟩, fixed_map φ W ?_, fun N hN ha hne =>
    sInf_le (show N ∈ T from ⟨hN,ha,hne⟩), he⟩
  · intro h
    obtain ⟨x,hx⟩ := exists_failure hb
    have hi := he x
    rw [h, Subgroup.mem_bot] at hi
    exact hx hi
  · intro x hx g
    apply Subgroup.mem_sInf.mpr
    intro N hN
    exact hN.1.conj_mem _ (Subgroup.mem_sInf.mp hx N hN) _
  · intro x hx
    apply Subgroup.mem_sInf.mpr
    intro N hN
    have hv := Subgroup.mem_map_of_mem φ.toMonoidHom (Subgroup.mem_sInf.mp hx N hN)
    rw [hN.2.1] at hv
    exact hv

theorem preserve_centralizer {G : Type} [Group G] [Finite G] {W : Subgroup G}
    {φ : MulAut G} (h : W.map φ.toMonoidHom = W) :
    (Subgroup.centralizer W).map φ.toMonoidHom = Subgroup.centralizer W := by
  apply fixed_map
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  change y ∈ W at hy
  rw [← h] at hy
  obtain ⟨t,ht,rfl⟩ := Subgroup.mem_map.mp hy
  exact (map_mul φ t x).symm.trans
    ((congrArg φ (Subgroup.mem_centralizer_iff.mp hx _ ht)).trans (map_mul φ x t))

theorem restrict_aut {G : Type} [Group G] [Finite G] {φ : MulAut G}
    (C : Subgroup G) (h : C.map φ.toMonoidHom = C) :
    ∃ β : MulAut C, ∀ x, C.subtype (β x) = φ (C.subtype x) :=
  ⟨(φ.subgroupMap C).trans (MulEquiv.subgroupCongr h), fun _ => rfl⟩

theorem centerless_test {G : Type} [Group G] (hc : Subgroup.center G = ⊥)
    {φ : MulAut G} {n : ℕ} (hp : φ ^ n = 1) (x : G) :
    (MulAut.conj x * φ) ^ n = 1 ↔ x ∈ X n φ := by
  rw [iterate_inner, hp, mul_one]
  let z := ((List.range n).map fun i => (φ ^ i) x).prod
  change MulAut.conj z = 1 ↔ z = 1
  constructor
  · intro he
    have hz : z ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      have h : MulAut.conj z g = g := by rw [he]; rfl
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
      exact h.symm
    rwa [hc, Subgroup.mem_bot] at hz
  · intro e
    rw [e, map_one]

end PowerTest

namespace PowerTest

theorem conjugate_preserves {G : Type} [Group G] [Finite G] {φ : MulAut G}
    (C : Subgroup G) [hC : C.Normal] (h : C.map φ.toMonoidHom = C) (y : G) :
    C.map (MulAut.conj y * φ).toMonoidHom = C := by
  apply fixed_map
  intro x hx
  have hm := Subgroup.mem_map_of_mem φ.toMonoidHom hx
  rw [h] at hm
  exact hC.conj_mem (φ x) hm y

theorem subaction {n : ℕ} {G : Type} [Group G] [Finite G] {φ : MulAut G}
    {W : Subgroup G} [W.Normal] (hp : φ ^ n = 1)
    (ha : W.map φ.toMonoidHom = W) (hw : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ W)
    (y : G) (hy : y ∈ X n φ) :
    ∃ β : MulAut (Subgroup.centralizer (W : Set G)), β ^ n = 1 ∧
      (∀ c : Subgroup.centralizer (W : Set G), ((List.range n).map fun i => (β ^ i) c).prod ∈
        Subgroup.center (Subgroup.centralizer (W : Set G))) ∧
      ∀ c : Subgroup.centralizer (W : Set G), c ∈ X n β ↔ c.val * y ∈ X n φ := by
  let C := Subgroup.centralizer (W : Set G)
  let θ := MulAut.conj y * φ
  obtain ⟨β,hβ⟩ := restrict_aut C (conjugate_preserves C (preserve_centralizer ha) y)
  change ((List.range n).map fun i => (φ ^ i) y).prod = 1 at hy
  have hθ : θ ^ n = 1 := by
    dsimp only [θ]
    rw [iterate_inner, hy, hp, map_one, one_mul]
  have eq : ∀ c : C, C.subtype ((List.range n).map fun i => (β ^ i) c).prod = ((List.range n).map fun i => (φ ^ i) (c.val*y)).prod := by
    intro c
    rw [transport_norm C.subtype hβ, ← twist_formula φ, hy, mul_one]
    rfl
  refine ⟨β,?_,?_,?_⟩
  · ext c
    have h := transport_power C.subtype hβ n c
    rw [hθ] at h
    exact h
  · intro c
    apply Subgroup.mem_center_iff.mpr
    intro d
    apply Subtype.ext
    have he := hw (c.val*y)
    rw [← eq c] at he
    exact (Subgroup.mem_centralizer_iff.mp d.property _ he).symm
  · intro c
    change ((List.range n).map fun i => (β ^ i) c).prod = 1 ↔ ((List.range n).map fun i => (φ ^ i) (c.val*y)).prod = 1
    rw [← eq c]
    exact ⟨fun h => by rw [h,map_one], fun h => Subtype.ext h⟩

theorem subaction_count {n L : ℕ} (hL : 1 ≤ L)
    (hg : ∀ (A : Type) [Group A] [Finite A] (α : MulAut A),
      α ^ n = 1 → X n α ≠ univ →
      (∀ x : A, ((List.range n).map fun i => (α ^ i) x).prod ∈ Subgroup.center A) →
      Nat.card A ≤ L * Nat.card ((X n α)ᶜ : Set A))
    {G : Type} [Group G] [Finite G] {φ : MulAut G}
    {W : Subgroup G} [W.Normal] (hp : φ ^ n = 1)
    (ha : W.map φ.toMonoidHom = W) (hw : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ W)
    (x : G) (hx : x ∉ X n φ) :
    let C := Subgroup.centralizer (W : Set G)
    let q := QuotientGroup.mk' C
    Nat.card C ≤ L * Nat.card {u : G | q u = q x ∧ u ∉ X n φ} := by
  intro C q
  let T := {u : G | q u = q x ∧ u ∉ X n φ}
  have hq : ∀ c : C, q c.val = 1 := fun c => (QuotientGroup.eq_one_iff _).mpr c.property
  by_cases h : ∃ y : G, q y = q x ∧ y ∈ X n φ
  · obtain ⟨y,hy,hy'⟩ := h
    obtain ⟨β,hβ,hc,he⟩ := subaction hp ha hw y hy'
    have hxy : x / y ∈ C := (QuotientGroup.eq_iff_div_mem).mp hy.symm
    have hne : X n β ≠ univ := by
      intro hh
      have hxy' : (⟨x/y,hxy⟩ : C) ∈ X n β := hh.symm ▸ mem_univ _
      have hf := (he _).mp hxy'
      exact hx (by simpa using hf)
    let f : ((X n β)ᶜ : Set C) → T := fun c => ⟨c.val.val*y, by
      rw [map_mul, hq, one_mul, hy], fun h' => c.property ((he _).mpr h')⟩
    have hi : Function.Injective f := by
      intro c d e
      have he' : c.val.val*y = d.val.val*y := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext (mul_right_cancel he'))
    exact (hg _ β hβ hne hc).trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f hi))
  · let f : C → T := fun c => ⟨c.val*x, by rw [map_mul, hq, one_mul],
      fun h' => h ⟨_, by rw [map_mul, hq, one_mul], h'⟩⟩
    have hi : Function.Injective f := by
      intro c d e
      have he' : c.val*x = d.val*x := congrArg Subtype.val e
      exact Subtype.ext (mul_right_cancel he')
    exact (Nat.card_le_card_of_injective f hi).trans (Nat.le_mul_of_pos_left _ hL)

theorem centerless_gap {n L M : ℕ} (hL : 1 ≤ L)
    (hg : ∀ (A : Type) [Group A] [Finite A] (α : MulAut A),
      α ^ n = 1 → X n α ≠ univ →
      (∀ x : A, ((List.range n).map fun i => (α ^ i) x).prod ∈ Subgroup.center A) →
      Nat.card A ≤ L * Nat.card ((X n α)ᶜ : Set A))
    (h4 : ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G) (W : Subgroup G) [W.Normal],
      Subgroup.center G = ⊥ → φ ^ n = 1 → W ≠ ⊥ → W.map φ.toMonoidHom = W →
      (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → W ≤ N) →
      (∀ x : G, ∃ w ∈ W, (MulAut.conj x * φ)^n = MulAut.conj w) →
      (∃ x : G, (MulAut.conj x * φ)^n ≠ 1) →
      let C := Subgroup.centralizer (W : Set G)
      Nat.card (G ⧸ C) ≤ M * Nat.card
        {v : G ⧸ C | ∃ x : G, QuotientGroup.mk' C x = v ∧ (MulAut.conj x * φ)^n ≠ 1})
    {G : Type} [Group G] [Finite G] {φ : MulAut G} (hp : φ ^ n = 1)
    (hb : X n φ ≠ univ) (hc : Subgroup.center G = ⊥)
    (hs : ∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ →
      ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ N) :
    Nat.card G ≤ M * L * Nat.card ((X n φ)ᶜ : Set G) := by
  obtain ⟨W,hW,hN,ha,hmin,hw⟩ := monolith hb hs
  let C := Subgroup.centralizer (W : Set G)
  let q := QuotientGroup.mk' C
  have he : ∀ x : G, ∃ w ∈ W, (MulAut.conj x * φ)^n = MulAut.conj w := by
    intro x
    exact ⟨_,hw x, by rw [iterate_inner, hp, mul_one]⟩
  have hx : ∃ x : G, (MulAut.conj x * φ)^n ≠ 1 := by
    obtain ⟨x,hx⟩ := exists_failure hb
    exact ⟨x, fun h => hx ((centerless_test hc hp x).mp h)⟩
  have ht := h4 G φ W hc hp hW ha hmin he hx
  refine fiber_estimate q (QuotientGroup.mk'_surjective C) _ _ ht ?_
  rintro _ ⟨x,rfl,hx⟩
  have hf := subaction_count hL hg hp ha hw x (fun h => hx ((centerless_test hc hp x).mpr h))
  rw [show q.ker = C from QuotientGroup.ker_mk' C]
  exact hf

end PowerTest

namespace PowerTest

open scoped commutatorElement
open Subgroup

theorem three_levels {G : Type} [Group G] {A B C N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅B,C⁆,A⁆ ≤ N) (h2 : ⁅⁅C,A⁆,B⁆ ≤ N) : ⁅⁅A,B⁆,C⁆ ≤ N := by
  have eq : ∀ H : Subgroup G, H ≤ N ↔ H.map (QuotientGroup.mk' N) = ⊥ := by
    intro H
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [eq, map_commutator, map_commutator] at h1 h2 ⊢
  exact commutator_commutator_eq_bot_of_rotate h1 h2

theorem lower_bracket (G : Type) [Group G] (a b : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries a, (⊤ : Subgroup G).lowerCentralSeries b⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries (a+b+1) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add, Subgroup.lowerCentralSeries_zero, commutator_comm, Subgroup.lowerCentralSeries_succ]
  | succ a ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply three_levels
    · rw [commutator_comm ⊤, commutator_comm _ ((⊤ : Subgroup G).lowerCentralSeries a),
        ← Subgroup.lowerCentralSeries_succ, show a+1+b+1 = a+(b+1)+1 by omega]
      exact ih (b+1)
    · rw [commutator_comm ((⊤ : Subgroup G).lowerCentralSeries b),
        show a+1+b+1 = a+b+1+1 by omega, Subgroup.lowerCentralSeries_succ _ (a+b+1)]
      exact commutator_mono (ih b) le_rfl

theorem upper_step (G : Type) [Group G] (b : ℕ) :
    ⁅Subgroup.upperCentralSeries G b, ⊤⁆ ≤ Subgroup.upperCentralSeries G (b-1) := by
  cases b with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero]
    exact commutator_le.mpr fun x hx y _ => by
      rw [Subgroup.mem_bot.mp hx]
      simp
  | succ b => exact Subgroup.commutator_upperCentralSeries_top_le G b

theorem mixed_bracket (G : Type) [Group G] (a b : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries a, Subgroup.upperCentralSeries G b⁆ ≤ Subgroup.upperCentralSeries G (b-(a+1)) := by
  induction a generalizing b with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, commutator_comm]
    exact upper_step G b
  | succ a ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply three_levels
    · rw [commutator_comm ⊤, commutator_comm _ ((⊤ : Subgroup G).lowerCentralSeries a)]
      exact (commutator_mono le_rfl (upper_step G b)).trans
        ((ih (b-1)).trans (Subgroup.upperCentralSeries_mono G (by omega)))
    · rw [commutator_comm (Subgroup.upperCentralSeries G b)]
      exact (commutator_mono (ih b) le_rfl).trans
        ((upper_step G (b-(a+1))).trans (Subgroup.upperCentralSeries_mono G (by omega)))

theorem cube_levels {I G : Type} [DecidableEq I] [Group G] (i : I) (k : ℕ) :
    ∃ U : Finset I → Subgroup G,
      (∀ S T : Finset I, ⁅U S, U T⁆ ≤ U (S ∪ T)) ∧ U ∅ = ⊤ ∧
      (∀ j, j ≠ i → U {j} = ⊤) ∧ U {i} = Subgroup.upperCentralSeries G k ∧
      (∀ j, j ≠ i → U {i,j} = Subgroup.upperCentralSeries G (k-1)) ∧
      ∀ S, i ∈ S → S.card = k+1 → U S = ⊥ := by
  let U : Finset I → Subgroup G := fun S : Finset I => (⊤ : Subgroup G).lowerCentralSeries ((S.erase i).card-1) ⊓
        if i ∈ S then Subgroup.upperCentralSeries G (k-(S.erase i).card) else ⊤
  have low : ∀ S : Finset I, U S ≤ (⊤ : Subgroup G).lowerCentralSeries ((S.erase i).card-1) := fun _ => inf_le_left
  have up : ∀ S : Finset I, i ∈ S → U S ≤ Subgroup.upperCentralSeries G (k-(S.erase i).card) := by
    intro S h
    unfold U
    rw [if_pos h]
    exact inf_le_right
  have mixed : ∀ S T : Finset I, i ∈ T → ⁅U S,U T⁆ ≤
      Subgroup.upperCentralSeries G (k-((S ∪ T).erase i).card) := by
    intro S T h
    have hc := Finset.card_union_le (S.erase i) (T.erase i)
    rw [Finset.erase_union_distrib]
    exact (commutator_mono (low S) (up T h)).trans
      ((mixed_bracket G _ _).trans (Subgroup.upperCentralSeries_mono G (by omega)))
  refine ⟨U,?_,by simp [U],?_,by simp [U],?_,?_⟩
  · intro S T
    apply le_inf
    · have hc := Finset.card_union_le (S.erase i) (T.erase i)
      rw [Finset.erase_union_distrib]
      exact (commutator_mono (low S) (low T)).trans
        ((lower_bracket G _ _).trans (Subgroup.lowerCentralSeries_antitone _ (by omega)))
    · split_ifs with h
      · rcases Finset.mem_union.mp h with hs | ht
        · rw [commutator_comm, Finset.union_comm]
          exact mixed T S hs
        · exact mixed S T ht
      · exact le_top
  · intro j h
    simp [U, Ne.symm h]
  · intro j h
    simp [U,h.symm]
  · intro S hs hh
    exact bot_unique ((up S hs).trans (by rw [Finset.card_erase_of_mem hs,hh, Nat.add_sub_cancel,Nat.sub_self, Subgroup.upperCentralSeries_zero]))

end PowerTest

namespace PowerTest

open scoped commutatorElement
open Subgroup

theorem face_commute {I G : Type} [DecidableEq I] [Group G]
    (e : Finset I → G →* (Finset I → G))
    (he : ∀ S x T, e S x T = if S ⊆ T then x else 1)
    (S T : Finset I) (x y : G) : ⁅e S x, e T y⁆ = e (S ∪ T) ⁅x,y⁆ := by
  funext R
  simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, he,
    Finset.union_subset_iff]
  by_cases hs : S ⊆ R <;> by_cases ht : T ⊆ R <;> simp [hs,ht]

theorem push_face {I G : Type} [DecidableEq I] [Group G]
    (U : Finset I → Subgroup G) (hU : ∀ S T : Finset I, ⁅U S, U T⁆ ≤ U (S ∪ T))
    (e : Finset I → G →* (Finset I → G))
    (he : ∀ S x T, e S x T = if S ⊆ T then x else 1)
    (F : Finset (Finset I) → Set (Finset I → G))
    (hF : ∀ V f, f ∈ F V ↔ ∃ S ∈ V, ∃ x ∈ U S, f = e S x)
    (V : Finset (Finset I)) (hV : ∀ S ∈ V, ∀ T : Finset I, S ⊆ T → T ∈ V)
    (S : Finset I) (x : G) (hx : x ∈ U S) {g : Finset I → G}
    (hg : g ∈ Subgroup.closure (F V)) :
    (e S x) * g * (e S x)⁻¹ ∈ Subgroup.closure (F V) := by
  let P := Subgroup.closure (F V)
  let f := (MulAut.conj (e S x)).toMonoidHom
  have h : P ≤ P.comap f := by
    apply (Subgroup.closure_le _).mpr
    intro t ht
    obtain ⟨T,hT,y,hy,rfl⟩ := (hF _ _).mp ht
    have hcomm : ⁅e S x, e T y⁆ ∈ P := by
      rw [face_commute e he]
      exact Subgroup.subset_closure ((hF _ _).mpr
        ⟨_, hV T hT _ Finset.subset_union_right, _,
          hU S T (commutator_mem_commutator hx hy),rfl⟩)
    have hmul := P.mul_mem hcomm (Subgroup.subset_closure ht)
    rw [commutatorElement_def, inv_mul_cancel_right] at hmul
    exact hmul
  exact h hg

theorem peel_face {I G : Type} [DecidableEq I] [Group G]
    (U : Finset I → Subgroup G) (hU : ∀ S T : Finset I, ⁅U S, U T⁆ ≤ U (S ∪ T))
    (e : Finset I → G →* (Finset I → G))
    (he : ∀ S x T, e S x T = if S ⊆ T then x else 1)
    (F : Finset (Finset I) → Set (Finset I → G))
    (hF : ∀ V f, f ∈ F V ↔ ∃ S ∈ V, ∃ x ∈ U S, f = e S x)
    (V : Finset (Finset I)) (hV : ∀ S ∈ V, ∀ T : Finset I, S ⊆ T → T ∈ V)
    (S : Finset I)
    (hmin : ∀ T ∈ V, S.card ≤ T.card)
    (g : Finset I → G) (hg : g ∈ Subgroup.closure (F V)) :
    g * (e S (g S))⁻¹ ∈ Subgroup.closure (F (V.erase S)) := by
  let W := V.erase S
  let P := Subgroup.closure (F W)
  have hW : ∀ R ∈ W, ∀ T : Finset I, R ⊆ T → T ∈ W := by
    intro R hR T hRT
    obtain ⟨hne,hR'⟩ := Finset.mem_erase.mp hR
    apply Finset.mem_erase.mpr
    refine ⟨?_, hV R hR' T hRT⟩
    rintro rfl
    exact hne (Finset.eq_of_subset_of_card_le hRT (hmin _ hR'))
  have kill : ∀ t ∈ F V, t * (e S (t S))⁻¹ ∈ P := by
    intro t ht
    obtain ⟨R,hR,x,hx,rfl⟩ := (hF _ _).mp ht
    by_cases h : R = S
    · subst R
      rw [he, if_pos (Finset.Subset.refl _), mul_inv_cancel]
      exact P.one_mem
    · have hh : ¬ R ⊆ S := fun hl => h (Finset.eq_of_subset_of_card_le hl (hmin _ hR))
      rw [he, if_neg hh, map_one, inv_one, mul_one]
      exact Subgroup.subset_closure ((hF _ _).mpr
        ⟨R,Finset.mem_erase.mpr ⟨h,hR⟩,x,hx,rfl⟩)
  have step : ∀ t ∈ F V, ∀ v, v * (e S (v S))⁻¹ ∈ P →
      (t*v) * (e S ((t*v) S))⁻¹ ∈ P := by
    intro t ht v hv
    have hpush : t * (v * (e S (v S))⁻¹) * t⁻¹ ∈ P := by
      obtain ⟨R,_,x,hx,htx⟩ := (hF _ _).mp ht
      rw [htx]
      exact push_face U hU e he F hF W hW R x hx hv
    have hp := P.mul_mem hpush (kill _ ht)
    rw [Pi.mul_apply, map_mul, mul_inv_rev]
    simpa only [mul_assoc,inv_mul_cancel_left] using hp
  induction hg using Subgroup.closure_induction_left with
  | one => simp
  | mul_left t ht v _ hv => exact step t ht v hv
  | inv_mul_cancel t ht v _ hv =>
    refine step t⁻¹ ?_ v hv
    obtain ⟨R,hR,x,hx,rfl⟩ := (hF _ _).mp ht
    exact (hF _ _).mpr ⟨R,hR,x⁻¹,(U R).inv_mem hx,(map_inv (e R) x).symm⟩

theorem corner {I G : Type} [DecidableEq I] [Group G] [Fintype I]
    (U : Finset I → Subgroup G) (hU : ∀ S T : Finset I, ⁅U S, U T⁆ ≤ U (S ∪ T))
    (e : Finset I → G →* (Finset I → G))
    (he : ∀ S x T, e S x T = if S ⊆ T then x else 1)
    (F : Finset (Finset I) → Set (Finset I → G))
    (hF : ∀ V f, f ∈ F V ↔ ∃ S ∈ V, ∃ x ∈ U S, f = e S x)
    (hu : U Finset.univ = ⊥)
    (V : Finset (Finset I)) (hV : ∀ S ∈ V, ∀ T : Finset I, S ⊆ T → T ∈ V)
    (g : Finset I → G) (hg : g ∈ Subgroup.closure (F V))
    (hgood : ∀ S, S ≠ Finset.univ → g S = 1) : g Finset.univ = 1 := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h : ∃ S ∈ V, S ≠ Finset.univ
    · obtain ⟨T,hT,hne⟩ := h
      obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image V Finset.card ⟨_,hT⟩
      have hne' : S ≠ Finset.univ := by
        intro e'
        have hh := hmin T hT
        rw [e'] at hh
        exact hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hh)
      have hp := peel_face U hU e he F hF V hV S hmin g hg
      rw [hgood _ hne', map_one, inv_one, mul_one] at hp
      refine ih _ (Finset.erase_ssubset hS) ?_ hp
      intro R hR B hRB
      obtain ⟨hRS,hRv⟩ := Finset.mem_erase.mp hR
      refine Finset.mem_erase.mpr ⟨?_,hV R hRv B hRB⟩
      rintro rfl
      exact hRS (Finset.eq_of_subset_of_card_le hRB (hmin _ hRv))
    · push Not at h
      have hl : Subgroup.closure (F V) ≤ ⊥ := by
        apply (Subgroup.closure_le _).mpr
        intro f hf
        obtain ⟨S,hS,x,hx,rfl⟩ := (hF _ _).mp hf
        rw [h S hS, hu, Subgroup.mem_bot] at hx
        rw [hx,map_one]
        exact Subgroup.one_mem _
      rw [Subgroup.mem_bot.mp (hl hg)]
      rfl

end PowerTest

namespace PowerTest

theorem universal_shift {J G : Type} [Finite J] [Group G] [Finite G]
    (S : Set G) (h : Nat.card J * Nat.card (Sᶜ : Set G) < Nat.card G)
    (f : J → G) : ∃ t : G, ∀ j, f j * t ∈ S := by
  by_contra! hbad
  choose j hj using hbad
  let c : G → J × (Sᶜ : Set G) := fun t => (j t,⟨_,hj t⟩)
  have hi : Function.Injective c := by
    intro a b e
    have h₁ : j a = j b := congrArg Prod.fst e
    have h₂ : f (j a)*a = f (j b)*b := congrArg (fun x => x.2.val) e
    rw [h₁] at h₂
    exact mul_left_cancel h₂
  have hl := Nat.card_le_card_of_injective c hi
  rw [Nat.card_prod] at hl
  exact h.not_ge hl

theorem half_shift {I G : Type} [DecidableEq I] [Fintype I] [Group G] [Finite G]
    (S : Set G) (h : Nat.card (Finset I) * Nat.card (Sᶜ : Set G) < 2 * Nat.card G)
    (f : Finset I → G) (a : I) : ∃ t, ∀ T, a ∉ T → f T * t ∈ S := by
  let A := {T : Finset I // a ∉ T}
  let e : Bool × A → Finset I := fun (b,T) => if b then insert a T.val else T.val
  have hi : Function.Injective e := by
    rintro ⟨b,⟨u,hu⟩⟩ ⟨c,⟨v,hv⟩⟩ he
    have heq := congrArg (fun T => Finset.erase T a) he
    have hc : (a ∈ e (b,⟨u,hu⟩)) = (a ∈ e (c,⟨v,hv⟩)) := by rw [he]
    cases b <;> cases c <;>
      simp [e,hu,hv,Finset.erase_eq_of_notMem] at heq hc ⊢ <;> exact Subtype.ext heq
  have hl := Nat.card_le_card_of_injective e hi
  rw [Nat.card_prod,show Nat.card Bool = 2 by simp] at hl
  have ht := lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) h
  rw [mul_assoc] at ht
  obtain ⟨t,ht⟩ := universal_shift S (Nat.lt_of_mul_lt_mul_left ht) (fun T : A => f T.val)
  exact ⟨t,fun T hT => ht ⟨T,hT⟩⟩

theorem fill_faces {I A G : Type} [DecidableEq I] [Fintype I] [Group A] [Finite A] [Group G] (Y : Set (A →* G))
    (S : Set A) (h : Nat.card (Finset I) * Nat.card (Sᶜ : Set A) < 2 * Nat.card A)
    (P : Subgroup (Finset I → G)) (i : I)
    (hc : ∀ x : G, (fun _ => x) ∈ P)
    (hf : ∀ j, j ≠ i → ∀ x : G, (fun T : Finset I => if j ∈ T then x else 1) ∈ P)
    (x z : A) (hz : ∀ φ ∈ Y, (fun T : Finset I => if i ∈ T then φ z else 1) ∈ P)
    (D : Finset I) (hd : i ∉ D) :
    ∃ f : Finset I → A, (∀ φ ∈ Y, (fun T => φ (f T)) ∈ P) ∧
      (∀ T, D ⊆ T → f T = (if i ∈ T then z else 1) * x) ∧
      (∀ T, ¬ D ⊆ T → f T ∈ S) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨fun T => (if i ∈ T then z else 1) * x, ?_, fun _ _ => rfl, ?_⟩
    · intro φ hφ
      have he : (fun T : Finset I => φ ((if i ∈ T then z else 1) * x)) =
          (fun T : Finset I => if i ∈ T then φ z else 1) * (fun _ => φ x) := by
        funext T
        by_cases hT : i ∈ T <;> simp [hT]
      rw [he]
      exact P.mul_mem (hz _ hφ) (hc _)
    · simp
  | @insert a D _ ih =>
    have ha : a ≠ i := by intro h'; exact hd (by simp [h'])
    obtain ⟨f,hf',hg,hgood⟩ := ih (fun hi => hd (Finset.mem_insert_of_mem hi))
    obtain ⟨t,ht⟩ := half_shift S h f a
    refine ⟨fun T => if a ∈ T then f T else f T * t, ?_, ?_, ?_⟩
    · intro φ hφ
      have eq : (fun T => φ (if a ∈ T then f T else f T*t)) =
          (fun T => φ (f T)) * (fun _ => φ t) *
            (fun T : Finset I => if a ∈ T then (φ t)⁻¹ else 1) := by
        funext T
        by_cases hT : a ∈ T <;> simp [hT]
      rw [eq]
      exact P.mul_mem (P.mul_mem (hf' φ hφ) (hc _)) (hf _ ha _)
    · intro T hT
      obtain ⟨ha',hD⟩ := Finset.insert_subset_iff.mp hT
      simp only [if_pos ha',hg _ hD]
    · intro T hT
      dsimp only
      split_ifs with h'
      · exact hgood _ (fun hD => hT (Finset.insert_subset_iff.mpr ⟨h',hD⟩))
      · exact ht _ h'

theorem face_restrict {I G : Type} [DecidableEq I] [Group G]
    (U : Finset I → Subgroup G)
    (e : Finset I → G →* (Finset I → G))
    (he : ∀ S x T, e S x T = if S ⊆ T then x else 1)
    (F : Finset (Finset I) → Set (Finset I → G))
    (hF : ∀ V f, f ∈ F V ↔ ∃ S ∈ V, ∃ x ∈ U S, f = e S x)
    (V : Finset (Finset I)) (i : I) {f : Finset I → G}
    (hf : f ∈ Subgroup.closure (F V)) :
    (fun T => f (T.erase i)) ∈ Subgroup.closure (F V) := by
  induction hf using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨R,hR,x,hx,rfl⟩ := (hF _ _).mp hg
    by_cases h : i ∈ R
    · have heq : (fun T : Finset I => e R x (T.erase i)) = 1 := by
        funext T
        rw [he, if_neg (show ¬ R ⊆ T.erase i from
          fun hh => Finset.notMem_erase _ _ (hh h))]
        rfl
      rw [heq]
      exact Subgroup.one_mem _
    · have heq : (fun T : Finset I => e R x (T.erase i)) = e R x := by
        funext T
        have hh : R ⊆ T.erase i ↔ R ⊆ T := by
          refine ⟨fun h' => h'.trans (Finset.erase_subset _ _),?_⟩
          intro h' j hj
          exact Finset.mem_erase.mpr ⟨by intro ht; subst j; contradiction, h' hj⟩
        simp only [he,hh]
      rw [heq]
      exact Subgroup.subset_closure hg
  | one => exact Subgroup.one_mem _
  | mul x y _ _ hx hy => exact Subgroup.mul_mem _ hx hy
  | inv x _ hx => exact Subgroup.inv_mem _ hx

theorem evaluate_on_faces {I A G : Type} [Group A] [Group G] (Y : Set (A →* G))
    (P : Subgroup (Finset I → G)) (hc : ∀ y : G, (fun _ => y) ∈ P)
    (f : Finset I → A) (hf : ∀ φ ∈ Y, (fun T => φ (f T)) ∈ P)
    (w : A → G) (hw : w ∈ Subgroup.closure {g : A → G |
      (∃ φ ∈ Y, g = ⇑φ) ∨ (∃ y, g = fun _ => y)}) :
    (fun T => w (f T)) ∈ P := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨φ,hφ,rfl⟩ | ⟨y,rfl⟩
    · exact hf _ hφ
    · exact hc _
  | one => exact P.one_mem
  | mul x y _ _ hx hy => exact P.mul_mem hx hy
  | inv x _ hx => exact P.inv_mem hx

end PowerTest

namespace PowerTest

theorem cube_group {I G : Type} [Fintype I] [DecidableEq I]
    [Group G] {k : ℕ} (hI : Fintype.card I = k+1) (i : I) :
    ∃ P : Subgroup (Finset I → G),
      (∀ y : G, (fun _ => y) ∈ P) ∧
      (∀ j, j ≠ i → ∀ y : G, (fun T : Finset I => if j ∈ T then y else 1) ∈ P) ∧
      (∀ y ∈ Subgroup.upperCentralSeries G k, (fun T : Finset I => if i ∈ T then y else 1) ∈ P) ∧
      (∀ j, j ≠ i → ∀ y ∈ Subgroup.upperCentralSeries G (k-1),
      (fun T : Finset I => if i ∈ T ∧ j ∈ T then y else 1) ∈ P) ∧
      (∀ f ∈ P, (fun T => f (T.erase i)) ∈ P) ∧
      (∀ f ∈ P, (∀ T, T ≠ Finset.univ → f T = 1) → f Finset.univ = 1) := by
  obtain ⟨U,hU,hu,hj,hi,hpair,hlast⟩ := cube_levels (G := G) i k
  let e : Finset I → G →* (Finset I → G) := fun S =>
    { toFun := fun y T => if S ⊆ T then y else 1
      map_one' := by funext T; simp
      map_mul' := by intro a b; funext T; by_cases ht : S ⊆ T <;> simp [ht] }
  have he : ∀ S y T, e S y T = if S ⊆ T then y else 1 := fun _ _ _ => rfl
  let F : Finset (Finset I) → Set (Finset I → G) := fun V =>
    {f | ∃ S ∈ V, ∃ y ∈ U S, f = e S y}
  have hF : ∀ V f, f ∈ F V ↔ ∃ S ∈ V, ∃ y ∈ U S, f = e S y := fun _ _ => Iff.rfl
  let P := Subgroup.closure (F Finset.univ)
  have gen : ∀ S, ∀ y ∈ U S, e S y ∈ P := fun S y hy =>
    Subgroup.subset_closure ((hF _ _).mpr ⟨_,Finset.mem_univ S,y,hy,rfl⟩)
  have const : ∀ y : G, (fun _ => y) ∈ P := by
    intro y
    have hh := gen ∅ y (by rw [hu]; exact Subgroup.mem_top y)
    simpa only [show e ∅ y = (fun _ => y) by funext T; rw [he,if_pos (Finset.empty_subset _)]] using hh
  have single : ∀ j, ∀ y ∈ U {j}, (fun T : Finset I => if j ∈ T then y else 1) ∈ P := by
    intro j y hy
    have hh : e {j} y = (fun T : Finset I => if j ∈ T then y else 1) := by
      funext T
      simp [he]
    rw [← hh]
    exact gen _ _ hy
  have edges : ∀ j, j ≠ i → ∀ y : G, (fun T : Finset I => if j ∈ T then y else 1) ∈ P :=
    fun j hji y => single j y (by rw [hj j hji]; exact Subgroup.mem_top _)
  have ht := hlast Finset.univ (Finset.mem_univ _) (by rw [Finset.card_univ,hI])
  refine ⟨P,const,edges,?_,?_,?_,?_⟩
  · intro y hy
    exact single i y (by rwa [hi])
  · intro j hj y hy
    have h := gen {i,j} y (by rwa [hpair j hj])
    have hh : e {i,j} y = (fun T : Finset I => if i ∈ T ∧ j ∈ T then y else 1) := by
      funext T
      simp [he,Finset.insert_subset_iff]
    rwa [hh] at h
  · exact fun _ h => face_restrict U e he F hF Finset.univ i h
  · exact corner U hU e he F hF ht Finset.univ (fun _ _ T _ => Finset.mem_univ T)

theorem words_on_faces {I A G : Type} [Fintype I] [DecidableEq I]
    [Group A] [Finite A] [Group G] {k : ℕ} (hI : Fintype.card I = k+1)
    (Y : Set (A →* G)) (w : A → G) (hw : w ∈ Subgroup.closure {g : A → G |
      (∃ φ ∈ Y, g = ⇑φ) ∨ (∃ y, g = fun _ => y)}) (i : I)
    (h : Nat.card (Finset I) * Nat.card ({a | w a = 1}ᶜ : Set A) < 2 * Nat.card A) :
    ∀ z, (∀ φ ∈ Y, φ z ∈ Subgroup.upperCentralSeries G k) → ∀ x, w (z*x) = w x := by
  intro z hz x
  obtain ⟨P,const,edges,ver,_,restr,hcorner⟩ := cube_group (G := G) hI i
  have zen : ∀ ψ ∈ Y, (fun T : Finset I => if i ∈ T then ψ z else 1) ∈ P :=
    fun ψ hψ => ver _ (hz ψ hψ)
  let D := (Finset.univ : Finset I).erase i
  obtain ⟨f,hf,hfull,hgood⟩ := fill_faces Y _ h P i const edges x z zen D (Finset.notMem_erase _ _)
  let g : Finset I → G := fun T => w (f T)
  have hg : g ∈ P := evaluate_on_faces Y P const f hf w hw
  have hr := restr g hg
  have hh : ∀ T, T ≠ Finset.univ → (g * (fun R : Finset I => g (R.erase i))⁻¹) T = 1 := by
    intro T hne
    rw [Pi.mul_apply,Pi.inv_apply,mul_inv_eq_one]
    by_cases hT : i ∈ T
    · have hD : ¬ D ⊆ T := by
        intro hd
        apply hne
        apply Finset.eq_univ_iff_forall.mpr
        intro j
        by_cases e : j = i
        · exact e.symm ▸ hT
        · exact hd (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)
      have hD' : ¬ D ⊆ T.erase i := fun hh => hD (hh.trans (Finset.erase_subset _ _))
      exact (show g T = 1 from hgood T hD).trans (show g (T.erase i) = 1 from hgood _ hD').symm
    · rw [Finset.erase_eq_of_notMem hT]
  have hend := hcorner _ (P.mul_mem hg (P.inv_mem hr)) hh
  rw [Pi.mul_apply,Pi.inv_apply,mul_inv_eq_one] at hend
  have hl : f Finset.univ = z*x := by
    rw [hfull _ (Finset.subset_univ _),if_pos (Finset.mem_univ _)]
  have hd : f D = x := by
    rw [hfull _ (Finset.Subset.refl _), if_neg (show i ∉ D from Finset.notMem_erase _ _),
      one_mul]
  rw [← hd] at hl ⊢
  rw [← hl]
  exact hend

theorem word_invariance {A G : Type} [Group A] [Finite A] [Group G] {k : ℕ}
    (Y : Set (A →* G)) (w : A → G) (hw : w ∈ Subgroup.closure {g : A → G |
      (∃ φ ∈ Y, g = ⇑φ) ∨ (∃ y, g = fun _ => y)})
    (h : 2 ^ k * Nat.card ({a | w a = 1}ᶜ : Set A) < Nat.card A) :
    ∀ z, (∀ φ ∈ Y, φ z ∈ Subgroup.upperCentralSeries G k) → ∀ x, w (z*x) = w x := by
  apply words_on_faces (I := Fin (k+1)) (Fintype.card_fin _) Y w hw 0
  simpa only [Nat.card_eq_fintype_card (α := Finset (Fin (k+1))), Fintype.card_finset,
    Fintype.card_fin, pow_succ', mul_assoc] using Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)

theorem uniform_word_gap {A G : Type} [Group A] [Finite A] [Group G] {k : ℕ}
    (hk : Subgroup.upperCentralSeries G k = ⊤)
    (Y : Set (A →* G)) (w : A → G) (hw : w ∈ Subgroup.closure {g : A → G |
      (∃ φ ∈ Y, g = ⇑φ) ∨ (∃ y, g = fun _ => y)})
    (x : A) (hx : w x ≠ 1) :
    Nat.card A ≤ 2 ^ k * Nat.card {a | w a ≠ 1} := by
  by_contra! h
  have he := word_invariance (k := k) Y w hw h
  have ht : ∀ z, w z = w x := by
    intro z
    simpa only [div_mul_cancel] using he (z / x) (fun _ _ => by rw [hk]; exact Subgroup.mem_top _) x
  have hf : {a | w a ≠ 1} = univ := eq_univ_of_forall fun a => (ht a).trans_ne hx
  rw [hf, Nat.card_coe_set_eq, Set.ncard_univ] at h
  exact h.not_ge (Nat.le_mul_of_pos_left _ (by positivity))

end PowerTest

namespace PowerTest

theorem failure_ratio {A : Type} [Finite A] [Nonempty A] {B : ℕ}
    (S : Set A) (h : Nat.card A ≤ B * Nat.card (Sᶜ : Set A)) (hB : 0 < B) :
    (Nat.card S : ℝ) / Nat.card A ≤ 1 - 1 / (B : ℝ) := by
  have hx : (Nat.card A : ℝ) ≤ (B : ℝ) * Nat.card (Sᶜ : Set A) := by exact_mod_cast h
  have hsum : Nat.card S + Nat.card (Sᶜ : Set A) = Nat.card A := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
  have ht : (Nat.card S : ℝ) + Nat.card (Sᶜ : Set A) = Nat.card A := by exact_mod_cast hsum
  have hpG : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hpB : (0 : ℝ) < B := by exact_mod_cast hB
  field_simp
  nlinarith [congrArg (fun t : ℝ => (B : ℝ)*t) ht]

theorem word_ratio {A G : Type} [Group A] [Finite A] [Group G] [Group.IsNilpotent G]
    {k : ℕ} (hk : Group.nilpotencyClass G ≤ k)
    (Y : Set (A →* G)) (w : A → G) (hw : w ∈ Subgroup.closure {g : A → G |
      (∃ φ ∈ Y, g = ⇑φ) ∨ (∃ y, g = fun _ => y)})
    (x : A) (hx : w x ≠ 1) :
    (Nat.card {a | w a = 1} : ℝ) / Nat.card A ≤ 1 - 1 / (2 : ℝ) ^ k := by
  have hf := uniform_word_gap (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hk)
      Y w hw x hx
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    failure_ratio {a | w a = 1} hf (by positivity)

theorem ordinary_ratio {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    {n k : ℕ} (hk : Group.nilpotencyClass G ≤ k) (hn : ¬ Monoid.exponent G ∣ n) :
    (Nat.card {x : G | x^n = 1} : ℝ) / Nat.card G ≤ 1 - 1 / (2 : ℝ) ^ k := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one,not_forall] at hn
  obtain ⟨x,hx⟩ := hn
  refine word_ratio hk {MonoidHom.id G} (fun y => y^n) ?_ x hx
  have hh : (fun y : G => y^n) = (fun y : G => y)^n := by funext y; rw [Pi.pow_apply]
  rw [hh]
  apply Subgroup.pow_mem
  apply Subgroup.subset_closure
  exact Or.inl ⟨MonoidHom.id G,Set.mem_singleton _,rfl⟩

theorem fixed_class_sup (n k : ℕ) :
    sSup {r : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
      Group.nilpotencyClass G ≤ k ∧ ¬ Monoid.exponent G ∣ n ∧
      r = (Nat.card {x : G | x^n = 1} : ℝ) / Nat.card G} ≤
    1 - 1 / (2 : ℝ) ^ k := by
  generalize he : {r : ℝ | _} = S
  by_cases hs : S.Nonempty
  · apply csSup_le hs
    rw [← he]
    rintro r ⟨G,iG,fG,iN,hk,hn,rfl⟩
    exact ordinary_ratio hk hn
  · rw [Set.not_nonempty_iff_eq_empty.mp hs,Real.sSup_empty,sub_nonneg]
    apply div_le_of_le_mul₀ (by positivity) (by norm_num)
    rw [one_mul]
    exact one_le_pow₀ (by norm_num)

end PowerTest

namespace PowerTest

theorem small_failure_invariance {G : Type} [Group G] [Finite G] {n k : ℕ} {φ : MulAut G}
    (h : 2 ^ k * Nat.card ((X n φ)ᶜ : Set G) < Nat.card G) :
    ∀ u ∈ Subgroup.upperCentralSeries G k, ∀ x : G,
        ((List.range n).map fun i => (φ ^ i) (u*x)).prod = ((List.range n).map fun i => (φ ^ i) x).prod := by
  let Y := range (fun i : ℕ => (φ ^ i).toMonoidHom)
  let w : G → G := fun x => ((List.range n).map fun i => (φ ^ i) x).prod
  have hw : w ∈ Subgroup.closure {g : G → G |
      (∃ ψ ∈ Y, g = ⇑ψ) ∨ (∃ y, g = fun _ => y)} := by
    let v := fun i : ℕ => fun x : G => (φ ^ i) x
    have he : w = ((List.range n).map v).prod := by
      funext x
      exact (by simpa only [List.map_map, Function.comp_def, Pi.evalMonoidHom_apply, v] using
        (map_list_prod (Pi.evalMonoidHom (fun _ : G => G) x) ((List.range n).map v)).symm)
    rw [he]
    apply Subgroup.list_prod_mem
    intro g hg
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hg
    apply Subgroup.subset_closure
    exact Or.inl ⟨_,mem_range_self i,rfl⟩
  intro z hz x
  refine word_invariance Y w hw h z ?_ x
  rintro ψ ⟨i,rfl⟩
  have hh := Subgroup.mem_map_of_mem (φ^i).toMonoidHom hz
  rw [Subgroup.characteristic_iff_map_eq.mp inferInstance (φ^i)] at hh
  exact hh

theorem nilpotent_gap {G : Type} [Group G] [Finite G] {k n : ℕ} {φ : MulAut G}
    (hk : Subgroup.upperCentralSeries G k = ⊤) (hb : X n φ ≠ univ) :
    Nat.card G ≤ 2 ^ k * Nat.card ((X n φ)ᶜ : Set G) := by
  by_contra! h
  obtain ⟨x,hx⟩ := exists_failure hb
  have hh := small_failure_invariance h x (by rw [hk]; exact Subgroup.mem_top _) 1
  exact hx (by simpa using hh)

theorem layer_pull {G : Type} [Group G] [Finite G] {n k M : ℕ} {φ : MulAut G}
    (hi : ∀ u ∈ Subgroup.upperCentralSeries G k, ∀ x : G,
        ((List.range n).map fun i => (φ ^ i) (u*x)).prod = ((List.range n).map fun i => (φ ^ i) x).prod)
    (hg : Nat.card (G ⧸ Subgroup.upperCentralSeries G k) ≤ M * Nat.card
      {v : G ⧸ Subgroup.upperCentralSeries G k |
        ∃ x : G, QuotientGroup.mk' (Subgroup.upperCentralSeries G k) x = v ∧
          ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1}) :
    Nat.card G ≤ M * Nat.card ((X n φ)ᶜ : Set G) := by
  let K := Subgroup.upperCentralSeries G k
  let q := QuotientGroup.mk' K
  refine pull_gap q (QuotientGroup.mk'_surjective K) _ _ ?_ hg
  rintro x ⟨y,hq,hy⟩ hx
  have hxy : x / y ∈ K := QuotientGroup.eq_iff_div_mem.mp hq.symm
  have h := hi _ hxy y
  rw [div_mul_cancel] at h
  exact hy (h.symm.trans hx)

end PowerTest

namespace PowerTest

open scoped commutatorElement

theorem normal_lines {G : Type} [Group G] (h : ∀ x y : G, Commute (y⁻¹*x*y) x) :
    ∀ x : G, ∃ N : Subgroup G, N.Normal ∧ x ∈ N ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v := by
  intro x
  let N := Subgroup.normalClosure ({x} : Set G)
  refine ⟨N,inferInstance,Subgroup.subset_normalClosure (Set.mem_singleton x),?_⟩
  have hh : N ≤ Subgroup.centralizer (N : Set G) := by
    unfold N Subgroup.normalClosure
    rw [Subgroup.centralizer_closure, Subgroup.closure_le]
    intro a ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro b hb
    obtain ⟨y,hy,ha⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨z,hz,hb⟩ := Group.mem_conjugatesOfSet_iff.mp hb
    rw [Set.mem_singleton_iff] at hy hz
    subst y z
    obtain ⟨p,rfl⟩ := isConj_iff.mp ha
    obtain ⟨q,rfl⟩ := isConj_iff.mp hb
    have hc := (h x (q⁻¹*p)).map (MulAut.conj p)
    simp only [MulAut.conj_apply] at hc
    rw [show p * ((q⁻¹*p)⁻¹*x*(q⁻¹*p)) * p⁻¹ = q*x*q⁻¹ by group] at hc
    exact hc.eq
  exact fun a ha b hb => Subgroup.mem_centralizer_iff.mp (hh hb) a ha

theorem comm_mem_r {G : Type} [Group G] {N : Subgroup G} (h : N.Normal)
    (x : G) {y : G} (hy : y ∈ N) : ⁅x,y⁆ ∈ N := by
  rw [commutatorElement_def]
  exact N.mul_mem (h.conj_mem _ hy _) (N.inv_mem hy)

theorem comm_mem_l {G : Type} [Group G] {N : Subgroup G} (h : N.Normal)
    {x : G} (hx : x ∈ N) (y : G) : ⁅x,y⁆ ∈ N := by
  rw [← commutatorElement_inv]
  exact N.inv_mem (comm_mem_r h y hx)

theorem comm_r {G : Type} [Group G] (h : ∀ x : G, ∃ N : Subgroup G, N.Normal ∧ x ∈ N ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (x y : G) : Commute ⁅x,y⁆ y := by
  obtain ⟨N,hn,hy,hc⟩ := h y
  exact hc _ (comm_mem_r hn _ hy) _ hy

theorem comm_repeat {G : Type} [Group G] (h : ∀ x : G, ∃ N : Subgroup G, N.Normal ∧ x ∈ N ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (x y z : G) : Commute ⁅⁅x,y⁆,z⁆ y := by
  obtain ⟨N,hn,hy,hc⟩ := h y
  exact hc _ (comm_mem_l hn (comm_mem_r hn _ hy) _) _ hy

theorem engel_swap {G : Type} [Group G] (h : ∀ x : G, ∃ N : Subgroup G, N.Normal ∧ x ∈ N ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (x y z : G) : ⁅⁅x,y⁆,z⁆ = ⁅⁅x,z⁆,y⁆⁻¹ := by
  let u := ⁅x,y⁆
  let v := ⁅x,z⁆
  have hc : Commute ⁅v,y⁆ (y*z) := (comm_r h v y).mul_right (comm_repeat h x z y)
  have he : ⁅x,y*z⁆ * ⁅v,y⁆ = u*v := by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc, mul_assoc]
    change u * (y * (v * (y⁻¹ * ⁅v,y⁆))) = u*v
    rw [← mul_assoc v, ← mul_assoc y, ← mul_assoc y, ← MulAut.conj_apply,
      conj_eq_commutatorElement_mul, (comm_r h y v).eq, mul_assoc,
      ← commutatorElement_inv v y, inv_mul_cancel, mul_one]
  have hp := (comm_r h x (y*z)).mul_left hc
  rw [he] at hp
  have h₁ : ⁅v,y*z⁆ = ⁅v,y⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, (comm_r h x z).commutator_eq]
    simp
  have h₂ : ⁅u,y*z⁆ = ⁅u,z⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, (comm_r h x y).commutator_eq, one_mul]
    exact (comm_repeat h x y z).symm.mul_inv_cancel
  have h₃ : Commute u ⁅v,y⁆ := by
    obtain ⟨N,hn,hy,hnc⟩ := h y
    exact hnc _ (comm_mem_r hn _ hy) _ (comm_mem_r hn _ hy)
  have ht := hp.commutator_eq
  rw [commutatorElement_mul_left_eq_conj_mul,h₁,h₂,h₃.mul_inv_cancel] at ht
  exact mul_eq_one_iff_eq_inv.mp (mul_eq_one_comm.mp ht)

theorem engel_cycle {G : Type} [Group G] (h : ∀ x : G, ∃ N : Subgroup G, N.Normal ∧ x ∈ N ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (x y z : G) : ⁅⁅x,y⁆,z⁆ = ⁅⁅y,z⁆,x⁆ := by
  rw [engel_swap h y, ← commutatorElement_inv x y, commutatorElement_inv_left,
    (comm_r h z ⁅x,y⁆).symm.inv_mul_cancel, commutatorElement_inv]

theorem engel_order {G : Type} [Group G] (h : ∀ x : G, ∃ N : Subgroup G, N.Normal ∧ x ∈ N ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (x y z : G) : ⁅⁅x,y⁆,z⁆ ^ 3 = 1 := by
  have hw := commutatorElement_commutatorElement_conj_mul x y z
  have hh : ∀ a b c : G, ⁅⁅a,b⁆,b*c*b⁻¹⁆ = ⁅⁅a,b⁆,c⁆ := by
    intro a b c
    have he := conjugate_commutatorElement ⁅a,b⁆ c b
    rw [(comm_repeat h a b c).symm.mul_inv_cancel, (comm_r h a b).symm.mul_inv_cancel] at he
    exact he.symm
  rw [hh,hh,hh,engel_cycle h z,← engel_cycle h x,← pow_two, ← pow_succ] at hw
  exact hw

theorem engel_class {G : Type} [Group G] (h : ∀ x y : G, Commute (y⁻¹*x*y) x) :
    Subgroup.upperCentralSeries G 3 = ⊤ := by
  have hn := normal_lines h
  have hp : ∀ a b c d : G, ⁅⁅⁅a,b⁆,c⁆,d⁆ = ⁅⁅a,b⁆,⁅c,d⁆⁆ := by
    intro a b c d
    rw [engel_cycle hn a b c,engel_swap hn ⁅b,c⁆,engel_cycle hn b c d,
      engel_swap hn ⁅c,d⁆ b,inv_inv,engel_cycle hn ⁅c,d⁆]
  refine top_unique (fun a _ => Subgroup.mem_upperCentralSeries_succ_iff.mpr (fun b =>
    Subgroup.mem_upperCentralSeries_succ_iff.mpr (fun c =>
      Subgroup.mem_upperCentralSeries_succ_iff.mpr (fun d => ?_))))
  apply Subgroup.mem_bot.mpr
  have hi : ⁅⁅a,b⁆,⁅c,d⁆⁆ = ⁅⁅a,b⁆,⁅c,d⁆⁆⁻¹ := by
    rw [commutatorElement_inv, ← hp c d a b, engel_cycle hn ⁅c,d⁆]
  have h₂ : ⁅⁅a,b⁆,⁅c,d⁆⁆ ^ 2 = 1 := by
    rw [pow_two]
    exact mul_eq_one_iff_eq_inv.mpr hi
  have h₃ := engel_order hn a b ⁅c,d⁆
  rw [pow_succ,h₂,one_mul] at h₃
  exact (hp a b c d).trans h₃

end PowerTest

namespace PowerTest

theorem eight_shifts {G : Type} [Group G] [Finite G] {n : ℕ} {φ : MulAut G}
    (h : 8 * Nat.card ((X n φ)ᶜ : Set G) < Nat.card G) (a b : G) :
    ∃ β : MulAut G, a ∈ X n β ∧ ∀ y ∈ ({b,a*b,a⁻¹*b} : Set G), y ∈ X n β ∧ y⁻¹ ∈ X n β := by
  let f : Fin 8 → G := ![1,a,b,b⁻¹,a*b,(a*b)⁻¹,a⁻¹*b,(a⁻¹*b)⁻¹]
  obtain ⟨t,hg⟩ := universal_shift (X n φ) (by rw [Nat.card_fin]; exact h) f
  have ht : ((List.range n).map fun i => (φ ^ i) t).prod = 1 := by
    change t ∈ X n φ
    simpa only [f,Matrix.cons_val_zero,one_mul] using hg 0
  let β := MulAut.conj t*φ
  have hv : ∀ i, f i ∈ X n β := by
    intro i
    have he := twist_formula φ t (f i) n
    rw [ht,mul_one] at he
    exact he.trans (hg i)
  refine ⟨β,hv 1, fun y hy => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨hv 2,hv 3⟩
  · exact ⟨hv 4,hv 5⟩
  · exact ⟨hv 6,hv 7⟩

theorem three_test {G : Type} [Group G] (β : MulAut G) (x : G)
    (hx : x ∈ X 3 β ∧ x⁻¹ ∈ X 3 β) :
    x*β x*(β^2) x = 1 ∧ x*(β^2) x*β x = 1 := by
  simp only [X,mem_ofPred_eq,show List.range 3 = [0,1,2] by rfl, List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_zero,pow_one,
    MulAut.one_apply,map_inv] at hx
  refine ⟨by simpa only [mul_assoc] using hx.1,?_⟩
  have hh := congrArg Inv.inv hx.2
  simp only [mul_inv_rev, inv_inv, inv_one] at hh
  rw [mul_assoc, mul_eq_one_comm]
  exact hh

theorem orbit_pair {G : Type} [Group G] (F H : MulAut G) {a b : G}
    (hb : b*F b*H b = 1) (hab : a*b*F (a*b)*H (a*b) = 1) :
    b⁻¹*a*b*F a = F b*(H a)⁻¹*(F b)⁻¹ := by
  rw [mul_eq_one_iff_eq_inv] at hb hab
  rw [map_mul H,mul_inv_rev,map_mul F,← hb] at hab
  calc
    _ = b⁻¹*(a*b*(F a*F b))*(F b)⁻¹ := by group
    _ = _ := by rw [hab]; group

theorem orbit_comm {G : Type} [Group G] (F H : MulAut G) {a b : G}
    (hb : b*F b*H b = 1) (hab : a*b*F (a*b)*H (a*b) = 1)
    (hab' : a⁻¹*b*F (a⁻¹*b)*H (a⁻¹*b) = 1) :
    Commute (b⁻¹*a*b) (F a) := by
  have h := orbit_pair F H hb hab
  have hh := congrArg Inv.inv (orbit_pair F H hb hab')
  simp only [map_inv,mul_inv_rev,inv_inv] at hh
  exact h.trans (by simpa only [mul_assoc] using hh.symm)

theorem cubic_engel {G : Type} [Group G] [Finite G] {φ : MulAut G}
    (h : 8 * Nat.card ((X 3 φ)ᶜ : Set G) < Nat.card G) :
    ∀ x y : G, Commute (y⁻¹*x*y) x := by
  intro a b
  obtain ⟨β,ha,hh⟩ := eight_shifts h a b
  have hb := three_test β b (hh b (by simp))
  have hp := three_test β (a*b) (hh _ (by simp))
  have hm := three_test β (a⁻¹*b) (hh _ (by simp))
  have hc := (orbit_comm β (β^2) hb.1 hp.1 hm.1).mul_right
    (orbit_comm (β^2) β hb.2 hp.2 hm.2)
  have he : a * (β a * (β^2) a) = 1 := by
    simpa only [X,mem_ofPred_eq,show List.range 3 = [0,1,2] by rfl, List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_zero,pow_one,
      MulAut.one_apply] using ha
  nth_rw 2 [mul_eq_one_iff_eq_inv.mp he]
  exact hc.inv_right

theorem cubic_gap {G : Type} [Group G] [Finite G] (φ : MulAut G) (hb : X 3 φ ≠ univ) :
    Nat.card G ≤ 8 * Nat.card ((X 3 φ)ᶜ : Set G) := by
  by_contra! h
  exact h.not_ge (nilpotent_gap (engel_class (cubic_engel h)) hb)

theorem small_gap {G : Type} [Group G] [Finite G] {n : ℕ} (hn : 0 < n) (hm : n ≤ 3)
    (φ : MulAut G) (hb : X n φ ≠ univ) :
    Nat.card G ≤ 8 * Nat.card ((X n φ)ᶜ : Set G) := by
  by_contra! h
  rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl|rfl|rfl
  · obtain ⟨x,hx⟩ := exists_failure hb
    obtain ⟨β,ha,-⟩ := eight_shifts h x 1
    simp only [X,mem_ofPred_eq,show List.range 1 = [0] by rfl, List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_zero,MulAut.one_apply] at ha
    simp [ha] at hx
  · have he : Subgroup.upperCentralSeries G 1 = ⊤ := by
      rw [Subgroup.upperCentralSeries_one]
      refine top_unique (fun a _ => Subgroup.mem_center_iff.mpr (fun b => ?_))
      obtain ⟨β,ha,hh⟩ := eight_shifts h a b
      have ht : ∀ y ∈ X 2 β, β y = y⁻¹ := by
        intro y hy
        apply mul_eq_one_iff_eq_inv.mp
        rw [mul_eq_one_comm]
        simpa only [X,mem_ofPred_eq,show List.range 2 = [0,1] by rfl, List.map_cons,
          List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_zero,pow_one,
          MulAut.one_apply] using hy
      have ht' := ht _ (hh (a*b) (by simp)).1
      rw [map_mul,ht _ ha,ht _ (hh b (by simp)).1,← mul_inv_rev] at ht'
      exact inv_injective ht'
    have hh := nilpotent_gap he hb
    exact h.not_ge (hh.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 1 ≤ 8)))
  · exact h.not_ge (cubic_gap φ hb)

end PowerTest

namespace PowerTest

theorem power_two_example {m a : ℕ} (hm : m = 2^a) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
      Group.nilpotencyClass G ≤ m ∧ ¬ Monoid.exponent G ∣ m ∧
        2^m * Nat.card {x : G | x^m ≠ 1} ≤ Nat.card G := by
  have hm' : 0 < m := hm.symm ▸ pow_pos (by decide : 0 < 2) a
  obtain ⟨U,iU,fU,L,hk,h1,hmul,hu,_,he⟩ := triangle_model (p := 2) hm
  have hN : Group.IsNilpotent U := ⟨m,hk⟩
  have hzero : ∏ j ∈ Finset.range m, L 1 j = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hm') (h1 _ hm')
  have fail : ∀ x : U, x^m ≠ 1 ↔ ∀ j, j < m → L x j ≠ 0 := by
    intro x
    have hh := he x 1
    rw [one_pow,hzero] at hh
    simpa only [Finset.prod_ne_zero_iff,Finset.mem_range] using not_congr hh
  have hn : ¬ Monoid.exponent U ∣ m := by
    intro hn
    obtain ⟨x,hx⟩ := hu (fun _ => 1)
    exact ((fail x).mpr (fun j hj => by rw [hx _ hj]; exact one_ne_zero))
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hn x)
  refine ⟨U,iU,fU,hN,Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp hk,hn,?_⟩
  have nz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have rep : ∀ v : Fin m → ZMod 2, ∃ t : U, ∀ i : Fin m, L t i = v i := by
    intro v
    obtain ⟨x,hx⟩ := hu (fun i => if h : i < m then v ⟨i,h⟩ else 0)
    exact ⟨x,fun i => by simpa only [dif_pos i.isLt] using hx i i.isLt⟩
  choose t ht using rep
  let f : (Fin m → ZMod 2) × {x : U | x^m ≠ 1} → U := fun (v,x) => t v * x.val
  have hL : ∀ v (x : {x : U | x^m ≠ 1}) (i : Fin m), L (f (v,x)) i = v i + 1 := by
    intro v x i
    dsimp only [f]
    rw [hmul _ _ _ i.isLt,ht v i,nz _ ((fail _).mp x.property i i.isLt)]
  have hi : Function.Injective f := by
    rintro ⟨v,x⟩ ⟨w,y⟩ h
    have hvw : v = w := by
      funext i
      exact add_right_cancel ((hL v x i).symm.trans ((congrArg (fun u => L u i) h).trans (hL w y i)))
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show t v * x.val = t v * y.val from h)))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card] at h
  exact h

theorem fixed_class_sharp {m a : ℕ} (hm : m = 2^a) :
    sSup {r : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
      Group.nilpotencyClass G ≤ m ∧ ¬ Monoid.exponent G ∣ m ∧
      r = (Nat.card {x : G | x^m = 1} : ℝ) / Nat.card G} =
    1 - 1 / (2 : ℝ) ^ m := by
  apply le_antisymm (fixed_class_sup m m)
  obtain ⟨G,iG,fG,hG,hk,hn,hb⟩ := power_two_example hm
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro r ⟨A,iA,fA,hA,ha,hn,rfl⟩
    exact (ordinary_ratio ha hn).trans (sub_le_self _ (by positivity))
  · refine ⟨G,iG,fG,hG,hk,hn,?_⟩
    apply le_antisymm _ (ordinary_ratio hk hn)
    let S := {x : G | x^m = 1}
    have hx : (2 : ℝ)^m * Nat.card (Sᶜ : Set G) ≤ Nat.card G := by
      exact_mod_cast (show 2^m * Nat.card (Sᶜ : Set G) ≤ Nat.card G from hb)
    have hsum : Nat.card S + Nat.card (Sᶜ : Set G) = Nat.card G := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
    have ht : (Nat.card S : ℝ) + Nat.card (Sᶜ : Set G) = Nat.card G := by exact_mod_cast hsum
    have hpG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
    change _ ≤ (Nat.card S : ℝ) / Nat.card G
    field_simp
    nlinarith [congrArg (fun t : ℝ => (2:ℝ)^m*t) ht]

end PowerTest

namespace PowerTest

theorem common_left_count {H G J : Type} [Group H] [Finite H] [Group G] [Finite G] [Finite J]
    (e : J → H →* G) (s : G → H) (hs : ∀ x j, e j (s x) = x)
    {L : ℕ} (S : Set H) (T : Set G)
    (hw : ∀ u ∈ S, ∃ j, e j u ∈ T) (hl : Nat.card H ≤ L * Nat.card S) :
    Nat.card G ≤ (L * Nat.card J) * Nat.card T := by
  choose j hj using (fun u : S => hw u.val u.property)
  let f : S × G → H × J × T := fun (u,x) =>
    (s x*u.val, j u, ⟨e (j u) u.val, hj u⟩)
  have hi : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    have h₁ : s x*u.val = s y*v.val := congrArg Prod.fst h
    have h₂ : j u = j v := congrArg (fun z => z.2.1) h
    have h₃ : e (j u) u.val = e (j v) v.val := congrArg (fun z => z.2.2.val) h
    have he := congrArg (e (j u)) h₁
    rw [map_mul,map_mul,hs,hs,h₃,h₂] at he
    have hxy := mul_right_cancel he
    subst y
    exact Prod.ext (Subtype.ext (mul_left_cancel h₁)) rfl
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := H))
  calc
    _ ≤ Nat.card G * (L * Nat.card S) := Nat.mul_le_mul_left _ hl
    _ = L * (Nat.card S * Nat.card G) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left L hh).trans_eq (by ring)

theorem interval_fill {I G : Type} [DecidableEq I] [Fintype I] [Group G] [Finite G]
    (S : Set G) (x : G) (hx : x ∉ S)
    (h : Nat.card (Finset I) * Nat.card (Sᶜ : Set G) < Nat.card G)
    (H : Subgroup (Finset I → G)) (i : I)
    (hc : ∀ x : G, (fun _ => x) ∈ H)
    (hf : ∀ j, j ≠ i → ∀ x : G, (fun T : Finset I => if j ∈ T then x else 1) ∈ H) :
    ∃ f ∈ H, f Finset.univ ∉ S ∧ ∀ T, T ≠ Finset.univ → i ∈ T → f T ∈ S := by
  let D := (Finset.univ : Finset I).erase i
  let Y := ({MonoidHom.id G} : Set (G →* G))
  obtain ⟨f,hf',he,hg⟩ := fill_faces Y S (by omega) H i hc hf x 1 (by
    intro φ _
    simp only [map_one,ite_self]
    exact hc _) D (Finset.notMem_erase _ _)
  refine ⟨f,hf' _ (Set.mem_singleton _),?_,?_⟩
  · simpa only [he _ (Finset.subset_univ _),ite_self,one_mul] using hx
  · intro T ht hi
    apply hg T
    intro hD
    apply ht
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    by_cases hji : j = i
    · exact hji.symm ▸ hi
    · exact hD (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)

end PowerTest

namespace PowerTest

theorem iterate_layer {G : Type} [Group G] (β : MulAut G) {k : ℕ}
    (h : ∀ x, β x * x⁻¹ ∈ Subgroup.upperCentralSeries G k) (r : ℕ) (x : G) :
    (β ^ r) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hm := (Subgroup.upperCentralSeries G k).mul_mem (h ((β^r) x)) ih
    rw [pow_succ', MulAut.mul_apply]
    simpa only [mul_assoc,inv_mul_cancel_left] using hm

theorem lifted_functions {G I : Type} [Group G] [DecidableEq I] (i : I)
    (P : Subgroup (Finset I → G)) (n k : ℕ)
    (hp : ∀ y : G, (fun _ => y) ∈ P) (he : ∀ j, j ≠ i → ∀ y : G, (fun T : Finset I => if j ∈ T then y else 1) ∈ P)
    (hv : ∀ y ∈ Subgroup.upperCentralSeries G (k+1), (fun T : Finset I => if i ∈ T then y else 1) ∈ P)
    (hq : ∀ j, j ≠ i → ∀ y ∈ Subgroup.upperCentralSeries G k,
      (fun T : Finset I => if i ∈ T ∧ j ∈ T then y else 1) ∈ P)
    (φ : MulAut G) (t : G)
    (hi : ∀ x, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k)
    (hc : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.center G)
    (w : G → G) (hw : ∀ y, w y = ((List.range n).map fun i => (φ ^ i) (y*t)).prod) :
    ∃ H : Subgroup (Finset I → G), H ≤ P ∧ (∀ y : G, (fun _ => y) ∈ H) ∧
      (∀ j, j ≠ i → ∀ y : G, (fun T : Finset I => if j ∈ T then y else 1) ∈ H) ∧
      (∀ f ∈ H, (fun T : Finset I => if i ∈ T then w (f T) else f T ^ n) ∈ P) := by
  let β := MulAut.conj t * φ
  let b : ℕ → (Finset I → G) →* (Finset I → G) := fun r =>
    { toFun := fun f T => if i ∈ T then (β^r) (f T) else f T
      map_one' := by funext T; simp
      map_mul' := by intro f g; funext T; by_cases h : i ∈ T <;> simp [h] }
  let H := ⨅ r, P.comap (b r)
  have mem : ∀ f, f ∈ H ↔ ∀ r, b r f ∈ P := fun f => Subgroup.mem_iInf
  have up : Subgroup.upperCentralSeries G k ≤ Subgroup.upperCentralSeries G (k+1) :=
    Subgroup.upperCentralSeries_mono G (by omega)
  refine ⟨H,?_,?_,?_,?_⟩
  · intro f hf
    have heq : b 0 f = f := by funext T; simp [b]
    exact heq ▸ (mem f).mp hf 0
  · intro y
    apply (mem _).mpr
    intro r
    have hy := P.mul_mem (hv _ (up (iterate_layer β hi r y))) (hp y)
    convert hy using 1
    funext T
    by_cases h : i ∈ T <;> simp [b,h]
  · intro j hj y
    apply (mem _).mpr
    intro r
    have hy := P.mul_mem (hq j hj _ (iterate_layer β hi r y)) (he j hj y)
    convert hy using 1
    funext T
    by_cases h : i ∈ T <;> by_cases h' : j ∈ T <;> simp [b,h,h']
  · intro f hf
    have hh : ((List.range n).map fun r => b r f).prod ∈ P := by
      apply P.list_prod_mem
      intro g hg
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
      exact (mem _).mp hf r
    have hcent : Subgroup.center G ≤ Subgroup.upperCentralSeries G (k+1) := by
      rw [← Subgroup.upperCentralSeries_one]
      exact Subgroup.upperCentralSeries_mono G (by omega)
    have hy := P.mul_mem hh (hv _ (hcent (hc t)))
    convert hy using 1
    funext T
    rw [Pi.mul_apply]
    let e := Pi.evalMonoidHom (fun _ : Finset I => G) T
    have hl := map_list_prod e ((List.range n).map fun r => b r f)
    simp only [e,Pi.evalMonoidHom_apply,List.map_map,Function.comp_def] at hl
    rw [hl]
    by_cases h : i ∈ T
    · simp only [b, MonoidHom.coe_mk, OneHom.coe_mk, if_pos h, hw]
      exact (twist_formula φ t (f T) n).symm
    · simp [b,h]

open scoped commutatorElement

theorem lifted_kernel {G I : Type} [Group G] [DecidableEq I] (i : I)
    (H P : Subgroup (Finset I → G)) (hp : H ≤ P) (n : ℕ)
    (w : G → G) (hw : ∀ x, w x ∈ Subgroup.center G)
    (hl : ∀ f ∈ H, (fun T : Finset I => if i ∈ T then w (f T) else f T ^ n) ∈ P) :
    ∃ K : Subgroup H, K.Normal ∧ (∀ u : H, u^n ∈ K ↔ (fun T : Finset I => if i ∈ T then w (u.val T) else 1) ∈ P) ∧
      ∀ u v : H, ⁅u^n,v⁆ ∈ K := by
  let v : H →* (Finset I → G) :=
    { toFun := fun u T => if i ∈ T then u.val T else 1
      map_one' := by funext T; simp
      map_mul' := by intro u v; funext T; by_cases h : i ∈ T <;> simp [h] }
  let K := P.comap v
  let W : H → Finset I → G := fun u T => if i ∈ T then w (u.val T) else 1
  have corr : ∀ u : H, v (u^n) * (W u)⁻¹ ∈ P := by
    intro u
    have h := P.mul_mem (P.pow_mem (hp u.property) n) (P.inv_mem (hl _ u.property))
    convert h using 1
    funext T
    by_cases h : i ∈ T <;> simp [v,W,h]
  refine ⟨K,⟨?_⟩,?_,?_⟩
  · intro u hu y
    change v (y*u*y⁻¹) ∈ P
    have he : v (y*u*y⁻¹) = y.val * v u * y.val⁻¹ := by
      funext T
      by_cases h : i ∈ T <;> simp [v,h]
    rw [he]
    exact P.mul_mem (P.mul_mem (hp y.property) hu) (P.inv_mem (hp y.property))
  · intro u
    change v (u^n) ∈ P ↔ W u ∈ P
    constructor
    · intro hv
      have h := P.mul_mem (P.inv_mem (corr u)) hv
      simpa using h
    · intro hW
      simpa using P.mul_mem (corr u) hW
  · intro u y
    change v ⁅u^n,y⁆ ∈ P
    have he : v ⁅u^n,y⁆ = ⁅v (u^n) * (W u)⁻¹, y.val⁆ := by
      funext T
      by_cases h : i ∈ T
      · have hc : Commute (w (u.val T)) (y.val T) :=
          (Subgroup.mem_center_iff.mp (hw (u.val T)) _).symm
        rw [commutatorElement_mul_left_eq_conj_mul]
        have he' : ⁅(W u)⁻¹,y.val⁆ T = 1 := by
          simpa only [commutatorElement_def,Pi.mul_apply,Pi.inv_apply,W,if_pos h] using
            hc.inv_left.commutator_eq
        rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,he',mul_one,Pi.inv_apply,mul_inv_cancel,one_mul]
        simp [commutatorElement_def,v,h]
      · simp [commutatorElement_def,v,W,h]
    rw [he,commutatorElement_def]
    exact P.mul_mem (P.mul_mem (P.mul_mem (corr u) (hp y.property)) (P.inv_mem (corr u)))
      (P.inv_mem (hp y.property))

end PowerTest

namespace PowerTest

open scoped commutatorElement

theorem central_cube_quotient {G J : Type} [Group G] [Finite G] [Finite J]
    (H : Subgroup (J → G)) (K : Subgroup H) [K.Normal] {n L : ℕ}
    (hc : ∀ u v : H, ⁅u^n,v⁆ ∈ K)
    (hb : ∃ u : H, u^n ∉ K)
    (core : ∀ (A : Type) [Group A] [Finite A], (∀ y : A, y^n ∈ Subgroup.center A) →
      ((∃ p : ℕ, p.Prime ∧ IsPGroup p G) → ∃ p : ℕ, p.Prime ∧ IsPGroup p A) →
      (∃ y : A, y ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {y : A | y ^ n ≠ 1}) :
    Nat.card H ≤ L * Nat.card {u : H | u^n ∉ K} := by
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  have eq : ∀ x, q x = 1 ↔ x ∈ K := fun x => QuotientGroup.eq_one_iff _
  refine pull_gap q hq _ {y | y^n ≠ 1} ?_ (core _ ?_ ?_ ?_)
  · intro u hu hu'
    apply hu
    rw [← map_pow]
    exact (eq _).mpr hu'
  · intro y
    obtain ⟨u,rfl⟩ := hq y
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨v,rfl⟩ := hq x
    have h := (eq _).mpr (hc u v)
    rw [map_commutatorElement,map_pow] at h
    exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  · rintro ⟨p,hp,hG⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp hG
    have hJ : IsPGroup p (J → G) :=
      IsPGroup.iff_card.mpr ⟨a*Nat.card J,by rw [Nat.card_fun,ha,pow_mul]⟩
    exact ⟨p,hp,(hJ.to_subgroup H).to_quotient K⟩
  · obtain ⟨x,hx⟩ := hb
    exact ⟨q x, by rw [← map_pow]; exact mt (eq _).mp hx⟩

theorem lifted_count {G I : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I] (i : I)
    (H P : Subgroup (Finset I → G)) {n L : ℕ} (hL : 1 ≤ L)
    (hp : H ≤ P) (hc : ∀ y : G, (fun _ => y) ∈ H)
    (he : ∀ j, j ≠ i → ∀ y : G, (fun T : Finset I => if j ∈ T then y else 1) ∈ H)
    (ht : ∀ f ∈ P, (∀ T, T ≠ Finset.univ → f T = 1) → f Finset.univ = 1) (w : G → G) (hw : ∀ x, w x ∈ Subgroup.center G)
    (hl : ∀ f ∈ H, (fun T : Finset I => if i ∈ T then w (f T) else f T ^ n) ∈ P)
    (hb : ∃ x, w x ≠ 1)
    (core : ∀ (A : Type) [Group A] [Finite A], (∀ y : A, y^n ∈ Subgroup.center A) →
      ((∃ p : ℕ, p.Prime ∧ IsPGroup p G) → ∃ p : ℕ, p.Prime ∧ IsPGroup p A) →
      (∃ y : A, y ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {y : A | y ^ n ≠ 1}) :
    Nat.card G ≤ L * Nat.card (Finset I) * Nat.card {x | w x ≠ 1} := by
  let S := {x | w x = 1}
  by_cases h : Nat.card G ≤ Nat.card (Finset I) * Nat.card (Sᶜ : Set G)
  · exact h.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hL))
  obtain ⟨K,hK,hiff,hcomm⟩ := lifted_kernel i H P hp n w hw hl
  have hbad : ∃ u : H, u^n ∉ K := by
    obtain ⟨x,hx⟩ := hb
    obtain ⟨f,hf,hu,hf'⟩ := interval_fill S _ hx (lt_of_not_ge h) H i hc he
    refine ⟨⟨f,hf⟩,fun h' => hu ?_⟩
    have hz := ht _ ((hiff _).mp h') (by
      intro T hT
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        exact hf' T hT hi
      · rw [if_neg hi])
    rwa [if_pos (Finset.mem_univ _)] at hz
  let e : Finset I → H →* G := fun T =>
    (Pi.evalMonoidHom (fun _ : Finset I => G) T).comp H.subtype
  let s : G → H := fun x => ⟨_,hc x⟩
  refine common_left_count e s (fun _ _ => rfl) _ _ ?_
    (central_cube_quotient H K hcomm hbad core)
  intro u hu
  by_contra! hh
  apply hu
  rw [hiff]
  have eq : (fun T : Finset I => if i ∈ T then w (u.val T) else 1) = 1 := by
    funext T
    have h : w (u.val T) = 1 := not_ne_iff.mp (show ¬ w (e T u) ≠ 1 from hh T)
    simp [h]
  rw [eq]
  exact P.one_mem

theorem higher_twisted_gap {G : Type} [Group G] [Finite G] {φ : MulAut G}
    {n k L : ℕ} (hL : 1 ≤ L) (hb : X n φ ≠ univ)
    (hc : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.center G)
    (hi : ∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k)
    (core : ∀ (A : Type) [Group A] [Finite A], (∀ y : A, y^n ∈ Subgroup.center A) →
      ((∃ p : ℕ, p.Prime ∧ IsPGroup p G) → ∃ p : ℕ, p.Prime ∧ IsPGroup p A) →
      (∃ y : A, y ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {y : A | y ^ n ≠ 1}) :
    Nat.card G ≤ L * 2^(k+2) * Nat.card ((X n φ)ᶜ : Set G) := by
  obtain ⟨t,ht⟩ := hi
  let w := fun x : G => ((List.range n).map fun i => (φ ^ i) (x*t)).prod
  have hbad : ∃ x : G, w x ≠ 1 := by
    obtain ⟨x,hx⟩ := exists_failure hb
    refine ⟨x/t,?_⟩
    unfold w
    rwa [div_mul_cancel]
  let i : Fin (k+2) := 0
  obtain ⟨P,hp,he,hv,hq,_,htop⟩ := cube_group (G := G) (k := k+1) (Fintype.card_fin (k+2)) i
  obtain ⟨H,hle,hc',he',hl⟩ := lifted_functions i P n k hp he hv hq φ t ht hc w (fun _ => rfl)
  have hh := lifted_count i H P hL hle hc' he' htop w (fun x => hc (x*t)) hl hbad core
  rw [Nat.card_eq_fintype_card (α := Finset (Fin (k+2))), Fintype.card_finset,
    Fintype.card_fin] at hh
  exact shift_gap t _ hh

end PowerTest

namespace PowerTest

theorem central_minimal {n L k M : ℕ} (hsq : Squarefree n) (hL : 2 ≤ L)
    (hOrd : ∀ (A : Type) [Group A] [Finite A], (∀ y : A, y^n ∈ Subgroup.center A) →
      (∃ y : A, y ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {y : A | y ^ n ≠ 1})
    (h3 : ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G) (p : ℕ) (z : G),
      φ ^ n = 1 → p.Prime → p ∣ n → orderOf z = p →
      z ∈ Subgroup.center G → φ z = z → (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → z ∈ N) →
      (∀ x : G, x ∈ Subgroup.center G → φ x = x → x ∈ Subgroup.zpowers z) → (∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.zpowers z) →
      (¬ ∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k) → (∀ u ∈ Subgroup.upperCentralSeries G k, ∀ x : G,
        ((List.range n).map fun i => (φ ^ i) (u*x)).prod = ((List.range n).map fun i => (φ ^ i) x).prod) →
      (∃ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1) →
      Nat.card (G ⧸ Subgroup.upperCentralSeries G k) ≤ M * Nat.card
        {v : G ⧸ Subgroup.upperCentralSeries G k |
        ∃ x : G, QuotientGroup.mk' (Subgroup.upperCentralSeries G k) x = v ∧
          ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1})
    {G : Type} [Group G] [Finite G] {φ : MulAut G}
    (hp : φ ^ n = 1) (hb : X n φ ≠ univ)
    (hc : ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.center G)
    (hs : ∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ →
      ∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ N) :
    Nat.card G ≤ (2+L*2^(k+2)+2^k+M) * Nat.card ((X n φ)ᶜ : Set G) := by
  generalize hes : L * 2 ^ (k+2) = E
  generalize heq : 2 ^ k = D
  by_cases hi : ∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k
  · have ht := higher_twisted_gap (show 1 ≤ L by omega) hb hc hi
      (fun A _ _ ha _ hbad => hOrd A ha hbad)
    exact scale_bound ht (by rw [hes]; omega)
  by_cases hk : ∀ z : G, z ∈ Subgroup.center G → ((List.range n).map fun i => (φ ^ i) z).prod = 1
  · obtain ⟨p,z,hpr,hd,ho,hz,hf,hm,hcy⟩ := fixed_prime hp hb hc hs hk
    have hl := prime_line hsq hpr hd ho hm hk
    by_cases hh : Nat.card G ≤ 2^k * Nat.card ((X n φ)ᶜ : Set G)
    · exact scale_bound hh (by rw [heq]; omega)
    have hv := small_failure_invariance (lt_of_not_ge hh)
    have ht := h3 G φ p z hp hpr hd ho hz hf hm hl hcy hi hv (exists_failure hb)
    exact scale_bound (layer_pull hv ht) (by omega)
  · push Not at hk
    obtain ⟨z,hz,hne⟩ := hk
    exact scale_bound (central_translation φ z hz hne) (by omega)

theorem central_case {n L k M : ℕ} (hsq : Squarefree n) (hL : 2 ≤ L)
    (hOrd : ∀ (A : Type) [Group A] [Finite A], (∀ y : A, y^n ∈ Subgroup.center A) →
      (∃ y : A, y ^ n ≠ 1) → Nat.card A ≤ L * Nat.card {y : A | y ^ n ≠ 1})
    (h3 : ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G) (p : ℕ) (z : G),
      φ ^ n = 1 → p.Prime → p ∣ n → orderOf z = p →
      z ∈ Subgroup.center G → φ z = z → (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → z ∈ N) →
      (∀ x : G, x ∈ Subgroup.center G → φ x = x → x ∈ Subgroup.zpowers z) → (∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.zpowers z) →
      (¬ ∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k) → (∀ u ∈ Subgroup.upperCentralSeries G k, ∀ x : G,
        ((List.range n).map fun i => (φ ^ i) (u*x)).prod = ((List.range n).map fun i => (φ ^ i) x).prod) →
      (∃ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1) →
      Nat.card (G ⧸ Subgroup.upperCentralSeries G k) ≤ M * Nat.card
        {v : G ⧸ Subgroup.upperCentralSeries G k |
        ∃ x : G, QuotientGroup.mk' (Subgroup.upperCentralSeries G k) x = v ∧
          ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1}) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ (A : Type) [Group A] [Finite A] (α : MulAut A),
      α ^ n = 1 → X n α ≠ univ →
      (∀ x : A, ((List.range n).map fun i => (α ^ i) x).prod ∈ Subgroup.center A) →
      Nat.card A ≤ L * Nat.card ((X n α)ᶜ : Set A) := by
  refine ⟨2+L*2^(k+2)+2^k+M,by generalize L*2^(k+2) = E; generalize 2^k = D; omega,?_⟩
  intro G iG fG φ hp hb hc
  refine inherit_gap φ hp hb ?_
  intro A iA fA ψ q hq he hp' hb' hs
  refine central_minimal hsq hL hOrd h3 hp' hb' ?_ hs
  intro y
  obtain ⟨x,rfl⟩ := hq y
  rw [← transport_norm q he]
  exact central_surjection q hq (hc x)

theorem upper_surjection {G A : Type} [Group G] [Group A] (q : G →* A)
    (hq : Function.Surjective q) {k : ℕ} {x : G}
    (hx : x ∈ Subgroup.upperCentralSeries G k) :
    q x ∈ Subgroup.upperCentralSeries A k := by
  induction k generalizing x with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero,Subgroup.mem_bot] at hx
    rw [hx,map_one]
    exact Subgroup.one_mem _
  | succ k ih =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    obtain ⟨z,rfl⟩ := hq y
    rw [← map_commutatorElement]
    exact ih (Subgroup.mem_upperCentralSeries_succ_iff.mp hx z)

theorem inner_push {k : ℕ} {G A : Type} [Group G] [Group A]
    {φ : MulAut G} {ψ : MulAut A} (q : G →* A) (hq : Function.Surjective q)
    (he : ∀ x, q (φ x) = ψ (q x)) (hi : ∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k) :
    ∃ t : A, ∀ x : A, (MulAut.conj t * ψ) x * x⁻¹ ∈ Subgroup.upperCentralSeries A k := by
  obtain ⟨t,ht⟩ := hi
  refine ⟨q t, fun x => ?_⟩
  obtain ⟨x,rfl⟩ := hq x
  simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, he] using
    upper_surjection q hq (ht x)

theorem prime_groups_inner (k : ℕ) (rb : ∀ e d : ℕ, 0 < e → ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K]
      (f : Option (Fin d) → K), (∀ y : K, y ^ e = 1) →
      Nat.card (Subgroup.closure (range f)) ≤ B)
    {n : ℕ} (hn : 0 < n) (ht : ∃ k : ℕ, 0 < k ∧ ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) :
    ∃ B : ℕ, 0 < B ∧ ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G),
      (∃ p : ℕ, p.Prime ∧ IsPGroup p G) → φ ^ n = 1 → X n φ ≠ univ →
      (∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k) →
      Nat.card G ≤ B * Nat.card ((X n φ)ᶜ : Set G) := by
  have hsq : Squarefree n := by
    obtain ⟨k,_,hk⟩ := ht
    exact squarefree_of_index hn hk
  obtain ⟨L,hL,h⟩ := ordinary_prime_case rb hn hsq ht
  refine ⟨L*2^(k+2),by positivity,?_⟩
  rintro G iG fG φ ⟨p,hp,hG⟩ he hb hi
  have : Fact p.Prime := ⟨hp⟩
  refine inherit_gap φ he hb ?_
  intro A iA fA ψ q hq hqφ _ hb' hs
  have hA := hG.of_surjective q hq
  have : Nontrivial A := by
    obtain ⟨a,ha⟩ := exists_failure hb'
    exact ⟨_,_,ha⟩
  have hc := central_image hs hA.bot_lt_center.ne'
  refine higher_twisted_gap (show 1 ≤ L by omega) hb' hc (inner_push q hq hqφ hi) ?_
  intro B iB fB hz hpB hbad
  exact h B hz (hpB ⟨p,hp,hA⟩) hbad

theorem prime_inner_central (k : ℕ) (rb : ∀ e d : ℕ, 0 < e → ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K]
      (f : Option (Fin d) → K), (∀ y : K, y ^ e = 1) →
      Nat.card (Subgroup.closure (range f)) ≤ B)
    {n : ℕ} (hn : n.Prime) (ht : ∃ k : ℕ, 0 < k ∧ ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) :
    ∃ B : ℕ, 0 < B ∧ ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G),
      X n φ ≠ univ → (∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.center G) → (∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k) →
      Nat.card G ≤ B * Nat.card ((X n φ)ᶜ : Set G) := by
  obtain ⟨L,hL,h⟩ := central_bound rb hn.pos hn.squarefree ht (fun hnp => (hnp hn).elim)
  refine ⟨L*2^(k+2),by positivity,?_⟩
  intro G iG fG φ hb hc hi
  exact higher_twisted_gap (show 1 ≤ L by omega) hb hc hi (fun A _ _ ha _ hbad => h A ha hbad)

theorem general_gap {n L M : ℕ} (hL : 1 ≤ L)
    (hg : ∀ (A : Type) [Group A] [Finite A] (α : MulAut A),
      α ^ n = 1 → X n α ≠ univ →
      (∀ x : A, ((List.range n).map fun i => (α ^ i) x).prod ∈ Subgroup.center A) →
      Nat.card A ≤ L * Nat.card ((X n α)ᶜ : Set A))
    (h4 : ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G) (W : Subgroup G) [W.Normal],
      Subgroup.center G = ⊥ → φ ^ n = 1 → W ≠ ⊥ → W.map φ.toMonoidHom = W →
      (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → W ≤ N) →
      (∀ x : G, ∃ w ∈ W, (MulAut.conj x * φ)^n = MulAut.conj w) →
      (∃ x : G, (MulAut.conj x * φ)^n ≠ 1) →
      let C := Subgroup.centralizer (W : Set G)
      Nat.card (G ⧸ C) ≤ M * Nat.card
        {v : G ⧸ C | ∃ x : G, QuotientGroup.mk' C x = v ∧ (MulAut.conj x * φ)^n ≠ 1}) :
    ∃ B : ℕ, 0 < B ∧ ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G),
      φ^n = 1 → X n φ ≠ univ → Nat.card G ≤ B * Nat.card ((X n φ)ᶜ : Set G) := by
  refine ⟨L+M*L,by omega,?_⟩
  intro G iG fG φ hp hb
  refine inherit_gap φ hp hb ?_
  intro A iA fA ψ q hq he hp' hb' hs
  by_cases h : Subgroup.center A = ⊥
  · exact scale_bound (centerless_gap hL hg h4 hp' hb' h hs) (Nat.le_add_left _ _)
  · exact scale_bound (hg A ψ hp' hb' (central_image hs h)) (Nat.le_add_right _ _)

theorem sup_bound {n B : ℕ} (hB : 0 < B) (h : ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G),
      φ^n = 1 → X n φ ≠ univ → Nat.card G ≤ B * Nat.card ((X n φ)ᶜ : Set G)) :
    c n ≤ 1 - 1 / (B : ℝ) := by
  unfold c
  by_cases hr : (ratios n).Nonempty
  · apply csSup_le hr
    rintro r ⟨G,iG,fG,φ,hp,hb,rfl⟩
    exact failure_ratio (X n φ) (h G φ hp hb) hB
  · rw [Set.not_nonempty_iff_eq_empty.mp hr,Real.sSup_empty,sub_nonneg]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by simpa using
      (show (1 : ℝ) ≤ B by exact_mod_cast hB))

theorem sup_gap {n B : ℕ} (hB : 0 < B) (h : ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G),
      φ^n = 1 → X n φ ≠ univ → Nat.card G ≤ B * Nat.card ((X n φ)ᶜ : Set G)) :
    c n < 1 :=
  (sup_bound hB h).trans_lt (sub_lt_self _ (by positivity))

theorem concrete_three : c 3 ≤ 7 / 8 := by
  apply le_trans (sup_bound (n := 3) (B := 8) (by decide) (fun G _ _ φ _ hb => cubic_gap φ hb))
  norm_num

end PowerTest

open PowerTest

def H1 : Prop :=
  ∀ e d : ℕ, 0 < e → ∃ B : ℕ, ∀ (K : Type) [Group K] [Finite K]
      (f : Option (Fin d) → K), (∀ y : K, y ^ e = 1) →
      Nat.card (Subgroup.closure (range f)) ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Squarefree n → ¬ n.Prime →
    (∃ k : ℕ, 0 < k ∧ ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) →
    ∃ M : ℕ, ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (z : G),
      p.Prime → p ∣ n → orderOf z = p →
      Subgroup.center G = Subgroup.zpowers z →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → z ∈ N) →
      (∀ x : G, x ^ n ∈ Subgroup.center G) →
      (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) →
      (¬ ∃ (q : ℕ) (K : Subgroup G) (_ : K.Normal), q.Prime ∧ q ∣ n ∧ q ≠ p ∧
        K ≠ ⊤ ∧ IsPGroup q (G ⧸ K) ∧ ¬ q ∣ Nat.card K) →
      (∃ x : G, p*p ∣ orderOf x) →
      Nat.card G ≤ M * Nat.card {x : G | p*p ∣ orderOf x}

def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Squarefree n → (∃ k : ℕ, 0 < k ∧ ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) →
    ∃ k M : ℕ, 1 ≤ k ∧ ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G) (p : ℕ) (z : G),
      φ ^ n = 1 → p.Prime → p ∣ n → orderOf z = p →
      z ∈ Subgroup.center G → φ z = z → (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → z ∈ N) →
      (∀ x : G, x ∈ Subgroup.center G → φ x = x → x ∈ Subgroup.zpowers z) → (∀ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ∈ Subgroup.zpowers z) →
      (¬ ∃ t : G, ∀ x : G, (MulAut.conj t * φ) x * x⁻¹ ∈ Subgroup.upperCentralSeries G k) → (∀ u ∈ Subgroup.upperCentralSeries G k, ∀ x : G,
        ((List.range n).map fun i => (φ ^ i) (u*x)).prod = ((List.range n).map fun i => (φ ^ i) x).prod) →
      (∃ x : G, ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1) →
      Nat.card (G ⧸ Subgroup.upperCentralSeries G k) ≤ M * Nat.card
        {v : G ⧸ Subgroup.upperCentralSeries G k |
        ∃ x : G, QuotientGroup.mk' (Subgroup.upperCentralSeries G k) x = v ∧
          ((List.range n).map fun i => (φ ^ i) x).prod ≠ 1}

def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Squarefree n →
    (∃ k : ℕ, 0 < k ∧ ∀ (G : Type) [Group G] [Finite G],
      hughesThompson n G ≠ ⊥ → (hughesThompson n G).index ≤ k) →
    ∃ M : ℕ, ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G) (W : Subgroup G) [W.Normal],
      Subgroup.center G = ⊥ → φ ^ n = 1 → W ≠ ⊥ → W.map φ.toMonoidHom = W →
      (∀ N : Subgroup G, N.Normal → N.map φ.toMonoidHom = N → N ≠ ⊥ → W ≤ N) →
      (∀ x : G, ∃ w ∈ W, (MulAut.conj x * φ)^n = MulAut.conj w) →
      (∃ x : G, (MulAut.conj x * φ)^n ≠ 1) →
      let C := Subgroup.centralizer (W : Set G)
      Nat.card (G ⧸ C) ≤ M * Nat.card
        {v : G ⧸ C | ∃ x : G, QuotientGroup.mk' C x = v ∧ (MulAut.conj x * φ)^n ≠ 1}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_kourovka_21_1b_hughes_thompson_density_gap.main := by
  intro rb mix central outer n hn ht
  have hsq : Squarefree n := by
    obtain ⟨k,_,hk⟩ := ht
    exact squarefree_of_index hn hk
  by_cases hlarge : 5 ≤ n
  · obtain ⟨L,hL,hOrd⟩ := central_bound rb hn hsq ht (fun hnp => mix n hlarge hsq hnp ht)
    obtain ⟨k,M,_,h3⟩ := central n hlarge hsq ht
    obtain ⟨B,hB,hg⟩ := central_case hsq hL hOrd h3
    obtain ⟨D,h4⟩ := outer n hlarge hsq ht
    obtain ⟨C,hC,h⟩ := general_gap hB hg h4
    exact sup_gap hC h
  · have hm : n ≤ 3 := by
      by_contra! h
      have he : n = 4 := by omega
      subst n
      exact Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two (by decide)
    exact sup_gap (B := 8) (by decide) (fun G _ _ φ _ hb => small_gap hn hm φ hb)

end OMA.R_kourovka_21_1b_hughes_thompson_density_gap_R1
