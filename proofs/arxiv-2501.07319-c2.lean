import OMAStatements.S_arxiv_2501_07319_c2
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic

-- Edge ideals and their asymptotic syzygies, Conjecture 4.1.
-- Credit: @MonMothma1ABY
--
-- Counterexample over the field of two elements. Join the two centers 0 and 1,
-- make W = A ∪ B a clique on two triples, and join 0 to A and 1 to B.
-- Each of the six remaining vertices is adjacent to one pair in A × B,
-- one vertex per off-diagonal pair. These six pairs form an alternating cycle.
--
-- At power m = k + 3, let a have exponent m at the centers and 1 elsewhere.
-- Both a - 2e₀ and a - 2e₁ are tenth Betti degrees. In the upper Koszul
-- complex of the tenth shift at a, vertex 0 is isolated and vertex 1 is
-- present. This gives a first Betti degree two above the generator degree.

namespace EdgeExample
open OMA.S_arxiv_2501_07319_c2
open MvPolynomial
open scoped Classical
variable {n : ℕ} {K : Type} [Field K]
abbrev F := ZMod 2

def bd (z : Support n → F) (S : Support n) : F := ∑ j ∈ Sᶜ, z (insert j S)

lemma double_zero (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

lemma b_eq (z : Support n → F) (S : Support n) : boundary z S = bd z S := by
  have h : Finset.univ.filter (fun j => j ∉ S) = Sᶜ := by ext; simp
  simp [boundary,bd,h,show (-1 : F) = 1 by decide]

lemma bd_bd (w : Support n → F) (S : Support n) : bd (bd w) S = 0 := by
  unfold bd
  rw [Finset.sum_sigma' (σ := fun _ => Fin n)]
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    dsimp
    rw [Finset.insert_comm, double_zero]
  · intro x hx _ he
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hx
    exact hx.2.1 (congrArg Sigma.fst he)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at *
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · intro x _
    rfl

def cone (p : Fin n) (z : Support n → F) (S : Support n) : F :=
  if p ∈ S then z (S.erase p) else 0

lemma cone_id (p : Fin n) (z : Support n → F) (S : Support n) :
    bd (cone p z) S + cone p (bd z) S = z S := by
  by_cases hp : p ∈ S
  · rw [cone, if_pos hp]
    have h : (S.erase p)ᶜ = insert p Sᶜ := by
      ext j
      by_cases hj : j = p <;> simp [hj,hp]
    unfold bd
    rw [h, Finset.sum_insert (by simpa), Finset.insert_erase hp]
    have he : (∑ j ∈ Sᶜ, cone p z (insert j S)) = ∑ j ∈ Sᶜ, z (insert j (S.erase p)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hn : p ≠ j := by rintro rfl; exact Finset.mem_compl.mp hj hp
      simp [cone,hp, Finset.erase_insert_of_ne hn.symm]
    rw [he, add_left_comm, double_zero, add_zero]
  · rw [cone, if_neg hp, add_zero]
    unfold bd
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_compl.mpr hp)]
    · simp [cone,hp]
    · intro j _ hj
      simp [cone,hp,Ne.symm hj]

lemma cycle_swap {z : Support n → F} (hc : ∀ S, bd z S = 0) {S : Support n}
    (hz : z S ≠ 0) {x : Fin n} (hx : x ∈ S) :
    ∃ y, y ∉ S ∧ z (insert y (S.erase x)) ≠ 0 := by
  by_contra! h
  have hh := hc (S.erase x)
  unfold bd at hh
  rw [Finset.sum_eq_single_of_mem x (by simp), Finset.insert_erase hx] at hh
  · exact hz hh
  · intro y hy hne
    exact h y (by simpa [hne] using hy)

def dot (T S : Support n) : F := if S = T then 1 else 0

lemma bd_dot_erase (T : Support n) {x : Fin n} (hx : x ∈ T) :
    bd (dot T) (T.erase x) = 1 := by
  unfold bd
  rw [Finset.sum_eq_single_of_mem x (by simp)]
  · simp [dot,Finset.insert_erase hx]
  · intro y _ hy
    have h : insert y (T.erase x) ≠ T := by
      intro e
      have : x ∈ insert y (T.erase x) := e.symm ▸ hx
      simp [Ne.symm hy] at this
    simp [dot,h]

lemma bd_dot_support {S T : Support n} (h : bd (dot T) S ≠ 0) :
    ∃ x ∈ T, S = T.erase x := by
  obtain ⟨x,hx,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : insert x S = T := by simpa [dot] using he
  subst T
  exact ⟨x, by simp, by simp [Finset.mem_compl.mp hx]⟩

noncomputable def mask (S : Support n) : Exponent n := ∑ j ∈ S, Finsupp.single j 1

lemma mask_apply (S : Support n) (j : Fin n) : mask S j = if j ∈ S then 1 else 0 := by
  simp [mask,Finsupp.finsetSum_apply,Finsupp.single_apply]

-- The boundary of a simplex gives homology if all facets occur and larger faces cannot.
lemma simplex_top {J : Ideal (MvPolynomial (Fin n) F)} {a : Exponent n}
    {i : ℕ} {T : Support n} (ht : T.card = i+1)
    (hf : ∀ x ∈ T, KoszulFace J a (T.erase x))
    (hno : ∀ S : Support n, S.card = i+1 → ¬ KoszulFace J a S) :
    HasKoszulHomology J a i := by
  refine ⟨bd (dot T), ?_, fun S => by rw [b_eq,bd_bd], ?_⟩
  · intro S h
    obtain ⟨x,hx,rfl⟩ := bd_dot_support h
    exact ⟨by have := Finset.card_erase_add_one hx; omega, hf x hx⟩
  · rintro ⟨w,hw,he⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have hz : w = 0 := by
      funext S
      by_contra hn
      exact hno S (hw S hn).1 (hw S hn).2
    have hh := he (T.erase x)
    rw [bd_dot_erase T hx,hz] at hh
    simp [boundary] at hh

lemma hom_face {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n} {i : ℕ}
    (h : HasKoszulHomology J a i) : ∃ S, S.card = i ∧ KoszulFace J a S := by
  obtain ⟨z,hz,_,hne⟩ := h
  by_contra! h
  refine hne ⟨0, ?_, ?_⟩
  · simp [IsKoszulChain]
  · intro S
    have hs : z S = 0 := by
      by_contra hc
      exact h S (hz S hc).1 (hz S hc).2
    simp [hs,boundary]

lemma monomial_in_span {A : Set (Exponent n)} {a : Exponent n} :
    monomial a (1 : K) ∈ Ideal.span ((fun d => monomial d (1 : K)) '' A) ↔
      ∃ b ∈ A, b ≤ a := by
  rw [mem_ideal_span_monomial_image]
  simp [support_monomial]

lemma in_shift {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n} {i : ℕ} :
    monomial a (1 : K) ∈ shiftIdeal J i ↔
      ∃ b, HasKoszulHomology J b i ∧ b ≤ a := by
  have eq : shiftIdeal J i = Ideal.span ((fun d => monomial d (1 : K)) ''
      {d | HasKoszulHomology J d i}) := by
    unfold shiftIdeal
    congr 1
    ext
    simp [eq_comm]
  rw [eq, monomial_in_span]
  rfl

lemma face_sub_le {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n} {S : Support n}
    (h : KoszulFace J a S) : (∑ j ∈ S, Finsupp.single j 1) ≤ a := by
  intro l
  by_cases hl : l ∈ S
  · simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, hl] using Nat.succ_le_of_lt (h.1 l hl)
  · simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]

lemma face_size {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n} {S : Support n}
    (h : KoszulFace J a S) :
    (∑ j, (a - ∑ l ∈ S, Finsupp.single l 1 : Exponent n) j) + S.card = ∑ j, a j := by
  conv_rhs => rw [← tsub_add_cancel_of_le (face_sub_le h)]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  congr 1
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

variable {E : Type} [Fintype E]

-- Divisibility by a product of k generators, written in terms of multiplicities.
lemma packs_of_mem {I : Ideal (MvPolynomial (Fin n) K)} (b : E → Exponent n)
    (hb : I = Ideal.span (Set.range fun e => monomial (b e) (1 : K)))
    {k : ℕ} {a : Exponent n} (ha : monomial a (1 : K) ∈ I ^ k) :
    ∃ c : E → ℕ, (∑ e, c e) = k ∧ (∑ e, c e • b e) ≤ a := by
  let U := fun l : ℕ => {d : Exponent n | ∃ c : E → ℕ, (∑ e, c e) = l ∧ (∑ e, c e • b e) = d}
  have aux (l : ℕ) : I ^ l ≤ Ideal.span ((fun d => monomial d (1 : K)) '' U l) := by
    induction l with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      apply Ideal.subset_span
      exact ⟨0, ⟨0, by simp, by simp⟩, by simp⟩
    | succ l ih =>
      rw [pow_succ]
      refine le_trans (Ideal.mul_mono ih le_rfl) ?_
      rw [show I = Ideal.span _ from hb, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, ⟨_, ⟨c,hc,rfl⟩,rfl⟩, _, ⟨e,rfl⟩, rfl⟩
      dsimp only
      rw [monomial_mul, one_mul]
      apply Ideal.subset_span
      refine ⟨_, ⟨fun x => c x + if x = e then 1 else 0, ?_, ?_⟩, rfl⟩
      · simp [Finset.sum_add_distrib,hc]
      · simp [add_smul, Finset.sum_add_distrib, ite_smul]
  obtain ⟨_, ⟨c,hc,rfl⟩, hle⟩ := monomial_in_span.mp (aux k ha)
  exact ⟨c,hc,hle⟩

lemma pack_deg (b : E → Exponent n) (hd : ∀ e, ∑ j, b e j = 2) (c : E → ℕ) :
    (∑ j, (∑ e, c e • b e) j) = 2 * ∑ e, c e := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum, hd, mul_comm]
lemma pow_face_lower {I : Ideal (MvPolynomial (Fin n) K)} (b : E → Exponent n)
    (hb : I = Ideal.span (Set.range fun e => monomial (b e) (1 : K)))
    (hd : ∀ e, ∑ j, b e j = 2) {k : ℕ} {a : Exponent n} {S : Support n}
    (h : KoszulFace (I ^ k) a S) : 2 * k + S.card ≤ ∑ j, a j := by
  obtain ⟨c,hc,hle⟩ := packs_of_mem b hb h.2
  rw [← face_size h]
  apply Nat.add_le_add_right
  rw [← hc, ← pack_deg b hd]
  exact Finset.sum_le_sum fun j _ => hle j

abbrev Edge (n : ℕ) := Fin n × Fin n
noncomputable def vec (e : Edge n) : Exponent n :=
  Finsupp.single e.1 1 + Finsupp.single e.2 1

lemma vec_app (e : Edge n) (j : Fin n) :
    vec e j = (if e.1 = j then 1 else 0) + (if e.2 = j then 1 else 0) := by
  simp [vec,Finsupp.single_apply]

lemma vec_deg (e : Edge n) : ∑ j, vec e j = 2 := by
  simp [vec_app,Finset.sum_add_distrib]

def fits (a : Exponent n) (e : Edge n) (S : Support n) : Prop :=
  vec e + mask S ≤ a

def earlier (a : Exponent n) (L : List (Edge n)) (S : Support n) : Prop :=
  ∃ e ∈ L, fits a e S

lemma smaller {a : Exponent n} {L : List (Edge n)} {S T : Support n}
    (h : earlier a L T) (hs : S ⊆ T) : earlier a L S := by
  obtain ⟨e,he,hf⟩ := h
  refine ⟨e,he,le_trans (add_le_add_right ?_ _) hf⟩
  intro j
  by_cases hj : j ∈ S
  · simp [mask_apply,hj,hs hj]
  · simp [mask_apply,hj]

lemma bd_sub (z w : Support n → F) (S : Support n) :
    bd (z-w) S = bd z S - bd w S := by
  simp [bd, Finset.sum_sub_distrib]

lemma bd_add (z w : Support n → F) (S : Support n) :
    bd (z+w) S = bd z S + bd w S := by
  simp [bd, Finset.sum_add_distrib]

-- In the reverse list, each old edge has a variable outside the new edge
-- that makes their product with the new edge divisible by some old generator.
def LQ (L : List (Edge n)) : Prop :=
  ∀ e R, (e :: R).IsSuffix L →
    ∀ f ∈ R, ∃ x, (x = f.1 ∨ x = f.2) ∧ x ≠ e.1 ∧ x ≠ e.2 ∧
      ∃ g ∈ R, vec g ≤ vec e + Finsupp.single x 1

lemma extra {a : Exponent n} {S : Support n} {e : Edge n}
    (h : fits a e S) (hh : S.card + 2 < ∑ j, a j) :
    ∃ p : Fin n, vec e + Finsupp.single p 1 + mask S ≤ a := by
  have he : ∃ j, (vec e + mask S) j < a j := by
    by_contra! he
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, vec_deg, mask_apply] at ht
    simp at ht
    omega
  obtain ⟨p,hp⟩ := he
  refine ⟨p, ?_⟩
  intro j
  by_cases hj : p = j
  · subst j
    simp at hp ⊢
    omega
  · simpa [Finsupp.single_apply,hj] using h j

lemma blocked {a : Exponent n} {T : Support n} {e : Edge n} {L : List (Edge n)}
    (hl : LQ (e :: L)) {p : Fin n} (hp : vec e + Finsupp.single p 1 + mask T ≤ a)
    (ht : ¬ earlier a L T) {S : Support n}
    (hf : fits a e S) (hs : ¬ earlier a L S) : ¬ earlier a L (S.erase p) := by
  rintro ⟨f,hfL,hfit⟩
  obtain ⟨x,hx,h1,h2,g,hg,hge⟩ := hl e L (List.suffix_refl _) f hfL
  have hxp : x ≠ p := by
    rintro rfl
    exact ht ⟨g,hg,le_trans (add_le_add_left hge _) hp⟩
  apply hs
  refine ⟨g,hg,le_trans (add_le_add_left hge _) ?_⟩
  intro j
  by_cases hj : x = j
  · subst j
    have hh := hfit x
    have hpos : 1 ≤ vec f x := by
      rw [vec_app]
      rcases hx with h | h <;> simp [h]
    simp [mask_apply,hxp] at hh
    simp [vec_app,Ne.symm h1,Ne.symm h2,mask_apply]
    omega
  · simpa [Finsupp.single_apply,hj] using hf j

-- Above the linear strand, cone off the part of the cycle supported on new
-- faces. The blocked lemma ensures that this leaves a cycle on old faces.
lemma fills (L : List (Edge n)) (hl : LQ L) (a : Exponent n) (i : ℕ)
    (hdeg : i+2 < ∑ j, a j) (z : Support n → F)
    (hz : ∀ S, z S ≠ 0 → S.card = i ∧ earlier a L S)
    (hc : ∀ S, bd z S = 0) :
    ∃ w : Support n → F, (∀ S, w S ≠ 0 → S.card = i+1 ∧ earlier a L S) ∧
      ∀ S, bd w S = z S := by
  induction L generalizing z with
  | nil =>
    refine ⟨0, by simp, ?_⟩
    intro S
    have hz0 : z S = 0 := by
      by_contra hn
      simpa [earlier] using (hz S hn).2
    simp [bd,hz0]
  | cons e L ih =>
    have hl' : LQ L := fun x R hx => hl x R (hx.trans (List.suffix_cons _ _))
    have fits_new (S) (h : z S ≠ 0) (ho : ¬ earlier a L S) : fits a e S := by
      obtain ⟨f,hf,hfit⟩ := (hz S h).2
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hfit
      · exact (ho ⟨_,hm,hfit⟩).elim
    have up (S) (h : earlier a L S) : earlier a (e::L) S := by
      obtain ⟨f,hf,hfit⟩ := h
      exact ⟨f,List.mem_cons_of_mem _ hf,hfit⟩
    by_cases hnew : ∃ T, z T ≠ 0 ∧ ¬ earlier a L T
    · obtain ⟨T,hT,hnT⟩ := hnew
      obtain ⟨p,hp⟩ := extra (fits_new T hT hnT) (by rw [(hz T hT).1]; exact hdeg)
      let y : Support n → F := fun S => if earlier a L S then 0 else z S
      let w := cone p y
      have wy (S) (h : w S ≠ 0) : S.card = i+1 ∧ earlier a (e::L) S := by
        simp only [w,cone,y,ne_eq,ite_eq_right_iff,not_forall] at h
        have hm : p ∈ S := by by_contra hh; simp [hh] at h
        have ho : ¬ earlier a L (S.erase p) := by
          intro hh; simp [hh] at h
        have hn : z (S.erase p) ≠ 0 := by
          intro hh; simp [hh] at h
        have he := (hz _ hn).1
        refine ⟨by rw [← Finset.card_erase_add_one hm,he],e,List.mem_cons_self,?_⟩
        intro j
        by_cases hj : j = p
        · subst j
          have ht := hp p
          simp [mask_apply,hm] at ht ⊢
          omega
        · simpa [mask_apply,hj] using fits_new _ hn ho j
      have still (S) (h : (z - bd w) S ≠ 0) : S.card = i ∧ earlier a L S := by
        have hzz : z S ≠ 0 ∨ bd w S ≠ 0 := by
          by_contra! he
          simp [he.1, he.2] at h
        have lev : S.card = i ∧ earlier a (e::L) S := by
          rcases hzz with hs | hs
          · exact hz S hs
          obtain ⟨j,hj,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
          obtain ⟨hcard,hfit⟩ := wy _ hne
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)] at hcard
          exact ⟨by omega,smaller hfit (Finset.subset_insert _ _)⟩
        refine ⟨lev.1, ?_⟩
        by_contra ho
        obtain ⟨f,hf,hfit⟩ := lev.2
        have he : fits a e S := by
          rcases List.mem_cons.mp hf with rfl | hm
          · exact hfit
          · exact (ho ⟨_,hm,hfit⟩).elim
        have hb := blocked hl hp hnT he ho
        have hzero : bd y (S.erase p) = 0 := by
          rw [← hc (S.erase p)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : ¬ earlier a L (insert j (S.erase p)) := fun h' =>
            hb (smaller h' (Finset.subset_insert _ _))
          simp [y,hj]
        have heq := cone_id p y S
        have hh : cone p (bd y) S = 0 := by simp [cone,hzero]
        rw [hh,add_zero,show y S = z S by simp [y,ho]] at heq
        exact h (sub_eq_zero.mpr heq.symm)
      obtain ⟨v,hv,hvb⟩ := ih hl' (z - bd w) still (fun S => by rw [bd_sub,hc,bd_bd,sub_zero])
      refine ⟨v+w, ?_, fun S => by rw [bd_add,hvb,Pi.sub_apply,sub_add_cancel]⟩
      intro S h
      by_cases hn : w S = 0
      · have hs := hv S (by simpa [hn] using h)
        exact ⟨hs.1,up S hs.2⟩
      · exact wy S hn
    · push Not at hnew
      obtain ⟨v,hv,hvb⟩ := ih hl' z (fun S h => ⟨(hz S h).1,hnew S h⟩) hc
      exact ⟨v,fun S h => ⟨(hv S h).1,up S (hv S h).2⟩,hvb⟩

def witness (e : Edge n) (x : Fin n) (g : Edge n) : Bool :=
  decide ((g.1 = x ∧ (g.2 = e.1 ∨ g.2 = e.2)) ∨
    (g.2 = x ∧ (g.1 = e.1 ∨ g.1 = e.2)))

def checkList : List (Edge n) → Bool
  | [] => true
  | e :: L => (L.all fun f => [f.1,f.2].any fun x =>
    decide (x ≠ e.1 ∧ x ≠ e.2) && L.any (witness e x)) && checkList L

lemma witness_le {e g : Edge n} {x : Fin n} (h : witness e x g = true) :
    vec g ≤ vec e + Finsupp.single x 1 := by
  simp only [witness,decide_eq_true_eq] at h
  intro j
  simp only [Finsupp.add_apply,vec_app,Finsupp.single_apply]
  rcases h with ⟨h1,h2|h2⟩|⟨h1,h2|h2⟩ <;> rw [h1,h2] <;> omega

lemma check_sound {L : List (Edge n)} (h : checkList L = true) : LQ L := by
  rintro e R ⟨P,rfl⟩
  have aux (P : List (Edge n)) : checkList (P ++ e :: R) = true → checkList (e :: R) = true := by
    induction P with
    | nil => exact id
    | cons x P ih =>
      rw [List.cons_append,checkList,Bool.and_eq_true]
      exact fun h => ih h.2
  have hh := aux P h
  rw [checkList,Bool.and_eq_true,List.all_eq_true] at hh
  intro f hf
  have hw := hh.1 f hf
  simp only [List.any_eq_true,List.mem_cons,List.not_mem_nil, or_false,
    Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨x,hx,⟨h1,h2⟩,g,hg,hwg⟩ := hw
  exact ⟨x,hx,h1,h2,g,hg,witness_le hwg⟩

abbrev V := Fin 14

-- The list is in reverse order of insertion. The two centers are 0 and 1.
def edges : List (Edge 14) := [
  (0,1), (7,11), (7,9), (7,1), (6,13), (6,8), (6,7),
  (6,1), (5,12), (5,10), (5,7), (5,6), (5,1), (4,13),
  (4,12), (4,7), (4,6), (4,5), (4,0), (3,11), (3,10),
  (3,7), (3,6), (3,5), (3,4), (3,0), (2,9), (2,8),
  (2,7), (2,6), (2,5), (2,4), (2,3), (2,0)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma ordered_edges : LQ edges := by
  apply check_sound
  decide +kernel

def graph := SimpleGraph.fromRel fun x y : V => (x,y) ∈ edges

noncomputable abbrev I := edgeIdeal F graph

abbrev Index := {e : Edge 14 // e ∈ edges}
noncomputable def ev (e : Index) : Exponent 14 := vec e.val

lemma vectors (e : Index) : ∑ j, ev e j = 2 := vec_deg _

lemma mono_vec (e : Edge 14) :
    monomial (vec e) (1 : F) = X e.1 * X e.2 := by
  simp [vec,X,monomial_mul]

lemma graph_span : I = Ideal.span (Set.range fun e : Index => monomial (ev e) (1 : F)) := by
  unfold I edgeIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨x,y,h,rfl⟩
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_,h|h⟩
    · exact ⟨⟨(x,y),h⟩,mono_vec _⟩
    · exact ⟨⟨(y,x),h⟩,(mono_vec _).trans (mul_comm _ _)⟩
  · rintro ⟨⟨⟨x,y⟩,he⟩,rfl⟩
    have hn : ∀ e ∈ edges, e.1 ≠ e.2 := by decide +kernel
    exact ⟨x,y,(SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn (x,y) he, Or.inl he⟩,mono_vec _⟩

lemma mem_graph (a : Exponent 14) :
    monomial a (1 : F) ∈ I ↔ ∃ e ∈ edges, vec e ≤ a := by
  have hr : Set.range (fun e : Index => monomial (ev e) (1 : F)) =
      (fun d => monomial d (1 : F)) '' Set.range ev := by
    ext p
    simp
  rw [graph_span,hr,monomial_in_span]
  constructor
  · rintro ⟨_,⟨e,rfl⟩,h⟩
    exact ⟨_,e.property,h⟩
  · rintro ⟨e,he,h⟩
    exact ⟨_,⟨⟨e,he⟩,rfl⟩,h⟩

lemma face_graph (a : Exponent 14) (S : Support 14) :
    KoszulFace I a S ↔ earlier a edges S := by
  constructor
  · intro h
    obtain ⟨e,he,hle⟩ := (mem_graph _).mp h.2
    exact ⟨e,he,(le_tsub_iff_right (face_sub_le h)).mp hle⟩
  · rintro ⟨e,he,h⟩
    have hs : mask S ≤ a := le_trans (le_add_self) h
    refine ⟨fun j hj => ?_,(mem_graph _).mpr ⟨e,he,(le_tsub_iff_right hs).mpr h⟩⟩
    have hh := hs j
    simp [mask_apply,hj] at hh
    omega

lemma lower {a : Exponent 14} {k : ℕ} {S : Support 14} (h : KoszulFace (I ^ k) a S) :
    2*k + S.card ≤ ∑ j, a j := pow_face_lower ev graph_span vectors h

lemma graph_linear : HasLinearResolution I := by
  refine ⟨2, ?_⟩
  intro i a h
  obtain ⟨S,hs,hf⟩ := hom_face h
  have hle := lower (k := 1) (a := a) (S := S) (by simpa using hf)
  by_contra hne
  obtain ⟨z,hz,hc,hnb⟩ := h
  have hdeg : i+2 < ∑ j, a j := by omega
  obtain ⟨w,hw,hwz⟩ := fills edges ordered_edges a i hdeg z
    (fun S hS => ⟨(hz S hS).1,(face_graph a S).mp (hz S hS).2⟩)
    (fun S => by rw [← b_eq,hc])
  exact hnb ⟨w,fun S hS => ⟨(hw S hS).1,(face_graph a S).mpr (hw S hS).2⟩,
    fun S => (b_eq _ _).trans (hwz S)⟩

def A : Support 14 := {2,3,4}
def B : Support 14 := {5,6,7}
def W : Support 14 := {2,3,4,5,6,7}
def D : Support 14 := {8,9,10,11,12,13}

def linkD (d x : V) : Prop :=
  (d = 8 ∧ (x = 2 ∨ x = 6)) ∨ (d = 9 ∧ (x = 2 ∨ x = 7)) ∨
  (d = 10 ∧ (x = 3 ∨ x = 5)) ∨ (d = 11 ∧ (x = 3 ∨ x = 7)) ∨
  (d = 12 ∧ (x = 4 ∨ x = 5)) ∨ (d = 13 ∧ (x = 4 ∨ x = 6))

instance linkDec (d x : V) : Decidable (linkD d x) := by unfold linkD; infer_instance

lemma link_W : ∀ d ∈ D, ∀ x : V, linkD d x → x ∈ W := by decide +kernel

lemma incidences : ∀ e ∈ edges, ∀ d ∈ D, (e.1 = d → linkD d e.2) ∧
    (e.2 = d → linkD d e.1) := by decide +kernel

lemma D_out : ∀ d ∈ D, d ∉ W ∧ d ≠ 0 ∧ d ≠ 1 := by decide

lemma W_out : ∀ w ∈ W, w ≠ 0 ∧ w ≠ 1 := by decide

noncomputable def big (k : ℕ) : Exponent 14 := mask Finset.univ + (k+2) • vec (0,1)

lemma big_app (k : ℕ) (j : V) :
    big k j = if j = 0 ∨ j = 1 then k + 3 else 1 := by
  simp only [big,Finsupp.add_apply,mask_apply,Finset.mem_univ,if_true,
    Finsupp.smul_apply,smul_eq_mul,vec_app]
  by_cases h : j = 0
  · subst j; simp; omega
  by_cases h' : j = 1
  · subst j; simp; omega
  simp [h,h',Ne.symm h,Ne.symm h']

lemma big_deg (k : ℕ) : ∑ j, big k j = 2*(k+3)+12 := by
  simp only [big,Finsupp.add_apply,Finset.sum_add_distrib,mask_apply,Finset.mem_univ,
    if_true,Finsupp.smul_apply,smul_eq_mul,← Finset.mul_sum,vec_deg]
  simp
  omega

noncomputable def pairDeg (k : ℕ) (u v : V) : Exponent 14 := big k - vec (u,v)

lemma pair_app (k : ℕ) (u v j : V) :
    pairDeg k u v j = (if j = 0 ∨ j = 1 then k + 3 else 1) -
      ((if u = j then 1 else 0) + if v = j then 1 else 0) := by
  rw [pairDeg,Finsupp.tsub_apply,big_app,vec_app]

-- In the minimum possible degree, divisibility becomes exact equality.
lemma top_repr {a : Exponent 14} {k : ℕ} {S : Support 14}
    (hf : KoszulFace (I ^ k) a S) (hd : ∑ j, a j = 2*k + S.card) :
    ∃ c : Index → ℕ, ∀ j, a j = mask S j + ∑ e, c e * ev e j := by
  obtain ⟨c,hc,hle⟩ := packs_of_mem ev graph_span hf.2
  have hle' : ∑ e, c e • ev e ≤ a - mask S := hle
  have hsum := face_size hf
  have heq : ∑ j, (∑ e, c e • ev e) j = ∑ j, (a - mask S : Exponent 14) j := by
    rw [pack_deg ev vectors,hc]
    change (∑ j, (a - mask S : Exponent 14) j) + S.card = _ at hsum
    omega
  have eq := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle' j)).mp heq
  refine ⟨c, fun j => ?_⟩
  have hj := eq j (Finset.mem_univ j)
  have hh : mask S j ≤ a j := face_sub_le hf j
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.tsub_apply] at hj
  omega

lemma deg_pair (k : ℕ) (u v : V) (h : vec (u,v) ≤ big k) :
    (∑ j, pairDeg k u v j) = 2*(k+3)+10 := by
  have he : pairDeg k u v + vec (u,v) = big k := tsub_add_cancel_of_le h
  have hd := big_deg k
  rw [← he] at hd
  simp only [Finsupp.add_apply,Finset.sum_add_distrib,vec_deg] at hd
  omega

lemma distinct_le (k : ℕ) {u v : V} (h : u ≠ v) : vec (u,v) ≤ big k := by
  intro j
  rw [vec_app,big_app]
  by_cases hu : u = j
  · subst j
    simp [Ne.symm h]
    split <;> omega
  · simp [hu]
    split_ifs <;> omega

lemma cen_le (k : ℕ) {u : V} (h : u = 0 ∨ u = 1) : vec (u,u) ≤ big k := by
  intro j
  rw [vec_app,big_app]
  by_cases hu : u = j
  · subst j
    simp [h]
  · simp [hu]

lemma pow_lower {k i : ℕ} {a : Exponent 14} (h : HasKoszulHomology (I ^ k) a i) :
    2*k+i ≤ ∑ j, a j := by
  obtain ⟨S,rfl,hS⟩ := hom_face h
  exact lower hS

lemma shift_lower {k i : ℕ} {a : Exponent 14} (h : monomial a (1 : F) ∈ shiftIdeal (I ^ k) i) :
    2*k+i ≤ ∑ j, a j := by
  obtain ⟨b,hb,hle⟩ := in_shift.mp h
  exact le_trans (pow_lower hb) (Finset.sum_le_sum fun j _ => hle j)

lemma tight_shift {k i : ℕ} {a : Exponent 14} (h : monomial a (1 : F) ∈ shiftIdeal (I ^ k) i)
    (hd : (∑ j, a j) = 2*k+i) : HasKoszulHomology (I ^ k) a i := by
  obtain ⟨b,hb,hle⟩ := in_shift.mp h
  have hsum : (∑ j, b j) = ∑ j, a j :=
    le_antisymm (Finset.sum_le_sum fun j _ => hle j) (by rw [hd]; exact pow_lower hb)
  have he : b = a := Finsupp.ext fun j =>
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum j (Finset.mem_univ j)
  exact he ▸ hb

def covers (T : Support 14) (j : V) : Prop :=
  ∀ d ∈ D, d ≠ j → ∃ w ∈ T, w ≠ j ∧ linkD d w
instance coversDec (T : Support 14) (j : V) : Decidable (covers T j) := by
  unfold covers
  infer_instance

lemma triple_mem {T : Support 14} (ht : T.card = 3) {x y z : V}
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    T = {x,y,z} := by
  apply Eq.symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · simpa [Finset.insert_subset_iff] using And.intro hx (And.intro hy hz)
  · rw [ht,Finset.card_insert_of_notMem (by simp [hxy,hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]),Finset.card_singleton]

-- Two disjoint perfect matchings force all three slots to be used even
-- when one incidence vertex is missing. The only minimum covers are A and B.
lemma three_cover {T : Support 14} (ht : T.card = 3) {j : V}
    (hj : j = 1 ∨ j ∈ T) (_hj0 : j ≠ 0) (hc : covers T j) :
    j = 1 ∧ (T = A ∨ T = B) := by
  have disj (x y : V) (d e : V) (hd : linkD d x) (he : linkD e y)
      (h : ∀ f : V, linkD d f → ¬ linkD e f) : x ≠ y := by
    rintro rfl
    exact h x hd he
  have h1 : j ≠ 8 ∧ j ≠ 11 ∧ j ≠ 12 := by
    by_contra hn
    have hj' := (show ∀ j : V, ¬ (j ≠ 8 ∧ j ≠ 11 ∧ j ≠ 12) →
      9 ≠ j ∧ 10 ≠ j ∧ 13 ≠ j ∧ j ≠ 1 by decide) j hn
    obtain ⟨x,hx,hxj,hxd⟩ := hc 9 (by decide) hj'.1
    obtain ⟨y,hy,hyj,hyd⟩ := hc 10 (by decide) hj'.2.1
    obtain ⟨z,hz,hzj,hzd⟩ := hc 13 (by decide) hj'.2.2.1
    have he := triple_mem ht hx hy hz (disj _ _ _ _ hxd hyd (by decide))
      (disj _ _ _ _ hxd hzd (by decide)) (disj _ _ _ _ hyd hzd (by decide))
    simp [he,hj'.2.2.2, Ne.symm hxj,Ne.symm hyj,Ne.symm hzj] at hj
  obtain ⟨x,hx,hxj,hxd⟩ := hc 8 (by decide) (Ne.symm h1.1)
  obtain ⟨y,hy,hyj,hyd⟩ := hc 11 (by decide) (Ne.symm h1.2.1)
  obtain ⟨z,hz,hzj,hzd⟩ := hc 12 (by decide) (Ne.symm h1.2.2)
  have he := triple_mem ht hx hy hz (disj _ _ _ _ hxd hyd (by decide))
    (disj _ _ _ _ hxd hzd (by decide)) (disj _ _ _ _ hyd hzd (by decide))
  have hej : j = 1 := by simpa [he,Ne.symm hxj,Ne.symm hyj,Ne.symm hzj] using hj
  refine ⟨hej, ?_⟩
  subst j
  rw [he] at hc ⊢
  have xx := (show ∀ t : V, linkD 8 t → t = 2 ∨ t = 6 by decide) x hxd
  have yy := (show ∀ t : V, linkD 11 t → t = 3 ∨ t = 7 by decide) y hyd
  have zz := (show ∀ t : V, linkD 12 t → t = 4 ∨ t = 5 by decide) z hzd
  rcases xx with rfl|rfl <;> rcases yy with rfl|rfl <;> rcases zz with rfl|rfl <;>
    revert hc <;> decide +kernel

lemma used_pos {a : Exponent 14} {S : Support 14} {c : Index → ℕ}
    (he : ∀ j, a j = mask S j + ∑ e, c e * ev e j) {e : Index} (hc : c e ≠ 0)
    (j : V) (hj : e.val.1 = j ∨ e.val.2 = j) :
    mask S j < a j := by
  have h : 0 < ev e j := by
    simp only [ev,vec_app]
    rcases hj with h|h <;> simp [h]
  rw [he]
  exact Nat.lt_add_of_pos_right (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨e,Finset.mem_univ _,Nat.mul_pos (Nat.pos_of_ne_zero hc) h⟩)

lemma vertex_partner {a : Exponent 14} {S : Support 14} {c : Index → ℕ}
    (he : ∀ j, a j = mask S j + ∑ e, c e * ev e j)
    (d : V) (hd : d ∈ D) (hp : mask S d < a d) :
    ∃ w, linkD d w ∧ mask S w < a w := by
  rw [he] at hp
  obtain ⟨e,_,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ e, c e * ev e d) ≠ 0 by omega)
  obtain ⟨hc,hv⟩ := mul_ne_zero_iff.mp hne
  have hed : e.val.1 = d ∨ e.val.2 = d := by
    by_contra! hh
    simp [ev,vec_app,hh.1,hh.2] at hv
  have hi := incidences e.val e.property d hd
  rcases hed with h|h
  · exact ⟨_,hi.1 h,used_pos he hc _ (Or.inr rfl)⟩
  · exact ⟨_,hi.2 h,used_pos he hc _ (Or.inl rfl)⟩

-- For each incidence vertex, use the cycle equation to find a term omitting
-- that vertex without removing any member of W from the face.
lemma cycle_cover (k : ℕ) (j : V) (hj : j ≠ 0)
    {z : Support 14 → F} (hz : IsKoszulChain (I ^ (k+3)) (pairDeg k 0 j) 10 z)
    (hc : ∀ S, bd z S = 0) {S : Support 14} (hs : z S ≠ 0) :
    covers Sᶜ j := by
  intro d hd hdj
  obtain ⟨hdw,hd0,hd1⟩ := D_out d hd
  have aux : ∃ T, z T ≠ 0 ∧ d ∉ T ∧ S.erase d ⊆ T := by
    by_cases hh : d ∈ S
    · obtain ⟨x,hx,hx'⟩ := cycle_swap hc hs hh
      exact ⟨_,hx',by simp [show d ≠ x by rintro rfl; contradiction],Finset.subset_insert _ _⟩
    · exact ⟨S,hs,hh,Finset.erase_subset _ _⟩
  obtain ⟨T,ht,hdT,hle⟩ := aux
  obtain ⟨hcard,hf⟩ := hz T ht
  obtain ⟨c,he⟩ := top_repr hf (by rw [hcard,deg_pair k 0 j (distinct_le k (Ne.symm hj))])
  have hp : mask T d < pairDeg k 0 j d := by
    simp [mask_apply,hdT,pair_app,hd0,hd1,Ne.symm hd0,Ne.symm hdj]
  obtain ⟨w,hw,hpos⟩ := vertex_partner he d hd hp
  have hW := link_W d hd w hw
  obtain ⟨hw0,hw1⟩ := W_out w hW
  have hwd : w ≠ d := by rintro rfl; contradiction
  simp [mask_apply,pair_app,hw0,hw1,Ne.symm hw0] at hpos
  have hwT : w ∉ T := by intro hh; simp [hh] at hpos; omega
  have hwj : w ≠ j := by intro hh; simp [hh] at hpos
  exact ⟨w,Finset.mem_compl.mpr (fun hh => hwT (hle (Finset.mem_erase.mpr ⟨hwd,hh⟩))),hwj,hw⟩

lemma swap_out {z : Support 14 → F} {S : Support 14} (hs : z S ≠ 0)
    (hc : ∀ S, bd z S = 0)
    (hm : ∀ T, z T ≠ 0 → (T ∩ W).card ≤ (S ∩ W).card)
    {x : V} (hx : x ∈ S) (hxw : x ∉ W) :
    ∃ y, y ∉ S ∧ y ∉ W ∧ z (insert y (S.erase x)) ≠ 0 := by
  obtain ⟨y,hy,hn⟩ := cycle_swap hc hs hx
  refine ⟨y,hy,?_,hn⟩
  intro hw
  have he : (insert y (S.erase x)) ∩ W = insert y (S ∩ W) := by
    ext j
    by_cases h : j = x
    · subst j; simp [hxw,show x ≠ y by rintro rfl; contradiction]
    by_cases h' : j = y
    · subst j; simp [hw]
    simp [h,h']
  have h := hm _ hn
  rw [he,Finset.card_insert_of_notMem (by simp [hy])] at h
  omega

lemma missing_centre {z : Support 14 → F} {S : Support 14} (hs : z S ≠ 0)
    (hc : ∀ S, bd z S = 0)
    (hm : ∀ T, z T ≠ 0 → (T ∩ W).card ≤ (S ∩ W).card)
    {y : V} (hy : y ∉ S) (hyW : y ∉ W)
    {R : Support 14} (he : Sᶜ.erase y = R) (hr : R ⊆ W) (x : V) (hx : x ∉ W) :
    ∃ T, z T ≠ 0 ∧ Tᶜ = insert x R := by
  have hco : Sᶜ = insert y R := by rw [← he,Finset.insert_erase (Finset.mem_compl.mpr hy)]
  have uniq (j : V) (hj : j ∉ S) (hw : j ∉ W) : j = y := by
    have hj' := Finset.mem_compl.mpr hj
    rw [hco] at hj'
    exact (Finset.mem_insert.mp hj').resolve_right (fun hh => hw (hr hh))
  by_cases hxs : x ∈ S
  · obtain ⟨j,hj,hjW,hz⟩ := swap_out hs hc hm hxs hx
    have hjy := uniq j hj hjW
    subst j
    refine ⟨_,hz,?_⟩
    rw [Finset.compl_insert,Finset.compl_erase,
      Finset.erase_insert_of_ne (show x ≠ y by rintro rfl; contradiction),he]
  · exact ⟨S,hs,by rw [uniq x hxs hx,hco]⟩

lemma no_facet (k : ℕ) {S : Support 14} (hf : KoszulFace (I ^ (k+3)) (pairDeg k 0 1) S)
    (hcard : S.card = 10) (u v : V) (R : Support 14)
    (huv : (u = 0 ∧ v = 1 ∧ R = A) ∨ (u = 1 ∧ v = 0 ∧ R = B))
    (hS : Sᶜ = insert v R) : False := by
  obtain ⟨c,he⟩ := top_repr hf (by rw [hcard,deg_pair k 0 1 (distinct_le k (by decide))])
  have hbal : ∀ e ∈ edges, (e.1 ≠ v ∧ e.2 ≠ v) ∨ (e.1 = 0 ∧ e.2 = 1) ∨
      (e.1 ∈ W ∧ e.1 ∉ R) := by
    rcases huv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  have hi : (∑ e, c e * ev e v) ≤ ∑ e, c e * ev e u := by
    refine Finset.sum_le_sum fun e _ => ?_
    rcases hbal e.val e.property with h|h|h
    · simp [ev,vec_app,h.1,h.2]
    · rcases huv with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [ev,vec_app,h.1,h.2]
    · by_cases hc : c e = 0
      · simp [hc]
      have hh := used_pos he hc _ (Or.inl rfl)
      obtain ⟨h0,h1⟩ := W_out _ h.1
      have hne : e.val.1 ≠ v := by rcases huv with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> assumption
      have hs : e.val.1 ∈ S := by
        by_contra hn
        have hh' := Finset.mem_compl.mpr hn
        simp [hS,hne,h.2] at hh'
      simp [mask_apply,pair_app,hs,h0,h1,Ne.symm h0,Ne.symm h1] at hh
  have hmem : u ∈ S := by
    by_contra hn
    have hh := Finset.mem_compl.mpr hn
    rw [hS] at hh
    rcases huv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> revert hh <;> decide
  have hnmem : v ∉ S := Finset.mem_compl.mp (by simp [hS])
  have hh := he u
  have hh' := he v
  simp only [mask_apply,if_pos hmem,if_neg hnmem] at hh hh'
  have heq : pairDeg k 0 1 u = pairDeg k 0 1 v := by
    rcases huv with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [pair_app]
  omega

-- Maximize the W-part of a nonzero term. One of the four omitted vertices
-- is outside W and can be exchanged with a center. The other three must
-- cover the cycle. Either cover forces an impossible imbalance at the centers.
lemma no_pair (k : ℕ) (j : V) (hj : j ≠ 0) :
    ¬ HasKoszulHomology (I ^ (k+3)) (pairDeg k 0 j) 10 := by
  rintro ⟨z,hz,hc,hnb⟩
  simp only [b_eq] at hc
  have hex : (Finset.univ.filter fun S => z S ≠ 0).Nonempty := by
    by_contra hn
    apply hnb
    refine ⟨0,by simp [IsKoszulChain],fun S => ?_⟩
    have hs : z S = 0 := by
      by_contra hs
      exact hn ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
    simp [hs,boundary]
  obtain ⟨S,hzS,hm⟩ := Finset.exists_max_image _ (fun S => (S ∩ W).card) hex
  have hs := (Finset.mem_filter.mp hzS).2
  have hmax : ∀ T, z T ≠ 0 → (T ∩ W).card ≤ (S ∩ W).card :=
    fun T ht => hm T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
  have hcard := (hz S hs).1
  have hx : ∃ x ∈ S, x ∉ W := by
    by_contra! hn
    have hle := Finset.card_le_card (show S ⊆ W from fun x h => hn x h)
    rw [show W.card = 6 by decide,hcard] at hle
    omega
  obtain ⟨x,hx,hxw⟩ := hx
  obtain ⟨y,hy,hyW,hys⟩ := swap_out hs hc hmax hx hxw
  have ht : (Sᶜ.erase y).card = 3 := by
    have hy' := Finset.card_erase_add_one (Finset.mem_compl.mpr hy)
    rw [Finset.card_compl,Fintype.card_fin,hcard] at hy'
    omega
  have hjT : j = 1 ∨ j ∈ Sᶜ.erase y := by
    by_cases h1 : j = 1
    · exact Or.inl h1
    have hjz : pairDeg k 0 j j = 0 := by simp [pair_app,h1,hj,Ne.symm hj]
    have hmiss (T) (ht : z T ≠ 0) : j ∉ T := fun h =>
      (ne_of_gt ((hz T ht).2.1 j h)) hjz
    exact Or.inr (Finset.mem_erase.mpr
      ⟨fun hej => hmiss _ hys (by simp [hej]),Finset.mem_compl.mpr (hmiss _ hs)⟩)
  have hcov : covers (Sᶜ.erase y) j := by
    intro d hd hdj
    obtain ⟨w,hw,hne,hlink⟩ := cycle_cover k j hj hz hc hs d hd hdj
    exact ⟨w,Finset.mem_erase.mpr ⟨fun hw' => hyW (hw' ▸ link_W d hd w hlink),hw⟩,hne,hlink⟩
  obtain ⟨rfl,hR⟩ := three_cover ht hjT hj hcov
  rcases hR with hR|hR
  · obtain ⟨T,hT,hcT⟩ := missing_centre hs hc hmax hy hyW hR (by decide) 1 (by decide)
    exact no_facet k (hz _ hT).2 (hz _ hT).1 0 1 A (Or.inl ⟨rfl,rfl,rfl⟩) hcT
  · obtain ⟨T,hT,hcT⟩ := missing_centre hs hc hmax hy hyW hR (by decide) 0 (by decide)
    exact no_facet k (hz _ hT).2 (hz _ hT).1 1 0 B (Or.inr ⟨rfl,rfl,rfl⟩) hcT

-- The two simplex boundaries are certified by triples of edges at the third power.
def top (u : V) : Support 14 :=
  if u = 0 then {0,1,2,3,4,8,9,10,11,12,13} else {0,1,5,6,7,8,9,10,11,12,13}

def certs : List (V × V × Edge 14 × Edge 14 × Edge 14) := [
  (0,0,(5,1),(6,7),(0,1)),
  (0,1,(5,1),(6,1),(7,1)),
  (0,2,(2,5),(6,1),(7,1)),
  (0,3,(3,5),(6,1),(7,1)),
  (0,4,(4,5),(6,1),(7,1)),
  (0,8,(5,1),(6,8),(7,1)),
  (0,9,(5,1),(6,1),(7,9)),
  (0,10,(5,10),(6,1),(7,1)),
  (0,11,(5,1),(6,1),(7,11)),
  (0,12,(5,12),(6,1),(7,1)),
  (0,13,(5,1),(6,13),(7,1)),
  (1,0,(2,0),(3,0),(4,0)),
  (1,1,(2,0),(3,4),(0,1)),
  (1,5,(2,0),(3,0),(4,5)),
  (1,6,(2,0),(3,0),(4,6)),
  (1,7,(2,0),(3,0),(4,7)),
  (1,8,(2,8),(3,0),(4,0)),
  (1,9,(2,9),(3,0),(4,0)),
  (1,10,(2,0),(3,10),(4,0)),
  (1,11,(2,0),(3,11),(4,0)),
  (1,12,(2,0),(3,0),(4,12)),
  (1,13,(2,0),(3,0),(4,13))]

def cnt (e : Edge 14) (j : V) : ℕ :=
  (if e.1 = j then 1 else 0) + (if e.2 = j then 1 else 0)

def valid (u x : V) (p : V × V × Edge 14 × Edge 14 × Edge 14) : Prop :=
  p.1 = u ∧ p.2.1 = x ∧
      p.2.2.1 ∈ edges ∧ p.2.2.2.1 ∈ edges ∧ p.2.2.2.2 ∈ edges ∧
      ∀ j : V, (if j = 0 ∨ j = 1 then 3 else 1 : ℕ) =
         cnt (u,u) j + (if j ∈ (top u).erase x then 1 else 0) +
           (cnt p.2.2.1 j + cnt p.2.2.2.1 j + cnt p.2.2.2.2 j)

instance validDec (u x : V) (p : V × V × Edge 14 × Edge 14 × Edge 14) :
    Decidable (valid u x p) := by unfold valid; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma check_triples : ∀ u ∈ ({0,1} : Support 14), ∀ x ∈ top u,
    (certs.any fun p => decide (valid u x p)) = true := by
  decide +kernel

lemma edge_mem {e : Edge 14} (he : e ∈ edges) : monomial (vec e) (1 : F) ∈ I :=
  (mem_graph _).mpr ⟨e,he,le_rfl⟩

lemma triple_mem_pow {e f g : Edge 14} (he : e ∈ edges) (hf : f ∈ edges) (hg : g ∈ edges) :
    monomial (vec e + vec f + vec g) (1 : F) ∈ I ^ 3 := by
  have h := Ideal.mul_mem_mul (Ideal.mul_mem_mul (edge_mem he) (edge_mem hf)) (edge_mem hg)
  simpa only [monomial_mul,one_mul,pow_succ,pow_zero,one_mul] using h

lemma face_plus {J : Ideal (MvPolynomial (Fin n) F)} {a b : Exponent n} {S : Support n}
    (he : a = mask S + b) (hb : monomial b (1 : F) ∈ J) : KoszulFace J a S := by
  subst a
  refine ⟨fun j hj => ?_,?_⟩
  · simp [mask_apply,hj]
  · change monomial (mask S + b - mask S) (1 : F) ∈ J
    rwa [add_tsub_cancel_left]

lemma base_face (u : V) (hu : u = 0 ∨ u = 1) (x : V) (hx : x ∈ top u) :
    KoszulFace (I ^ 3) (pairDeg 0 u u) ((top u).erase x) := by
  have hc := check_triples u (by simpa using hu) x hx
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hc
  obtain ⟨_,_,he,hf,hg,hj⟩ := of_decide_eq_true hp
  refine face_plus ?_ (triple_mem_pow he hf hg)
  ext j
  have eq := hj j
  simp only [cnt] at eq
  simp only [pair_app,Finsupp.add_apply,mask_apply,vec_app,Nat.zero_add]
  omega
lemma pow_face_move {I : Ideal (MvPolynomial (Fin n) K)} {k l : ℕ} {a t : Exponent n}
    {S : Support n} (h : KoszulFace (I ^ k) a S) (ht : monomial t (1 : K) ∈ I ^ l) :
    KoszulFace (I ^ (k+l)) (a+t) S := by
  refine ⟨fun v hv => lt_of_lt_of_le (h.1 v hv) (Nat.le_add_right _ _), ?_⟩
  rw [← tsub_add_eq_add_tsub (face_sub_le h),pow_add]
  simpa only [monomial_mul,one_mul] using Ideal.mul_mem_mul h.2 ht

lemma center_power (k : ℕ) : monomial (k • vec (0,1)) (1 : F) ∈ I ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,pow_succ]
    simpa only [monomial_mul,one_mul] using
      Ideal.mul_mem_mul ih (edge_mem (e := (0,1)) (by decide))

lemma endpoint (k : ℕ) (u : V) (hu : u = 0 ∨ u = 1) :
    HasKoszulHomology (I ^ (k+3)) (pairDeg k u u) 10 := by
  have he : big k = big 0 + k • vec (0,1) := by
    unfold big
    rw [show k+2 = 0+2+k by omega,add_smul,add_assoc]
  have hpair : pairDeg k u u = pairDeg 0 u u + k • vec (0,1) := by
    unfold pairDeg
    rw [he,tsub_add_eq_add_tsub (cen_le 0 hu)]
  refine simplex_top (T := top u) ?_ ?_ ?_
  · rcases hu with rfl|rfl <;> decide
  · intro x hx
    rw [hpair, Nat.add_comm k 3]
    exact pow_face_move (base_face u hu x hx) (center_power k)
  · intro S hcard hf
    have hh := lower hf
    rw [deg_pair k u u (cen_le k hu), hcard] at hh
    omega

noncomputable abbrev shifted (k : ℕ) := shiftIdeal (I ^ (k+3)) 10

lemma zero_betti (k : ℕ) : HasKoszulHomology (shifted k) (pairDeg k 0 0) 0 := by
  refine simplex_top (T := {0}) (by simp) ?_ ?_
  · intro x hx
    have hmem : monomial (pairDeg k 0 0) (1 : F) ∈ shifted k :=
      in_shift.mpr ⟨_,endpoint k 0 (Or.inl rfl),le_rfl⟩
    simp only [Finset.mem_singleton] at hx
    subst x
    simpa [KoszulFace] using hmem
  · intro S hs hf
    have hh := shift_lower hf.2
    have hd := face_size hf
    rw [deg_pair k 0 0 (cen_le k (Or.inl rfl)),hs] at hd
    omega

lemma vertex_face (k : ℕ) (u : V) (hu : u = 0 ∨ u = 1) :
    KoszulFace (shifted k) (big k) {u} := by
  refine ⟨?_,in_shift.mpr ⟨_,endpoint k u hu,?_⟩⟩
  · intro j _
    rw [big_app]
    split <;> omega
  · simp only [Finset.sum_singleton,pairDeg,vec]
    exact tsub_le_tsub_left le_self_add _

lemma isolated (k : ℕ) (j : V) (hj : j ≠ 0) :
    ¬ KoszulFace (shifted k) (big k) (insert j {0}) := by
  intro hf
  have he : (∑ x ∈ insert j ({0} : Support 14), Finsupp.single x (1 : ℕ)) = vec (0,j) := by
    rw [Finset.sum_insert (by simpa), Finset.sum_singleton,vec,add_comm]
  have hh := hf.2
  rw [he] at hh
  exact no_pair k j hj (tight_shift hh (deg_pair k 0 j (distinct_le k (Ne.symm hj))))

lemma first_betti (k : ℕ) : HasKoszulHomology (shifted k) (big k) 1 := by
  let T : Support 14 := {0,1}
  refine ⟨bd (dot T), ?_, fun S => by rw [b_eq,bd_bd], ?_⟩
  · intro S h
    obtain ⟨x,hx,rfl⟩ := bd_dot_support h
    have hh : x = 0 ∨ x = 1 := by simpa [T] using hx
    rcases hh with rfl|rfl
    · rw [show T.erase 0 = {1} by decide]
      exact ⟨by simp, vertex_face k 1 (Or.inr rfl)⟩
    · rw [show T.erase 1 = {0} by decide]
      exact ⟨by simp, vertex_face k 0 (Or.inl rfl)⟩
  · rintro ⟨w,hw,he⟩
    have hh := he (T.erase 1)
    rw [b_eq,bd_dot_erase T (by decide),show T.erase 1 = {0} by decide] at hh
    have h0 : bd w {0} = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      by_contra hn
      exact isolated k j (by simpa using hj) (hw _ hn).2
    exact zero_ne_one (h0.symm.trans hh)

-- A linear resolution would force the two total degrees to differ by one.
lemma non_linear (k : ℕ) : ¬ HasLinearResolution (shifted k) := by
  rintro ⟨d,hd⟩
  have h0 := hd _ _ (zero_betti k)
  have h1 := hd _ _ (first_betti k)
  rw [deg_pair k 0 0 (cen_le k (Or.inl rfl))] at h0
  rw [big_deg] at h1
  omega

end EdgeExample

open EdgeExample
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_07319_c2.main) := by
  intro h
  obtain ⟨k,hk⟩ := h 14 F graph graph_linear 10
  exact non_linear k (hk (k+3) (by omega))

