import OMAStatements.S_e_det_exact_matching
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- For the correct-parity approach see El Maalouly, Steiner and Wulf,
-- arXiv:2207.09797. Here the exchanges are defined on an interval of
-- involutions, without choosing cycle orientations or contracting edges.

namespace OMA.R_e_det_exact_matching_R1
open OMA.S_e_det_exact_matching Finset
open scoped Classical

/-- Peel off a smallest nonempty change in the interval from b to m.
The complement stays in the same residue class. A zero-gain change
can be omitted entirely, since its vertices will not be used again. -/
private lemma expand {n : ℕ} (P : (Fin n → Fin n) → Prop) (w : (Fin n → Fin n) → ℕ)
    (t : ℕ) (flip : ∀ a b c, P a → P b → P c → (∀ i, b i = a i ∨ b i = c i) →
        ∃ d, P d ∧ (∀ i, (b i = a i ∧ d i = c i) ∨ (b i = c i ∧ d i = a i)) ∧
          w a + w c = w b + w d) :
    let Q (m : Fin n → Fin n) := P m ∧ w m % 4 = t % 4
    ∀ b, Q b → (∀ q, Q q → w b ≤ w q) →
    ∀ m, Q m → ∃ F : Finset (Fin n → Fin n),
      (∀ q ∈ F, Q q ∧ w b + 4 ≤ w q ∧
        ∀ p, Q p → (∀ i, p i = b i ∨ p i = q i) → p = b ∨ p = q) ∧
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ i, p i = b i ∨ q i = b i) ∧
      (∀ q ∈ F, ∀ i, q i = b i ∨ q i = m i) ∧
      w b + ∑ q ∈ F, (w q - w b) = w m := by
  intro Q b base best
  let inside (p q : Fin n → Fin n) := ∀ i, p i = b i ∨ p i = q i
  let diff (p : Fin n → Fin n) := univ.filter fun i => p i ≠ b i
  have smaller {p q} (h : inside p q) (ne : p ≠ q) : (diff p).card < (diff q).card := by
    have sub : diff p ⊆ diff q := by
      intro i hi
      have g := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,fun e => g (((h i).resolve_left g).trans e)⟩
    apply card_lt_card
    refine ⟨sub, fun rev => ne ?_⟩
    funext i
    rcases h i with g | g
    · by_contra neq
      have hn : q i ≠ b i := fun e => neq (g.trans e.symm)
      exact (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ _,hn⟩))).2 g
    · exact g
  intro m hm
  induction hsize : (diff m).card using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases same : m = b
    · subst m
      exact ⟨∅,by simp⟩
    let choices := univ.filter fun p => Q p ∧ p ≠ b ∧ inside p m
    have nonempty : m ∈ choices :=
      mem_filter.mpr ⟨mem_univ _,hm,same,fun _ => Or.inr rfl⟩
    obtain ⟨q,hq,minq⟩ := exists_min_image choices (fun p => (diff p).card) ⟨m,nonempty⟩
    obtain ⟨good,changed,sub⟩ := (mem_filter.mp hq).2
    have atom : ∀ p, Q p → inside p q → p = b ∨ p = q := by
      intro p hp le
      by_cases e : p = b
      · exact Or.inl e
      right
      by_contra ne
      apply (smaller le ne).not_ge
      apply minq
      refine mem_filter.mpr ⟨mem_univ _,hp,e,?_⟩
      intro i
      rcases le i with u|u
      · exact Or.inl u
      · rw [u]; exact sub i
    obtain ⟨r,hr,split,add⟩ := flip b q m base.1 good.1 hm.1 sub
    have rem : Q r := by
      refine ⟨hr,?_⟩
      have a := base.2
      have c := good.2
      have e := hm.2
      omega
    have rm : inside r m := by
      intro i
      rcases split i with u|u
      · exact .inr u.2
      · exact .inl u.2
    have ne : r ≠ m := by
      rintro rfl
      apply changed
      funext i
      rcases split i with u|u
      · exact u.1
      · exact u.1.trans u.2
    obtain ⟨F,ok,apart,inc,total⟩ := ih _ ((smaller rm ne).trans_eq hsize) r rem rfl
    have within (p) (hp : p ∈ F) : inside p m := by
      intro i
      rcases inc p hp i with e|e
      · exact .inl e
      · rw [e]; exact rm i
    by_cases zero : w q = w b
    · exact ⟨F,ok,apart,within,by omega⟩
    have gain : w b + 4 ≤ w q := by
      have a := base.2
      have c := good.2
      have l := best q good
      omega
    have separate (p) (hp : p ∈ F) (i) : q i = b i ∨ p i = b i := by
      rcases split i with u|u
      · exact .inl u.1
      · exact .inr ((inc p hp i).elim id (fun e => e.trans u.2))
    have fresh : q ∉ F := fun h => changed (funext fun i => or_self_iff.mp (separate q h i))
    refine ⟨insert q F,?_,?_,?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|e
      · exact ⟨good,gain,atom⟩
      · exact ok p e
    · intro p hp x hx different i
      rcases mem_insert.mp hp with rfl|u <;> rcases mem_insert.mp hx with rfl|v
      · exact (different rfl).elim
      · exact separate x v i
      · exact (separate p u i).symm
      · exact apart p u x v different i
    · intro p hp
      rcases mem_insert.mp hp with rfl|e
      · exact sub
      · exact within p e
    · rw [sum_insert fresh]
      omega

/-- Reassemble any disjoint packing, retaining control of its support. -/
private lemma assemble {n : ℕ} (P : (Fin n → Fin n) → Prop) (w : (Fin n → Fin n) → ℕ)
    (flip : ∀ a b c, P a → P b → P c → (∀ i, b i = a i ∨ b i = c i) →
        ∃ d, P d ∧ (∀ i, (b i = a i ∧ d i = c i) ∨ (b i = c i ∧ d i = a i)) ∧
          w a + w c = w b + w d) (b) (base : P b)
    (F : Finset (Fin n → Fin n)) (ok : ∀ q ∈ F, P q ∧ w b ≤ w q)
    (apart : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ i, p i = b i ∨ q i = b i) :
    ∃ m, P m ∧ (∀ i, m i ≠ b i → ∃ p ∈ F, p i ≠ b i) ∧
      w m = w b + ∑ q ∈ F, (w q - w b) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨b,base,by simp⟩
  | @insert q F fresh ih =>
    have inc : F ⊆ insert q F := subset_insert q F
    obtain ⟨m,hm,sub,eq⟩ := ih (fun p hp => ok p (inc hp))
      (fun p hp r hr => apart p (inc hp) r (inc hr))
    obtain ⟨hq,large⟩ := ok q (mem_insert_self _ _)
    have mid (i) : b i = q i ∨ b i = m i := by
      by_cases h : m i = b i
      · exact .inr h.symm
      obtain ⟨p,hp,e⟩ := sub i h
      have ne : q ≠ p := fun g => fresh (g.symm ▸ hp)
      exact .inl (((apart q (mem_insert_self _ _) p (inc hp) ne i).resolve_right e).symm)
    obtain ⟨z,hz,split,add⟩ := flip q b m hq base hm mid
    refine ⟨z,hz,?_,?_⟩
    · intro i ne
      rcases split i with u|u
      · obtain ⟨p,hp,a⟩ := sub i (fun h => ne (u.2.trans h))
        exact ⟨p,inc hp,a⟩
      · exact ⟨q,mem_insert_self _ _,fun h => ne (u.2.trans h)⟩
    · rw [sum_insert fresh]
      omega

private lemma normal {n : ℕ} (P : (Fin n → Fin n) → Prop) (w : (Fin n → Fin n) → ℕ)
    (t : ℕ) (cap : 2*t ≤ n) (flip : ∀ a b c, P a → P b → P c → (∀ i, b i = a i ∨ b i = c i) →
        ∃ d, P d ∧ (∀ i, (b i = a i ∧ d i = c i) ∨ (b i = c i ∧ d i = a i)) ∧
          w a + w c = w b + w d) :
    (∃ m, P m ∧ w m = t) ↔
    let Q (m : Fin n → Fin n) := P m ∧ w m % 4 = t % 4
    ∃ b, Q b ∧ (∀ q, Q q → w b ≤ w q) ∧
      ∃ F : Finset (Fin n → Fin n),
        8 * F.card ≤ n ∧
        (∀ q ∈ F, Q q ∧ w b + 4 ≤ w q ∧
          ∀ p, Q p → (∀ i, p i = b i ∨ p i = q i) → p = b ∨ p = q) ∧
        (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ i, p i = b i ∨ q i = b i) ∧
        w b + ∑ q ∈ F, (w q - w b) = t := by
  let Q (m : Fin n → Fin n) := P m ∧ w m % 4 = t % 4
  constructor
  · rintro ⟨m,pm,exactCount⟩
    have hm : Q m := ⟨pm,by rw [exactCount]⟩
    obtain ⟨b,hb,minb⟩ := exists_min_image (univ.filter Q) w
      ⟨m,mem_filter.mpr ⟨mem_univ _,hm⟩⟩
    have base := (mem_filter.mp hb).2
    have best (q) (h : Q q) := minb q (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨F,ok,apart,_,total⟩ := expand P w t flip b base best m hm
    refine ⟨b,base,best,F,?_,ok,apart,total.trans exactCount⟩
    have bound : ∑ _q ∈ F, 4 ≤ ∑ q ∈ F, (w q - w b) := by
      refine sum_le_sum ?_
      intro q hq
      have g := (ok q hq).2.1
      omega
    rw [sum_const, smul_eq_mul] at bound
    omega
  · rintro ⟨b,hb,_,F,_,ok,apart,total⟩
    have good (q) (hq : q ∈ F) : P q ∧ w b ≤ w q := by
      obtain ⟨a,g,_⟩ := ok q hq
      exact ⟨a.1,by omega⟩
    obtain ⟨m,pm,_,eq⟩ := assemble P w flip b hb.1 F good apart
    exact ⟨m,pm,eq.trans total⟩

/-- Complete the opposite corner of an interval of matchings. The
endpoint count is additive even for an arbitrary Boolean test. -/
def H1 : Prop :=
  ∀ (n : ℕ) (adj test : Fin n → Fin n → Bool),
    let P (m : Fin n → Fin n) :=
      (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i) ∧ ∀ i, adj i (m i) = true
    let w (m : Fin n → Fin n) := (univ.filter fun i => test i (m i) = true).card
    ∀ a b c, P a → P b → P c → (∀ i, b i = a i ∨ b i = c i) →
      ∃ d, P d ∧ (∀ i, (b i = a i ∧ d i = c i) ∨ (b i = c i ∧ d i = a i)) ∧
        w a + w c = w b + w d

/-- Decide an exact packing of disjoint, interval-minimal changes to
a minimum matching of the required parity. We count endpoints of the
less frequent requested colour. Four endpoints are two matching edges. -/
def H2 : Prop :=
  ∃ f : List Bool → Bool, PolyTimeBool f ∧ ∀ x : List Bool,
    f x = true ↔ ∃ (n : ℕ) (adj red : Fin n → Fin n → Bool) (k : ℕ),
      ValidInstance n adj red ∧ x = encode n adj red k ∧ 2*k ≤ n ∧
      let test (i j : Fin n) := if 4*k ≤ n then red i j else !(red i j)
      let t := if 4*k ≤ n then 2*k else n - 2*k
      let P (m : Fin n → Fin n) :=
        (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i) ∧ ∀ i, adj i (m i) = true
      let w (m : Fin n → Fin n) := (univ.filter fun i => test i (m i) = true).card
      let Q (m : Fin n → Fin n) := P m ∧ w m % 4 = t % 4
      ∃ b, Q b ∧ (∀ q, Q q → w b ≤ w q) ∧
        ∃ F : Finset (Fin n → Fin n),
          8 * F.card ≤ n ∧
          (∀ q ∈ F, Q q ∧ w b + 4 ≤ w q ∧
            ∀ p, Q p → (∀ i, p i = b i ∨ p i = q i) → p = b ∨ p = q) ∧
          (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ i, p i = b i ∨ q i = b i) ∧
          w b + ∑ q ∈ F, (w q - w b) = t

theorem main : H1 → H2 → type_of% @OMA.S_e_det_exact_matching.main := by
  rintro flip ⟨f,fast,decides⟩
  refine ⟨f,fast,?_⟩
  intro x
  have bridge (n : ℕ) (adj red : Fin n → Fin n → Bool) (k : ℕ) (lim : 2*k ≤ n) :
      HasExactMatching n adj red k ↔
      let test (i j : Fin n) := if 4*k ≤ n then red i j else !(red i j)
      let t := if 4*k ≤ n then 2*k else n - 2*k
      let P (m : Fin n → Fin n) :=
        (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i) ∧ ∀ i, adj i (m i) = true
      let w (m : Fin n → Fin n) := (univ.filter fun i => test i (m i) = true).card
      let Q (m : Fin n → Fin n) := P m ∧ w m % 4 = t % 4
      ∃ b, Q b ∧ (∀ q, Q q → w b ≤ w q) ∧
        ∃ F : Finset (Fin n → Fin n),
          8 * F.card ≤ n ∧
          (∀ q ∈ F, Q q ∧ w b + 4 ≤ w q ∧
            ∀ p, Q p → (∀ i, p i = b i ∨ p i = q i) → p = b ∨ p = q) ∧
          (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ i, p i = b i ∨ q i = b i) ∧
          w b + ∑ q ∈ F, (w q - w b) = t := by
    let test (i j : Fin n) := if 4*k ≤ n then red i j else !(red i j)
    let t := if 4*k ≤ n then 2*k else n - 2*k
    let P (m : Fin n → Fin n) :=
      (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i) ∧ ∀ i, adj i (m i) = true
    let w (m : Fin n → Fin n) := (univ.filter fun i => test i (m i) = true).card
    have cap : 2*t ≤ n := by unfold t; split <;> omega
    refine Iff.trans ?_ (normal P w t cap (flip n adj test))
    have score (m : Fin n → Fin n) :
        (univ.filter fun i => red i (m i) = true).card = 2*k ↔ w m = t := by
      by_cases small : 4*k ≤ n
      · simp only [w,t,test,if_pos small]
      · have comp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i => red i (m i) = true)
        simp [w,t,test,small] at comp ⊢
        omega
    constructor
    · rintro ⟨m,a,b,c,h⟩
      exact ⟨m,⟨a,b,c⟩,(score m).mp h⟩
    · rintro ⟨m,⟨a,b,c⟩,h⟩
      exact ⟨m,a,b,c,(score m).mpr h⟩
  rw [decides x]
  constructor
  · rintro ⟨n,adj,red,k,v,code,h⟩
    have lim : 2*k ≤ n := by
      obtain ⟨m,_,_,_,eq⟩ := h
      rw [← eq]
      exact card_le_univ _ |>.trans_eq (Fintype.card_fin _)
    exact ⟨n,adj,red,k,v,code,lim,(bridge n adj red k lim).mp h⟩
  · rintro ⟨n,adj,red,k,v,code,lim,h⟩
    exact ⟨n,adj,red,k,v,code,(bridge n adj red k lim).mpr h⟩

end OMA.R_e_det_exact_matching_R1
