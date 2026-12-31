import OMAReductions.R_mse_253518_c2_R1
import Mathlib

-- Credit: @mikkolaaks0
-- Source: https://math.stackexchange.com/questions/253518
-- Source: reductions/mse-253518-c2.R1.lean by @bigdegenenergy
-- for the half-square, quarter-cell and rigid motion conventions.

/-!
Two bounds for dissecting two copies of a polyomino of area A.

* Theorem twoArea proves the unconditional discrete bound 2A+2, even with holes.
  Use opposite checkerboard diagonals on the two copies. Grow a spanning
  tree. With each new square, attach two half-squares to the old fans at
  the ends of the shared edge and start two singleton fans. The fans are
  cyclic intervals of at most four sectors. There are exactly 2A+2 fans of
  total size 4A, so there are enough singletons for all triples.
  They can be packed into the target diamonds with no reflections.
* For A+3 we eliminate all piece, cover, cut and connectedness variables.
  Seek an injection of the 4A checkerboard flags into the target, with
  local descent to a same-motion, same-copy neighbor except on at most
  A+3 flags. Components are reconstructed from closed sets. The sharp
  criterion is sufficient and restricts the allowed source cuts.
  We leave open the sparse case and an inductive step for full blocks.

This is about the discrete step only. Geometric realization is separate.
-/

open Finset OMA.S_mse_253518_c2
namespace OMA.R_mse_253518_c2_R1_H1_R1

private lemma srcFacts :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  (∀ p t, t ∈ src p ↔ (t.1,t.2.1) = p) ∧ (∀ p, (src p).card = 4) ∧
  ∀ a b, a ≠ b → Disjoint (src a) (src b) := by
  intro src
  have sm (p : Cell) (t : ℤ × ℤ × Fin 4) : t ∈ src p ↔ (t.1,t.2.1) = p := by
    rcases p with ⟨u,v⟩
    rcases t with ⟨x,y,q⟩
    fin_cases q <;> simp [src]
  refine ⟨sm, ?_, ?_⟩
  · intro p
    simp [src]
  · intro a b h
    exact disjoint_left.2 fun {x} ha hb => h (((sm a x).1 ha).symm.trans ((sm b x).1 hb))

set_option maxHeartbeats 1300000 in
private lemma sideFacts :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  (∀ a b, adj a b → adj b a) ∧
    ∀ a b : Cell, |a.1-b.1| + |a.2-b.2| = 1 →
      ∃ x ∈ src a, ∃ y ∈ src a, x ≠ y ∧
        (∃ i ∈ src b, v i = v x ∧ adj i x) ∧ (∃ j ∈ src b, v j = v y ∧ adj j y) := by
  intro src v adj
  constructor
  · rintro ⟨u,w,q⟩ ⟨x,y,k⟩ (⟨rfl,rfl,rfl⟩|⟨rfl,h,hq,hk⟩|⟨rfl,h,hq,hk⟩|⟨rfl,h,hq,hk⟩|⟨rfl,h,hq,hk⟩)
    · exact .inl ⟨rfl,rfl,by fin_cases q <;> decide⟩
    · exact .inr (.inr (.inl ⟨rfl,h,hq,hk⟩))
    · exact .inr (.inl ⟨rfl,h,hq,hk⟩)
    · exact .inr (.inr (.inr (.inr ⟨rfl,h,hq,hk⟩)))
    · exact .inr (.inr (.inr (.inl ⟨rfl,h,hq,hk⟩)))
  rintro ⟨u,w⟩ ⟨x,y⟩ hh
  change |u-x| + |w-y| = 1 at hh
  rw [abs_eq_max_neg,abs_eq_max_neg] at hh
  have : (x = u-1 ∧ y = w) ∨ (x = u+1 ∧ y = w) ∨ (x = u ∧ y = w-1) ∨
      (x = u ∧ y = w+1) := by omega
  rcases this with (⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩) <;> subst x y
  · refine ⟨(u,w,0),?_,(u,w,3),?_,?_,⟨(u-1,w,1),?_,?_,?_⟩,⟨(u-1,w,2),?_,?_,?_⟩⟩ <;>
      norm_num [src,v,adj] <;> omega
  · refine ⟨(u,w,1),?_,(u,w,2),?_,?_,⟨(u+1,w,0),?_,?_,?_⟩,⟨(u+1,w,3),?_,?_,?_⟩⟩ <;>
      norm_num [src,v,adj] <;> omega
  · refine ⟨(u,w,0),?_,(u,w,1),?_,?_,⟨(u,w-1,3),?_,?_,?_⟩,⟨(u,w-1,2),?_,?_,?_⟩⟩ <;>
      norm_num [src,v,adj] <;> omega
  · refine ⟨(u,w,3),?_,(u,w,2),?_,?_,⟨(u,w+1,0),?_,?_,?_⟩,⟨(u,w+1,1),?_,?_,?_⟩⟩ <;>
      norm_num [src,v,adj] <;> omega

set_option maxHeartbeats 2000000 in
private lemma turns :
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let tri : Cell → Fin 4 → ℤ × ℤ × Fin 4 := fun p q =>
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0), p.2 - (if q = 2 ∨ q = 3 then 1 else 0), q)
  let ctr : Cell → Cell := fun p => (p.1 - p.2, p.1 + p.2 + 1)
  let rt : Fin 4 → ℤ × ℤ → ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
    let p := match k with
      | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
      | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
    (p.1, p.2, q + k)
  (∀ t, tri (v t) t.2.2 = t) ∧ (∀ p q, v (tri p q) = p) ∧ Function.Injective ctr ∧
  ∀ (k : Fin 4) (p c : Cell), ∃ d : Cell, ∀ q, rt k d (tri p q) = tri c (q+k) := by
  intro v tri ctr rt
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,y,q⟩
    simp [tri,v]
  · intro p q
    simp [tri,v]
  · rintro ⟨x,y⟩ ⟨a,b⟩ h
    simp [ctr] at h ⊢
    omega
  rintro k ⟨x,y⟩ ⟨a,b⟩
  have ks : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases ks k with (rfl|rfl|rfl|rfl)
  · refine ⟨(a-x,b-y), fun q => ?_⟩
    rcases ks q with (rfl|rfl|rfl|rfl) <;> simp +decide [tri,rt]
  · refine ⟨(a+y,b-x), fun q => ?_⟩
    rcases ks q with (rfl|rfl|rfl|rfl) <;> simp +decide [tri,rt] <;> omega
  · refine ⟨(a+x,b+y), fun q => ?_⟩
    rcases ks q with (rfl|rfl|rfl|rfl) <;> simp +decide [tri,rt] <;> omega
  · refine ⟨(a-y,b+x), fun q => ?_⟩
    rcases ks q with (rfl|rfl|rfl|rfl) <;> simp +decide [tri,rt] <;> omega

-- A connected subset of a four-cycle occupies a cyclic interval.
set_option maxHeartbeats 1300000 in
private lemma fitArc :
    ∀ B : Finset (Fin 4), (B.card = 2 →
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ b ≠ a + 2) →
      ∃ k : Fin 4, ∀ q ∈ B, (q + k).val < B.card := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma componentShape :
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let _tri : Cell → Fin 4 → ℤ × ℤ × Fin 4 := fun p q =>
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0), p.2 - (if q = 2 ∨ q = 3 then 1 else 0), q)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  ∀ U : Finset (ℤ × ℤ × Fin 4), U.Nonempty →
    (∀ x ∈ U, ∀ y ∈ U, v x = v y) →
    (∀ B ⊆ U, B.Nonempty → B ≠ U → ∃ a ∈ B, ∃ b ∈ U \ B, adj a b) →
    U.card ≤ 4 ∧ ∃ k : Fin 4, ∀ x ∈ U, (x.2.2 + k).val < U.card := by
  intro v tri adj U hne hv hc
  obtain ⟨inv, _, _, _⟩ := turns
  let f : ℤ × ℤ × Fin 4 → Fin 4 := fun x => x.2.2
  have inj : Set.InjOn f (↑U : Set (ℤ × ℤ × Fin 4)) := by
    intro x hx y hy he
    calc
      x = tri (v x) (f x) := (inv x).symm
      _ = tri (v y) (f y) := by rw [he, hv x hx y hy]
      _ = y := inv y
  let B := U.image f
  have hB : B.card = U.card := card_image_of_injOn inj
  have ht : B.card ≤ 4 := by simpa using card_le_univ B
  refine ⟨hB ▸ ht, ?_⟩
  have hb : B.card = 2 → ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ b ≠ a + 2 := by
    intro h2
    obtain ⟨x,hx⟩ := hne
    obtain ⟨a,ha,b,hb,hab⟩ := hc {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _) (by
      intro hh
      have hh' := congr_arg Finset.card hh
      rw [card_singleton] at hh'
      omega)
    rw [mem_singleton] at ha
    subst a
    obtain ⟨hy,hne'⟩ := mem_sdiff.mp hb
    have ne : f x ≠ f b := fun he => hne' (mem_singleton.mpr (inj hx hy he).symm)
    refine ⟨f x,mem_image_of_mem _ hx,f b,mem_image_of_mem _ hy,ne,?_⟩
    have he := hv x hx b hy
    intro ho
    rcases x with ⟨u,w,q⟩
    rcases b with ⟨z,t,j⟩
    change j = q + 2 at ho
    subst j
    have qs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [adj,v] at he hab <;> omega
  obtain ⟨k,hk⟩ := fitArc B hb
  exact ⟨k,fun x hx => (hk (f x) (mem_image_of_mem _ hx)).trans_eq hB⟩

-- A square is cut on the two different diagonals in the two copies.
-- Each quarter has exactly two candidate halves, one per copy.
set_option maxHeartbeats 900000 in
private lemma cutFacts :
  let tq : ℤ × ℤ × Fin 4 → Finset (ℤ × ℤ × Fin 4) := fun ⟨u, v, q⟩ =>
    {(u, v, q), (u, v, q - 1)}
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : ℤ × ℤ × Fin 4 → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  (∀ t, col (t.1,t.2.1,t.2.2+1) ≠ col t) ∧
  ∀ t x, t ∈ tq x ↔ x = t ∨ x = (t.1,t.2.1,t.2.2+1) := by
  intro tq v col
  constructor
  · rintro ⟨x,y,q⟩
    have qs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [col,v] <;> omega
  · rintro ⟨x,y,q⟩ ⟨u,w,k⟩
    simp only [tq,mem_insert,mem_singleton,Prod.mk.injEq]
    rw [eq_sub_iff_add_eq]
    constructor
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · exact .inl ⟨rfl,rfl,rfl⟩
      · exact .inr ⟨rfl,rfl,rfl⟩
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · exact .inl ⟨rfl,rfl,rfl⟩
      · exact .inr ⟨rfl,rfl,rfl⟩

private lemma flagCount (A : Finset Cell) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
    A.biUnion fun p =>
      {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
       (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let ctr : Cell → Cell := fun p => (p.1 - p.2, p.1 + p.2 + 1)
  let tri : Cell → Fin 4 → ℤ × ℤ × Fin 4 := fun p q =>
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0), p.2 - (if q = 2 ∨ q = 3 then 1 else 0), q)
  (A.biUnion src).card = 4*A.card ∧ (tgt A).card ≤ 4*A.card ∧
  ∀ p ∈ A, ∀ q, tri (ctr p) q ∈ tgt A := by
  intro src tgt ctr tri
  have hc : ∀ p, (src p).card = 4 := srcFacts.2.1
  have hd : (↑A : Set Cell).PairwiseDisjoint src :=
    fun a _ b _ hab => srcFacts.2.2 a b hab
  refine ⟨?_,?_,?_⟩
  · rw [card_biUnion hd, sum_const_nat (fun a _ => hc a), mul_comm]
  · apply card_biUnion_le.trans
    have ht (p : Cell) :
        ({(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
          (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)} :
          Finset (ℤ × ℤ × Fin 4)).card = 4 := by simp
    rw [sum_const_nat (fun a _ => ht a), mul_comm]
  · intro p hp q
    apply mem_biUnion.mpr
    refine ⟨p,hp,?_⟩
    fin_cases q <;> simp +decide [tri,ctr]

-- Assemble any partition of the checkerboard flags carrying compatible
-- motions. Injectivity into the target is enough by area counting.
set_option maxHeartbeats 2400000 in
private lemma assemble (A : Finset Cell) (N : ℕ) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : ℤ × ℤ × Fin 4 → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let tq : ℤ × ℤ × Fin 4 → Finset (ℤ × ℤ × Fin 4) := fun ⟨u, v, q⟩ =>
    {(u, v, q), (u, v, q - 1)}
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
    let p := match k with
      | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
      | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
    (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
    A.biUnion fun p =>
      {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
       (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  ∀ (F : Finset (Finset (ℤ × ℤ × Fin 4))) (r : Finset (ℤ × ℤ × Fin 4) → Fin 4) (d : Finset (ℤ × ℤ × Fin 4) → Cell),
    F.card ≤ N →
    F.biUnion id = A.biUnion src →
    (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) →
    (∀ U ∈ F, U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, col x = col y) ∧
      ∀ B ⊆ U, B.Nonempty → B ≠ U → ∃ a ∈ B, ∃ b ∈ U \ B, adj a b) →
    (∀ U ∈ F, ∀ t ∈ U, rt (r U) (d U) t ∈ tgt A) →
    (∀ U ∈ F, ∀ x ∈ U, ∀ W ∈ F, ∀ y ∈ W, rt (r U) (d U) x = rt (r W) (d W) y → x = y) →
    ∃ n : ℕ, n ≤ N ∧
      ∃ (P : Fin n → Finset (ℤ × ℤ × Fin 4)) (c : Fin n → Bool) (r : Fin n → Fin 4) (d : Fin n → ℤ × ℤ),
        (∀ i, (P i).Nonempty ∧ ∀ B ⊆ P i, B.Nonempty → B ≠ P i → ∃ a ∈ B, ∃ b ∈ P i \ B, adj a b) ∧
        (∀ s : Bool, (Finset.univ.filter (c · = s)).biUnion (fun i => (P i).biUnion tq) =
          A.biUnion fun p => {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}) ∧
        (∀ i j, i ≠ j → c i = c j → Disjoint ((P i).biUnion tq) ((P j).biUnion tq)) ∧
        (Finset.univ.biUnion (fun i => (P i).image (rt (r i) (d i))) = tgt A ∧
          Pairwise fun i j => Disjoint ((P i).image (rt (r i) (d i))) ((P j).image (rt (r j) (d j)))) := by
  intro src v col tq adj rt tgt F r d cnt cov sep CF sub inj
  let e : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let P (i : Fin F.card) := (e i).val
  have pm (i) : P i ∈ F := (e i).property
  have pinj : Function.Injective P := fun _ _ he => e.injective (Subtype.ext he)
  have pn (i) : (P i).Nonempty := (CF _ (pm i)).1
  let c (i) := col (pn i).choose
  have cp (i) (x) (hx : x ∈ P i) : c i = col x :=
    (CF _ (pm i)).2.1 _ (pn i).choose_spec x hx
  have piF : univ.image P = F := by
    ext U
    constructor
    · intro hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact pm i
    · intro hu
      obtain ⟨i,hi⟩ := e.surjective ⟨U,hu⟩
      exact mem_image.mpr ⟨i,mem_univ _,congr_arg Subtype.val hi⟩
  have hcov (t : ℤ × ℤ × Fin 4) : (∃ i, t ∈ P i) ↔ (t.1,t.2.1) ∈ A := by
    have hc : univ.biUnion P = A.biUnion src := by
      simpa only [image_biUnion,id_eq] using (congr_arg (fun D : Finset (Finset (ℤ × ℤ × Fin 4)) =>
        D.biUnion id) piF).trans cov
    have hs (a : Cell) (x : ℤ × ℤ × Fin 4) : x ∈ src a ↔ (x.1,x.2.1) = a := srcFacts.1 a x
    simpa [mem_biUnion,hs] using
      (show t ∈ univ.biUnion P ↔ t ∈ A.biUnion src from by rw [hc])
  have dis (i j) (h : i ≠ j) : Disjoint (P i) (P j) :=
    sep _ (pm i) _ (pm j) (fun he => h (pinj he))
  have alt (x : ℤ × ℤ × Fin 4) : col (x.1,x.2.1,x.2.2+1) ≠ col x := cutFacts.1 x
  have st (t x) : t ∈ tq x ↔ x = t ∨ x = (t.1,t.2.1,t.2.2+1) := cutFacts.2 t x
  let g (U) := rt (r U) (d U)
  refine ⟨F.card, cnt, P, c, r ∘ P, d ∘ P,
    fun i => ⟨pn i,(CF _ (pm i)).2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro s
    ext t
    change t ∈ (univ.filter (c · = s)).biUnion (fun i => (P i).biUnion tq) ↔ t ∈ A.biUnion src
    have h : t ∈ A.biUnion src ↔ (t.1,t.2.1) ∈ A := by
      have hm (p : Cell) : t ∈ src p ↔ (t.1,t.2.1) = p := srcFacts.1 p _
      simp [mem_biUnion,hm]
    rw [h]
    constructor
    · intro ht
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hi
      have := (hcov x).1 ⟨i,hx⟩
      rcases (st t x).mp hx' with rfl|rfl <;> exact this
    intro ht
    let u : ℤ × ℤ × Fin 4 := (t.1,t.2.1,t.2.2+1)
    have sel : ∃ x ∈ ({t,u} : Finset (ℤ × ℤ × Fin 4)), col x = s := by
      by_cases he : col t = s
      · exact ⟨t,mem_insert_self _ _,he⟩
      have hn : col u ≠ col t := alt _
      exact ⟨u,mem_insert_of_mem (mem_singleton_self _),by
        exact (show ∀ a b c : Bool, a ≠ c → b ≠ a → b = c from by decide) _ _ _ he hn⟩
    obtain ⟨x,hx,hxs⟩ := sel
    rw [mem_insert,mem_singleton] at hx
    obtain ⟨i,hi⟩ := (hcov x).2 (by rcases hx with rfl|rfl <;> exact ht)
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(cp i x hi).trans hxs⟩,
      mem_biUnion.mpr ⟨x,hi,(st t x).2 hx⟩⟩
  · intro i j hij hc
    apply disjoint_left.2
    intro t ht hu
    obtain ⟨x,hx,htx⟩ := mem_biUnion.mp ht
    obtain ⟨y,hy,hty⟩ := mem_biUnion.mp hu
    have he := (cp _ x hx).symm.trans (hc.trans (cp _ y hy))
    have hxy : x = y := by
      rcases (st t x).1 htx with ex|ex <;> rcases (st t y).1 hty with ey|ey <;> subst x y
      · rfl
      · exact (alt _ he.symm).elim
      · exact (alt _ he).elim
      · rfl
    exact disjoint_left.mp (dis i j hij) hx (hxy.symm ▸ hy)
  · change univ.biUnion (fun i => (P i).image (g (P i))) = tgt A
    rw [← image_biUnion (f := P) (s := univ) (t := fun U => U.image (g U)), piF]
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨U,hu,ht⟩ := mem_biUnion.mp ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact sub _ hu _ hx
    have hd : (↑F : Set (Finset (ℤ × ℤ × Fin 4))).PairwiseDisjoint id :=
      fun U hu W hw hne => sep _ hu _ hw hne
    obtain ⟨cntA,cap,_⟩ := flagCount A
    apply cap.trans
    have hds : (↑F : Set (Finset (ℤ × ℤ × Fin 4))).PairwiseDisjoint (fun U => U.image (g U)) := by
      intro U hu W hw hne
      apply disjoint_left.2
      intro t ht ht'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨y,hy,hxy⟩ := mem_image.mp ht'
      have h := inj _ hw _ hy _ hu _ hx hxy
      exact disjoint_left.mp (sep _ hu _ hw hne) hx (h ▸ hy)
    have he : (A.biUnion src).card = 4*A.card := cntA
    rw [← he, ← cov, card_biUnion hd, card_biUnion hds]
    exact le_of_eq (sum_congr rfl fun U hu => (card_image_of_injOn
      (show Set.InjOn (g U) (↑U : Set (ℤ × ℤ × Fin 4)) from fun _ hx _ hy he =>
        inj _ hu _ hx _ hu _ hy he)).symm)
  · intro i j hij
    apply disjoint_left.2
    intro t ht hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,hxy⟩ := mem_image.mp hu
    have he := inj _ (pm j) y hy _ (pm i) x hx hxy
    exact disjoint_left.mp (dis i j hij) hx (he ▸ hy)

private lemma fanReach (A : Finset Cell) (hne : A.Nonempty) (he : edgeConnected A)
    (Q : Finset Cell → Prop) (hstart : ∀ a, Q {a})
    (hstep : ∀ B : Finset Cell, Q B → ∀ a ∉ B, ∀ b ∈ B,
      |a.1 - b.1| + |a.2 - b.2| = 1 → Q (insert a B)) : Q A := by
  classical
  obtain ⟨a, ha⟩ := hne
  let D := A.powerset.filter fun B => B.Nonempty ∧ Q B
  have hd : D.Nonempty :=
    ⟨{a}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr ha), Finset.singleton_nonempty _, hstart a⟩⟩
  obtain ⟨B, hB, hmax⟩ := D.exists_max_image (fun s => s.card) hd
  obtain ⟨hp, hb, hq⟩ := Finset.mem_filter.mp hB
  have hsub := Finset.mem_powerset.mp hp
  by_cases e : B = A
  · exact e ▸ hq
  obtain ⟨p, hpB, q, hqB, hpq⟩ := he B hsub hb e
  obtain ⟨hqA, hq'⟩ := Finset.mem_sdiff.mp hqB
  have hqp : |q.1 - p.1| + |q.2 - p.2| = 1 := by
    rw [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2]
    exact hpq
  have hi : insert q B ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hqA hsub),
      ⟨q, Finset.mem_insert_self _ _⟩, hstep B hq q hq' p hpB hqp⟩
  have hle : (insert q B).card ≤ B.card := hmax _ hi
  rw [Finset.card_insert_of_notMem hq'] at hle
  omega

private lemma fanAttachCut {X : Type} [DecidableEq X] (adj : X → X → Prop)
    (hs : ∀ a b, adj a b → adj b a) (U : Finset X) (i x : X)
    (hi : i ∈ U) (hix : adj i x)
    (hu : ∀ C ⊆ U, C.Nonempty → C ≠ U → ∃ a ∈ C, ∃ b ∈ U \ C, adj a b)
    (B : Finset X) (hb : B ⊆ insert x U) (hne : B.Nonempty) (hne' : B ≠ insert x U) :
    ∃ a ∈ B, ∃ b ∈ insert x U \ B, adj a b := by
  by_cases h : (B ∩ U).Nonempty
  · by_cases he : B ∩ U = U
    · have hsub : U ⊆ B := by
        have h' : B ∩ U ⊆ B := Finset.inter_subset_left
        rwa [he] at h'
      have hx : x ∉ B := fun hx =>
        hne' (Finset.Subset.antisymm hb (Finset.insert_subset hx hsub))
      exact ⟨i, hsub hi, x, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hx⟩, hix⟩
    obtain ⟨a, ha, b, hb', hab⟩ := hu (B ∩ U) Finset.inter_subset_right h he
    obtain ⟨hbu, hbc⟩ := Finset.mem_sdiff.mp hb'
    exact ⟨a, (Finset.mem_inter.mp ha).1, b, Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_of_mem hbu, fun hbb => hbc (Finset.mem_inter.mpr ⟨hbb, hbu⟩)⟩, hab⟩
  obtain ⟨a, ha⟩ := hne
  have hx : x ∈ B := by
    rcases Finset.mem_insert.mp (hb ha) with rfl | haU
    · exact ha
    · exact (h ⟨a, Finset.mem_inter.mpr ⟨ha, haU⟩⟩).elim
  exact ⟨x, hx, i, Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_of_mem hi, fun hib => h ⟨i, Finset.mem_inter.mpr ⟨hib, hi⟩⟩⟩,
    hs i x hix⟩

private lemma fanAppend {X : Type} [DecidableEq X] (good : Finset X → Prop)
    (F : Finset (Finset X)) (hd : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V)
    (hg : ∀ U ∈ F, good U) (T : Finset X) (ht : T.Nonempty) (hok : good T)
    (hdis : Disjoint T (F.biUnion id)) :
    (insert T F).card = F.card + 1 ∧
      (∀ U ∈ insert T F, ∀ V ∈ insert T F, U ≠ V → Disjoint U V) ∧
      ∀ U ∈ insert T F, good U := by
  have hsep : ∀ U ∈ F, Disjoint T U :=
    (Finset.disjoint_biUnion_right T F id).mp hdis
  have hnew : T ∉ F := by
    obtain ⟨x, hx⟩ := ht
    exact fun h => Finset.disjoint_left.mp (hsep T h) hx hx
  refine ⟨Finset.card_insert_of_notMem hnew, ?_, ?_⟩
  · intro U hU V hV hne
    rcases Finset.mem_insert.mp hU with rfl | hu
    · rcases Finset.mem_insert.mp hV with rfl | hv
      · exact (hne rfl).elim
      · exact hsep _ hv
    · rcases Finset.mem_insert.mp hV with rfl | hv
      · exact (hsep _ hu).symm
      · exact hd _ hu _ hv hne
  · intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hok
    · exact hg _ hU

private lemma fanAddSingles {X : Type} [DecidableEq X] (good : Finset X → Prop)
    (hs : ∀ x, good {x}) (F : Finset (Finset X))
    (hd : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) (hg : ∀ U ∈ F, good U)
    (D : Finset X) (hdis : Disjoint D (F.biUnion id)) :
    ∃ G : Finset (Finset X), G.card = F.card + D.card ∧ G.biUnion id = D ∪ F.biUnion id ∧
      (∀ U ∈ G, ∀ V ∈ G, U ≠ V → Disjoint U V) ∧ ∀ U ∈ G, good U := by
  induction D using Finset.induction_on with
  | empty => exact ⟨F, by simp, by simp, hd, hg⟩
  | insert x D hx ih =>
    obtain ⟨hxF, hDF⟩ := Finset.disjoint_insert_left.mp hdis
    obtain ⟨G, hc, hcov, hsep, hok⟩ := ih hDF
    have hnew : Disjoint ({x} : Finset X) (G.biUnion id) := by
      rw [hcov, Finset.disjoint_singleton_left, Finset.mem_union]
      exact fun h => h.elim hx hxF
    obtain ⟨hcard, hsep', hok'⟩ :=
      fanAppend good G hsep hok {x} (Finset.singleton_nonempty x) (hs x) hnew
    refine ⟨insert {x} G, ?_, ?_, hsep', hok'⟩
    · rw [hcard, hc, Finset.card_insert_of_notMem hx, Nat.add_assoc]
    · rw [Finset.biUnion_insert, id_eq, hcov, Finset.singleton_union, Finset.insert_union]

private lemma fanAttachOne {X : Type} [DecidableEq X] (good : Finset X → Prop)
    (F : Finset (Finset X)) (hd : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V)
    (hg : ∀ U ∈ F, good U) (x i : X) (hx : x ∉ F.biUnion id) (hi : i ∈ F.biUnion id)
    (hattach : ∀ U : Finset X, i ∈ U → good U → good (insert x U)) :
    ∃ G : Finset (Finset X), G.card = F.card ∧ G.biUnion id = insert x (F.biUnion id) ∧
      (∀ U ∈ G, ∀ V ∈ G, U ≠ V → Disjoint U V) ∧ ∀ U ∈ G, good U := by
  obtain ⟨T, ht, hiT⟩ := Finset.mem_biUnion.mp hi
  have hdis : Disjoint (insert x T) ((F.erase T).biUnion id) := by
    refine (Finset.disjoint_biUnion_right _ _ _).mpr ?_
    intro U hU
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hU
    exact Finset.disjoint_insert_left.mpr
      ⟨fun h => hx (Finset.mem_biUnion.mpr ⟨U, hu, h⟩), hd T ht U hu hne.symm⟩
  obtain ⟨hcard, hsep, hok⟩ := fanAppend good (F.erase T)
    (fun U hU V hV => hd U (Finset.mem_of_mem_erase hU) V (Finset.mem_of_mem_erase hV))
    (fun U hU => hg U (Finset.mem_of_mem_erase hU)) (insert x T)
    ⟨x, Finset.mem_insert_self _ _⟩ (hattach T hiT (hg T ht)) hdis
  refine ⟨insert (insert x T) (F.erase T), hcard.trans (Finset.card_erase_add_one ht),
    ?_, hsep, hok⟩
  have hcov : T ∪ (F.erase T).biUnion id = F.biUnion id := by
    calc
      _ = (insert T (F.erase T)).biUnion id := Finset.biUnion_insert.symm
      _ = _ := by rw [Finset.insert_erase ht]
  rw [Finset.biUnion_insert, id_eq, Finset.insert_union, hcov]

private lemma growFans {X : Type} [DecidableEq X] (src : Cell → Finset X) (v : X → Cell)
    (adj : X → X → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hc : ∀ a, (src a).card = 4) (hd : ∀ a b, a ≠ b → Disjoint (src a) (src b))
    (hn : ∀ a b : Cell, |a.1 - b.1| + |a.2 - b.2| = 1 →
      ∃ x ∈ src a, ∃ y ∈ src a, x ≠ y ∧
        (∃ i ∈ src b, v i = v x ∧ adj i x) ∧ (∃ j ∈ src b, v j = v y ∧ adj j y))
    (A : Finset Cell) (hne : A.Nonempty) (he : edgeConnected A) :
    ∃ F : Finset (Finset X), F.card = 2 * A.card + 2 ∧ F.biUnion id = A.biUnion src ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      (∀ U ∈ F, U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, v x = v y) ∧
        ∀ B ⊆ U, B.Nonempty → B ≠ U → ∃ a ∈ B, ∃ b ∈ U \ B, adj a b) := by
  let good := fun U : Finset X => U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, v x = v y) ∧
    ∀ B ⊆ U, B.Nonempty → B ≠ U → ∃ a ∈ B, ∃ b ∈ U \ B, adj a b
  have hone : ∀ x, good {x} := by
    intro x
    refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    · intro B hB hb hne'
      exact ((Finset.subset_singleton_iff.mp hB).elim hb.ne_empty hne').elim
  have hattach : ∀ i x, v i = v x → adj i x →
      ∀ U : Finset X, i ∈ U → good U → good (insert x U) := by
    intro i x hv ha U hi hu
    obtain ⟨_, hvU, hcut⟩ := hu
    have hv' : ∀ b ∈ insert x U, v b = v x := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      · exact (hvU b hb i hi).trans hv
    exact ⟨⟨x, Finset.mem_insert_self _ _⟩, fun a ha' b hb =>
      (hv' a ha').trans (hv' b hb).symm, fanAttachCut adj hs U i x hi ha hcut⟩
  let Q := fun B : Finset Cell => ∃ F : Finset (Finset X),
    F.card = 2 * B.card + 2 ∧ F.biUnion id = B.biUnion src ∧
    (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧ ∀ U ∈ F, good U
  refine fanReach A hne he Q ?_ ?_
  · intro a
    obtain ⟨F, hF, hf, hsep, hok⟩ :=
      fanAddSingles good hone ∅ (by simp) (by simp) (src a) (by simp)
    refine ⟨F, ?_, ?_, hsep, hok⟩
    · simp [hF, hc]
    · simpa using hf
  intro B hB a ha b hb hab
  obtain ⟨F, hF, hf, hsep, hok⟩ := hB
  obtain ⟨x, hx, y, hy, hxy, ⟨i, hi, hvi, hix⟩, ⟨j, hj, hvj, hjy⟩⟩ := hn a b hab
  have hdis : Disjoint (src a) (F.biUnion id) := by
    rw [hf]
    exact (Finset.disjoint_biUnion_right _ _ _).mpr
      (fun p hp => hd a p (fun e => ha (e.symm ▸ hp)))
  have hsub : src b ⊆ F.biUnion id := by
    rw [hf]
    exact Finset.subset_biUnion_of_mem src hb
  -- The second attachment can use the piece just enlarged by the first one.
  obtain ⟨G, hG, hg, hsepG, hokG⟩ := fanAttachOne good F hsep hok x i
    (Finset.disjoint_left.mp hdis hx) (hsub hi) (hattach i x hvi hix)
  have hyG : y ∉ G.biUnion id := by
    rw [hg, Finset.mem_insert]
    exact fun h => h.elim hxy.symm (Finset.disjoint_left.mp hdis hy)
  have hjG : j ∈ G.biUnion id := by
    rw [hg]
    exact Finset.mem_insert_of_mem (hsub hj)
  obtain ⟨H, hH, hh, hsepH, hokH⟩ :=
    fanAttachOne good G hsepG hokG y j hyG hjG (hattach j y hvj hjy)
  have hpair : ({y, x} : Finset X) ⊆ src a :=
    Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hx)
  have hcov : H.biUnion id = {y, x} ∪ F.biUnion id := by
    rw [hh, hg, Finset.insert_union, Finset.singleton_union]
  have hrem : Disjoint (src a \ {y, x}) (H.biUnion id) := by
    rw [hcov]
    exact Finset.disjoint_union_right.mpr ⟨Finset.sdiff_disjoint,
      Finset.disjoint_of_subset_left (fun _ hz => (Finset.mem_sdiff.mp hz).1) hdis⟩
  obtain ⟨K, hK, hk, hsepK, hokK⟩ :=
    fanAddSingles good hone H hsepH hokH (src a \ {y, x}) hrem
  refine ⟨K, ?_, ?_, hsepK, hokK⟩
  · rw [hK, hH, hG, hF, Finset.card_sdiff_of_subset hpair, hc,
      Finset.card_pair_eq_two_iff.mpr hxy.symm, Finset.card_insert_of_notMem ha]
    omega
  · rw [hk, hcov, ← Finset.union_assoc, Finset.sdiff_union_of_subset hpair,
      hf, Finset.biUnion_insert]

-- Consecutive offsets within a single cell, in any order.
private lemma fanOffsets {α : Type} [DecidableEq α] (B : Finset α) (sz : α → ℕ) :
    ∃ k : α → ℕ, (∀ x ∈ B, k x + sz x ≤ ∑ y ∈ B, sz y) ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → k x + sz x ≤ k y ∨ k y + sz y ≤ k x := by
  induction B using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a B ha ih =>
    obtain ⟨k, hk, hsep⟩ := ih
    refine ⟨fun x => if x = a then ∑ y ∈ B, sz y else k x, ?_, ?_⟩
    · intro x hx
      rw [Finset.sum_insert ha]
      by_cases h : x = a
      · subst x
        simp only [ite_true]
        exact le_of_eq (Nat.add_comm _ _)
      · simp only [if_neg h]
        exact (hk x (Finset.mem_of_mem_insert_of_ne hx h)).trans (Nat.le_add_left _ _)
    · intro x hx y hy hxy
      by_cases h : x = a
      · subst x
        have hne := Ne.symm hxy
        right
        simpa only [if_neg hne, ite_true] using
          hk y (Finset.mem_of_mem_insert_of_ne hy hne)
      have hx' := Finset.mem_of_mem_insert_of_ne hx h
      by_cases h' : y = a
      · subst y
        left
        simpa only [if_neg h, ite_true] using hk x hx'
      simp only [if_neg h, if_neg h']
      exact hsep x hx' y (Finset.mem_of_mem_insert_of_ne hy h') hxy

-- A block of mass four can be removed using at most two fans, unless
-- every fan already has size at most two. In that case the mass alone
-- guarantees the required count for the remaining cells.
private lemma fanBlock {α : Type} [DecidableEq α] (F : Finset α) (sz : α → ℕ)
    (hpos : ∀ x ∈ F, 0 < sz x ∧ sz x ≤ 4)
    (htot : 4 ≤ ∑ x ∈ F, sz x) (hcnt : (∑ x ∈ F, sz x) ≤ 2 * F.card) :
    ∃ B ⊆ F, (∑ x ∈ B, sz x) = 4 ∧ (B.card ≤ 2 ∨ ∀ x ∈ F, sz x ≤ 2) := by
  have pair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → sz x + sz y = 4 →
      ∃ B ⊆ F, (∑ z ∈ B, sz z) = 4 ∧ (B.card ≤ 2 ∨ ∀ z ∈ F, sz z ≤ 2) := by
    intro x hx y hy hxy hsum
    refine ⟨{x,y}, Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
      ?_, Or.inl (Finset.card_pair_eq_two_iff.mpr hxy).le⟩
    rw [Finset.sum_pair hxy, hsum]
  by_cases h4 : ∃ x ∈ F, sz x = 4
  · obtain ⟨x, hx, h⟩ := h4
    exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp [h], Or.inl (by simp)⟩
  by_cases h3 : ∃ x ∈ F, sz x = 3
  · obtain ⟨x, hx, h⟩ := h3
    have hone : ∃ y ∈ F, sz y = 1 := by
      by_contra hn
      have hlt : (∑ _y ∈ F, (2 : ℕ)) < ∑ y ∈ F, sz y := by
        refine Finset.sum_lt_sum ?_ ⟨x, hx, by omega⟩
        intro y hy
        have hp := (hpos y hy).1
        have hne : sz y ≠ 1 := fun e => hn ⟨y, hy, e⟩
        omega
      rw [Finset.sum_const, Nat.nsmul_eq_mul] at hlt
      omega
    obtain ⟨y, hy, he⟩ := hone
    exact pair x hx y hy (by intro eq; subst y; omega) (by omega)
  have small : ∀ x ∈ F, sz x ≤ 2 := by
    intro x hx
    have hu := (hpos x hx).2
    have hn4 : sz x ≠ 4 := fun e => h4 ⟨x, hx, e⟩
    have hn3 : sz x ≠ 3 := fun e => h3 ⟨x, hx, e⟩
    omega
  by_cases h2 : ∃ x ∈ F, sz x = 2
  · obtain ⟨x, hx, h⟩ := h2
    by_cases h2' : ∃ y ∈ F.erase x, sz y = 2
    · obtain ⟨y, hy, he⟩ := h2'
      obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
      exact pair x hx y hy' hne.symm (by omega)
    have hone : ∀ y ∈ F.erase x, sz y = 1 := by
      intro y hy
      have hy' := (Finset.mem_erase.mp hy).2
      have hp := (hpos y hy').1
      have hs := small y hy'
      have hne : sz y ≠ 2 := fun e => h2' ⟨y, hy, e⟩
      omega
    have hsum := Finset.sum_erase_add F sz hx
    rw [Finset.sum_const_nat hone] at hsum
    obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq (show 2 ≤ (F.erase x).card by omega)
    have hxC : x ∉ C := fun hmem => Finset.notMem_erase x F (hC hmem)
    refine ⟨insert x C, Finset.insert_subset hx (hC.trans (Finset.erase_subset _ _)),
      ?_, Or.inr small⟩
    have he : ∀ y ∈ C, sz y = 1 := fun y hy => hone y (hC hy)
    rw [Finset.sum_insert hxC, Finset.sum_const_nat he, hc, h]
  have hone : ∀ y ∈ F, sz y = 1 := by
    intro y hy
    have hp := (hpos y hy).1
    have hs := small y hy
    have hne : sz y ≠ 2 := fun e => h2 ⟨y, hy, e⟩
    omega
  rw [Finset.sum_const_nat hone] at htot
  obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq (show 4 ≤ F.card by omega)
  refine ⟨B, hB, ?_, Or.inr small⟩
  have he : ∀ y ∈ B, sz y = 1 := fun y hy => hone y (hB hy)
  rw [Finset.sum_const_nat he, hc]

private lemma packFans {α : Type} [DecidableEq α] (F : Finset α) (sz : α → ℕ)
    (A : Finset Cell) (hpos : ∀ x ∈ F, 0 < sz x ∧ sz x ≤ 4)
    (htot : ∑ x ∈ F, sz x = 4*A.card) (hcnt : 2*A.card ≤ F.card) :
    ∃ (p : α → Cell) (k : α → ℕ), (∀ x ∈ F, p x ∈ A ∧ k x + sz x ≤ 4) ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → p x = p y →
        k x + sz x ≤ k y ∨ k y + sz y ≤ k x := by
  induction A using Finset.induction_on generalizing F with
  | empty =>
    have he : F = ∅ := by
      by_contra hn
      have hp : 0 < ∑ x ∈ F, sz x :=
        Finset.sum_pos (fun x hx => (hpos x hx).1) (Finset.nonempty_iff_ne_empty.mpr hn)
      rw [Finset.card_empty, Nat.mul_zero] at htot
      omega
    subst F
    exact ⟨fun _ => (0, 0), fun _ => 0, by simp⟩
  | insert a A ha ih =>
    rw [Finset.card_insert_of_notMem ha] at htot hcnt
    obtain ⟨B, hB, hfour, hcase⟩ := fanBlock F sz hpos (by omega) (by omega)
    have hrest : (∑ x ∈ F \ B, sz x) = 4 * A.card := by
      have he : (∑ x ∈ F \ B, sz x) + (∑ x ∈ B, sz x) = ∑ x ∈ F, sz x :=
        Finset.sum_sdiff hB
      omega
    have hnum : 2 * A.card ≤ (F \ B).card := by
      rcases hcase with hsmall | hsmall
      · have := Finset.card_sdiff_add_card_eq_card hB
        omega
      · have hu : (∑ x ∈ F \ B, sz x) ≤ ∑ _x ∈ F \ B, (2 : ℕ) :=
          Finset.sum_le_sum fun x hx => hsmall x (Finset.mem_sdiff.mp hx).1
        rw [Finset.sum_const, Nat.nsmul_eq_mul] at hu
        omega
    obtain ⟨p, k, hp, hsep⟩ :=
      ih (F \ B) (fun x hx => hpos x (Finset.mem_sdiff.mp hx).1) hrest hnum
    obtain ⟨l, hl, hdisj⟩ := fanOffsets B sz
    rw [hfour] at hl
    refine ⟨fun x => if x ∈ B then a else p x, fun x => if x ∈ B then l x else k x, ?_, ?_⟩
    · intro x hx
      by_cases h : x ∈ B
      · simp only [if_pos h]
        exact ⟨Finset.mem_insert_self _ _, hl x h⟩
      · simp only [if_neg h]
        obtain ⟨hmem, hle⟩ := hp x (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact ⟨Finset.mem_insert_of_mem hmem, hle⟩
    · intro x hx y hy hxy he
      by_cases h : x ∈ B <;> by_cases h' : y ∈ B
      · simpa only [if_pos h, if_pos h'] using hdisj x h y h' hxy
      · simp only [if_pos h, if_neg h'] at he
        exact (ha (he.symm ▸ (hp y (Finset.mem_sdiff.mpr ⟨hy, h'⟩)).1)).elim
      · simp only [if_neg h, if_pos h'] at he
        exact (ha (he ▸ (hp x (Finset.mem_sdiff.mpr ⟨hx, h⟩)).1)).elim
      · simp only [if_neg h, if_neg h'] at he ⊢
        exact hsep x (Finset.mem_sdiff.mpr ⟨hx, h⟩) y (Finset.mem_sdiff.mpr ⟨hy, h'⟩) hxy he

/- Uniform two-copy dissection into at most 2A+2 connected pieces, for
arbitrary edge-connected polyominoes, even if they have holes. -/
set_option maxHeartbeats 2600000 in
theorem twoArea (A : Finset Cell) (hn : A.Nonempty) (he : edgeConnected A) :
  let tq : ℤ × ℤ × Fin 4 → Finset (ℤ × ℤ × Fin 4) := fun ⟨u, v, q⟩ =>
    {(u, v, q), (u, v, q - 1)}
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
    let p := match k with
      | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
      | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
    (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
    A.biUnion fun p =>
      {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
       (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
    ∃ n : ℕ, n ≤ 2*A.card + 2 ∧
      ∃ (P : Fin n → Finset (ℤ × ℤ × Fin 4)) (c : Fin n → Bool) (r : Fin n → Fin 4) (d : Fin n → ℤ × ℤ),
        (∀ i, (P i).Nonempty ∧ ∀ B ⊆ P i, B.Nonempty → B ≠ P i → ∃ a ∈ B, ∃ b ∈ P i \ B, adj a b) ∧
        (∀ s : Bool, (Finset.univ.filter (c · = s)).biUnion (fun i => (P i).biUnion tq) =
          A.biUnion fun p => {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}) ∧
        (∀ i j, i ≠ j → c i = c j → Disjoint ((P i).biUnion tq) ((P j).biUnion tq)) ∧
        (Finset.univ.biUnion (fun i => (P i).image (rt (r i) (d i))) = tgt A ∧
          Pairwise fun i j => Disjoint ((P i).image (rt (r i) (d i))) ((P j).image (rt (r j) (d j)))) := by
  intro tq adj rt tgt
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let tri : Cell → Fin 4 → ℤ × ℤ × Fin 4 := fun p q =>
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0), p.2 - (if q = 2 ∨ q = 3 then 1 else 0), q)
  let ctr : Cell → Cell := fun p => (p.1 - p.2, p.1 + p.2 + 1)
  have hs : ∀ a b, adj a b → adj b a := sideFacts.1
  obtain ⟨F,cnt,cov,sep,hF⟩ :=
    growFans src v adj hs srcFacts.2.1 srcFacts.2.2 sideFacts.2 A hn he
  have shapeF (U) (hu : U ∈ F) := componentShape U (hF U hu).1 (hF U hu).2.1 (hF U hu).2.2
  have hpos : ∀ U ∈ F, 0 < U.card ∧ U.card ≤ 4 :=
    fun U hu => ⟨card_pos.mpr (hF U hu).1,(shapeF U hu).1⟩
  have ht : (∑ U ∈ F, U.card) = 4*A.card := by
    have hd : (↑F : Set (Finset (ℤ × ℤ × Fin 4))).PairwiseDisjoint id :=
      fun U hu W hw hne => sep _ hu _ hw hne
    change (∑ U ∈ F, (id U).card) = 4*A.card
    rw [← card_biUnion hd, cov]
    exact (flagCount A).1
  obtain ⟨p,o,loc,hsep⟩ := packFans F Finset.card A hpos ht (by omega)
  obtain ⟨inv,hv,hi,hrot⟩ := turns
  have place : ∀ U : Finset (ℤ × ℤ × Fin 4), ∃ (k : Fin 4) (d : Cell),
      U ∈ F → ∀ t ∈ U, ∃ q : Fin 4,
        o U ≤ q.val ∧ q.val < o U + U.card ∧ rt k d t = tri (ctr (p U)) q := by
    intro U
    by_cases h : U ∈ F
    · obtain ⟨a,ha⟩ := (hF U h).1
      obtain ⟨k,hk⟩ := (shapeF U h).2
      have ho : o U + U.card ≤ 4 := (loc U h).2
      let l : Fin 4 := ⟨o U,by have := (hpos U h).1; omega⟩
      obtain ⟨d,hd⟩ := hrot (k+l) (v a) (ctr (p U))
      refine ⟨k+l,d,fun _ t ht => ⟨(t.2.2 + k) + l,?_,?_,?_⟩⟩
      · have hb := hk t ht
        simp only [Fin.val_add,show l.val = o U from rfl] at hb ⊢
        omega
      · have hb := hk t ht
        simp only [Fin.val_add,show l.val = o U from rfl] at hb ⊢
        omega
      · have heq : t = tri (v a) t.2.2 := by
          rw [← (hF _ h).2.1 t ht a ha]
          exact (inv t).symm
        rw [add_assoc]
        exact (congr_arg (rt (k+l) d) heq).trans (hd t.2.2)
    exact ⟨0,(0,0),fun m => (h m).elim⟩
  choose r d hd using place
  refine assemble A (2*A.card+2) F r d cnt.le cov sep ?_ ?_ ?_
  · intro U hu
    refine ⟨(hF U hu).1,?_,(hF U hu).2.2⟩
    intro t ht b hb
    exact congr_arg (fun p : Cell => decide ((p.1+p.2)%2 = 0)) ((hF U hu).2.1 t ht b hb)
  · intro U hu t ht
    obtain ⟨q,_,_,hq⟩ := hd U hu t ht
    change rt (r U) (d U) t ∈ tgt A
    rw [hq]
    exact (flagCount A).2.2 (p U) (loc U hu).1 q
  · intro U hu x hx W hw y hy hxy
    obtain ⟨a,ha,ha',e⟩ := hd U hu x hx
    obtain ⟨b,hb,hb',e'⟩ := hd W hw y hy
    have ht : tri (ctr (p U)) a = tri (ctr (p W)) b := e.symm.trans (hxy.trans e')
    have hab : a = b := congr_arg (fun t : ℤ × ℤ × Fin 4 => t.2.2) ht
    have hp : p U = p W := hi ((hv _ _).symm.trans ((congr_arg v ht).trans (hv _ _)))
    have eq : U = W := by
      by_contra hn
      have := hsep U hu W hw hn hp
      omega
    subst W
    have qeq : x.2.2 + r U = y.2.2 + r U :=
      congr_arg (fun t : ℤ × ℤ × Fin 4 => t.2.2) hxy
    calc
      x = tri (v x) x.2.2 := (inv x).symm
      _ = tri (v y) y.2.2 := by rw [(hF _ hu).2.1 x hx y hy,add_right_cancel qeq]
      _ = y := inv y

-- Vertices of a fixed label lie in the same component exactly when
-- no set closed under same-label adjacency separates them.
private lemma scorePieces {X : Type} [DecidableEq X] (S : Finset X)
    (adj : X → X → Prop) (hs : ∀ a b, adj a b → adj b a)
    {Y : Type} (label : X → Y) (h : X → ℕ) (T : Finset X)
    (ht : ∀ x ∈ S, x ∉ T → ∃ y ∈ S, h y < h x ∧ label y = label x ∧ adj y x) :
    ∃ F : Finset (Finset X), F.card ≤ T.card ∧ F.biUnion id = S ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      (∀ U ∈ F, U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, label x = label y) ∧
        ∀ B ⊆ U, B.Nonempty → B ≠ U → ∃ a ∈ B, ∃ b ∈ U \ B, adj a b) := by
  classical
  let closed := fun B : Finset X =>
    ∀ a ∈ B, ∀ b ∈ S, label a = label b → adj a b → b ∈ B
  let key := fun x : X => (label x, fun B : Finset X => closed B → x ∈ B)
  let part := fun z : X => S.filter fun x => key x = key z
  have mem {x z : X} : x ∈ part z ↔ x ∈ S ∧ key x = key z := Finset.mem_filter
  have edge {a b : X} (ha : a ∈ S) (hb : b ∈ S) (e : label a = label b)
      (ab : adj a b) : key a = key b := by
    refine Prod.ext e (funext fun B => propext ?_)
    exact ⟨fun f c => c a (f c) b hb e ab, fun f c => c b (f c) a ha e.symm (hs a b ab)⟩
  refine ⟨(T.filter (· ∈ S)).image part,
    Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_, ?_, ?_⟩
  · apply Finset.ext
    intro x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨U, hU, hx⟩
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hU
      exact (mem.mp hx).1
    · intro hx
      obtain ⟨y, hy, low⟩ := (part x).exists_min_image h ⟨x, mem.mpr ⟨hx, rfl⟩⟩
      obtain ⟨hyS, e⟩ := mem.mp hy
      have hit : y ∈ T := by
        by_contra miss
        obtain ⟨a, ha, lt, eq, ay⟩ := ht y hyS miss
        exact (not_lt_of_ge (low a (mem.mpr ⟨ha, (edge ha hyS eq ay).trans e⟩))) lt
      exact ⟨part y, Finset.mem_image_of_mem part (Finset.mem_filter.mpr ⟨hit, hyS⟩),
        mem.mpr ⟨hx, e.symm⟩⟩
  · intro U hU V hV ne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hV
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have e := (mem.mp hx).2.symm.trans (mem.mp hy).2
    apply ne
    apply Finset.ext
    intro w
    rw [mem, mem, e]
  · intro U hU
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hU
    refine ⟨⟨z, mem.mpr ⟨(Finset.mem_filter.mp hz).2, rfl⟩⟩, ?_, ?_⟩
    · intro x hx y hy
      exact congrArg Prod.fst ((mem.mp hx).2.trans (mem.mp hy).2.symm)
    · rintro B sub ⟨x, hx⟩ ne
      by_contra no
      have c : closed B := by
        intro a ha b hb eq ab
        obtain ⟨haS, e⟩ := mem.mp (sub ha)
        have hbp : b ∈ part z := mem.mpr ⟨hb, (edge haS hb eq ab).symm.trans e⟩
        by_contra out
        exact no ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨hbp, out⟩, ab⟩
      apply ne
      apply Finset.Subset.antisymm sub
      intro y hy
      have f : (key y).2 B := by
        rw [(mem.mp hy).2, ← (mem.mp (sub hx)).2]
        exact fun _ => hx
      exact f c

/-- Only placements of flags need be specified. Without a full 2 by 2 block
there is little allowance for broken contacts. -/
def H1 : Prop :=
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : ℤ × ℤ × Fin 4 → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
    let p := match k with
      | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
      | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
    (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
    A.biUnion fun p =>
      {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
       (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let ok := fun A : Finset Cell =>
    let S := A.biUnion src
    ∃ (r : ℤ×ℤ×Fin 4 → Fin 4) (d : ℤ×ℤ×Fin 4 → Cell)
      (h : ℤ×ℤ×Fin 4 → ℕ) (T : Finset (ℤ×ℤ×Fin 4)),
      let f := fun x => rt (r x) (d x) x
      (∀ x ∈ S, f x ∈ tgt A) ∧ Set.InjOn f ↑S ∧ T.card ≤ A.card + 3 ∧
      ∀ x ∈ S, x ∉ T → ∃ y ∈ S, h y < h x ∧ (col y,r y,d y)=(col x,r x,d x) ∧ adj y x
  ∀ A : Finset Cell, 2 ≤ A.card → edgeConnected A → IsConnected (shape A)ᶜ →
    ¬ (∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A) → ok A

/-- Removal step for a full block. Placements on any smaller admissible
subsets are available. They need not be mutually consistent. -/
def H2 : Prop :=
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : ℤ × ℤ × Fin 4 → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
    let p := match k with
      | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
      | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
    (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
    A.biUnion fun p =>
      {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
       (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let ok := fun A : Finset Cell =>
    let S := A.biUnion src
    ∃ (r : ℤ×ℤ×Fin 4 → Fin 4) (d : ℤ×ℤ×Fin 4 → Cell)
      (h : ℤ×ℤ×Fin 4 → ℕ) (T : Finset (ℤ×ℤ×Fin 4)),
      let f := fun x => rt (r x) (d x) x
      (∀ x ∈ S, f x ∈ tgt A) ∧ Set.InjOn f ↑S ∧ T.card ≤ A.card + 3 ∧
      ∀ x ∈ S, x ∉ T → ∃ y ∈ S, h y < h x ∧ (col y,r y,d y)=(col x,r x,d x) ∧ adj y x
  ∀ A : Finset Cell, 2 ≤ A.card → edgeConnected A → IsConnected (shape A)ᶜ →
    (∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A) →
    (∀ B ⊂ A, 2 ≤ B.card → edgeConnected B → IsConnected (shape B)ᶜ → ok B) → ok A

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → OMA.R_mse_253518_c2_R1.H1 := by
  intro sparse dense
  unfold OMA.R_mse_253518_c2_R1.H1
  intro tq adj rt tgt A hn he hc
  by_cases small : A.card ≤ 1
  · obtain ⟨n,ln,H⟩ := twoArea A hn he
    exact ⟨n,by omega,H⟩
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : ℤ × ℤ × Fin 4 → Cell := fun ⟨x,y,q⟩ =>
    (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : ℤ × ℤ × Fin 4 → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let ok := fun A : Finset Cell =>
    let S := A.biUnion src
    ∃ (r : ℤ × ℤ × Fin 4 → Fin 4) (d : ℤ × ℤ × Fin 4 → Cell)
      (h : ℤ × ℤ × Fin 4 → ℕ) (T : Finset (ℤ × ℤ × Fin 4)),
      let f := fun x => rt (r x) (d x) x
      (∀ x ∈ S, f x ∈ tgt A) ∧ Set.InjOn f ↑S ∧ T.card ≤ A.card + 3 ∧
      ∀ x ∈ S, x ∉ T → ∃ y ∈ S, h y < h x ∧ (col y,r y,d y) = (col x,r x,d x) ∧ adj y x
  have solve (B : Finset Cell) (hB : 2 ≤ B.card)
      (eB : edgeConnected B) (cB : IsConnected (shape B)ᶜ) : ok B := by
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      by_cases sq : (∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ B)
      · exact dense B hB eB cB sq ih
      · exact sparse B hB eB cB sq
  obtain ⟨r,d,h,T,sub,inj,cnt,ht⟩ := solve A (by omega) he hc
  let label := fun x => (col x,r x,d x)
  obtain ⟨F,bound,cov,sep,hF⟩ :=
    scorePieces (A.biUnion src) adj sideFacts.1 label h T ht
  have rep (U : Finset (ℤ × ℤ × Fin 4)) : ∃ t, U ∈ F → t ∈ U := by
    by_cases h : U ∈ F
    · obtain ⟨t,ht⟩ := (hF U h).1
      exact ⟨t,fun _ => ht⟩
    exact ⟨(0,0,0),fun m => (h m).elim⟩
  choose t mt using rep
  have loc {U x} (hu : U ∈ F) (hx : x ∈ U) :
      x ∈ A.biUnion src ∧ rt (r (t U)) (d (t U)) x = rt (r x) (d x) x := by
    have eq := congr_arg Prod.snd ((hF U hu).2.1 (t U) (mt U hu) x hx)
    change (r (t U), d (t U)) = (r x, d x) at eq
    refine ⟨?_,?_⟩
    · rw [← cov]
      exact mem_biUnion.mpr ⟨U,hu,hx⟩
    · rw [Prod.mk.inj eq |>.1,Prod.mk.inj eq |>.2]
  refine assemble A (A.card+3) F (r ∘ t) (d ∘ t) (bound.trans cnt) cov sep ?_ ?_ ?_
  · intro U hu
    exact ⟨(hF U hu).1,fun x hx y hy => congr_arg Prod.fst ((hF U hu).2.1 x hx y hy),
      (hF U hu).2.2⟩
  · intro U hu x hx
    change rt (r (t U)) (d (t U)) x ∈ tgt A
    rw [(loc hu hx).2]
    exact sub x (loc hu hx).1
  · intro U hu x hx W hw y hy hxy
    exact inj (loc hu hx).1 (loc hw hy).1
      ((loc hu hx).2.symm.trans (hxy.trans (loc hw hy).2))

end OMA.R_mse_253518_c2_R1_H1_R1
