import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

-- Credit: @surjray
/-
# Erdős 810 via repeated closed out-neighborhoods

A partial orientation for each of n colors gives closed out-neighborhoods
D y a at vertex y in color a. Count each distinct (neighborhood, vertex)
pair once. H2 asks for a cubic number of ordered pairs agreeing on the
neighborhood. There is no board, grouping, or choice of representatives
in this test.

H1 is a finite second moment bound proved below. Applied at the two
orders separately, it produces boards with incomparable rows. Their
product admits private slots at every cell. The converse uses the
parent's partial Hall lemma. The final estimate bounds the contribution
from each ordered pair of distinct roots.
H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Keep at most n fibers of a finite map. With at most n squared inputs
and fiber sizes at most n, they capture the second moment divided by n. -/
def H1 : Prop :=
  ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (n : ℕ)
    (I : Finset α) (f : α → β), I.card ≤ n ^ 2 →
    (∀ u, (I.filter (fun e => f e = u)).card ≤ n) →
    ∃ B : Finset β, B.card ≤ n ∧
      (∑ e ∈ I, (I.filter (fun g => f g = f e)).card) ≤
        n * (I.filter (fun e => f e ∈ B)).card

/-- For n partial orientations, count ordered pairs of root records
with the same closed out-neighborhood. Diagonal pairs are included. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ n : ℕ, k ≤ n →
    ∃ D : Fin n → Fin n → Finset (Fin n),
      (∀ y a, y ∈ D y a) ∧
      (∀ y v a, y ≠ v → v ∈ D y a → y ∉ D v a) ∧
      let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2, p.1))
      n ^ 3 ≤ K * (∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card)


/-- The n heaviest values of a function on a finite set. -/
theorem heaviest {β : Type} [DecidableEq β] (U : Finset β) (w : β → ℕ)
    (n : ℕ) (h : n ≤ U.card) :
    ∃ B : Finset β, B ⊆ U ∧ B.card = n ∧
      ∀ u ∈ B, ∀ v ∈ U, v ∉ B → w v ≤ w u := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ n ih =>
    obtain ⟨B,sub,sz,top⟩ := ih (by omega)
    have rem : (U \ B).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset sub,sz]
      omega
    obtain ⟨b,hb,high⟩ := exists_max_image _ w rem
    obtain ⟨mem,fresh⟩ := mem_sdiff.mp hb
    refine ⟨insert b B, insert_subset mem sub, by rw [card_insert_of_notMem fresh,sz], ?_⟩
    intro u hu v hv out
    have nv : v ∉ B := fun h => out (mem_insert_of_mem h)
    rcases mem_insert.mp hu with rfl | hu
    · exact high v (mem_sdiff.mpr ⟨hv,nv⟩)
    · exact top _ hu _ hv nv

/-- Let t be the largest omitted fiber size. Charge t per input and
charge any excess to the retained fibers, each of size at most n.
The factor n is sharp when all nonempty fibers have size n. -/
theorem capture : H1 := by
  intro α β _ _ n I f size cap
  let U := I.image f
  let w (u : β) := (I.filter (fun e => f e = u)).card
  obtain ⟨B,sub,sz,top⟩ := heaviest U w (min n U.card) (min_le_right _ _)
  refine ⟨B, sz.le.trans (min_le_left _ _), ?_⟩
  let t := (U \ B).sup w
  have high (u) (hu : u ∈ B) : t ≤ w u := by
    apply Finset.sup_le
    intro v hv
    exact top _ hu _ (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
  have pay : I.card * t ≤ ∑ _u ∈ B, n * t := by
    rw [sum_const,smul_eq_mul]
    by_cases h : (U \ B).Nonempty
    · have lt : B.card < U.card := card_lt_card ⟨sub,sdiff_nonempty.mp h⟩
      have eq : B.card = n := by omega
      rw [eq,← Nat.mul_assoc,← pow_two]
      exact Nat.mul_le_mul_right _ size
    · have z : t = 0 := by simp [t,not_nonempty_iff_eq_empty.mp h]
      simp [z]
  change (∑ e ∈ I, w (f e)) ≤ _
  calc
    _ ≤ ∑ e ∈ I, (t + if f e ∈ B then w (f e) - t else 0) := by
      apply sum_le_sum
      intro e he
      split
      · omega
      · rename_i out
        rw [Nat.add_zero]
        exact Finset.le_sup (f := w) (mem_sdiff.mpr ⟨mem_image_of_mem f he,out⟩)
    _ = I.card * t + ∑ u ∈ B, w u * (w u - t) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter,
        ← sum_fiberwise_eq_sum_filter' I B f (fun u => w u - t)]
      simp only [sum_const, smul_eq_mul, w]
    _ ≤ (∑ _u ∈ B, n * t) + ∑ u ∈ B, n * (w u - t) :=
      Nat.add_le_add pay (sum_le_sum fun u _ => Nat.mul_le_mul_right _ (cap u))
    _ = n * ∑ u ∈ B, w u := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro u hu
      rw [← Nat.mul_add,Nat.add_sub_of_le (high u hu)]
    _ = _ := by rw [show (∑ u ∈ B, w u) = (I.filter (fun e => f e ∈ B)).card from
      sum_card_fiberwise_eq_card_filter I B f]

/-- One row for each retained neighborhood, with its distinct roots
as occupied columns. A color witnessing a record cannot occur at
two cells with both crosses present. -/
theorem records (take : H1) {n K : ℕ} (hn : 0 < n)
    (D : Fin n → Fin n → Finset (Fin n)) (self : ∀ y a, y ∈ D y a)
    (dir : ∀ y v a, y ≠ v → v ∈ D y a → y ∉ D v a)
    (many : let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2, p.1))
            n ^ 3 ≤ K * (∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card)) :
    ∃ (T : Finset (Fin n × Fin n)) (g : Fin n × Fin n → Fin n),
      n ^ 2 ≤ K * T.card ∧
      ∀ e ∈ T, ∀ f ∈ T, g e = g f → (e.1,f.2) ∈ T → (f.1,e.2) ∈ T → e = f := by
  classical
  let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2, p.1))
  have small : I.card ≤ n ^ 2 := card_image_le.trans (by simp [pow_two])
  have cap (U : Finset (Fin n)) : (I.filter (fun e => e.1 = U)).card ≤ n := by
    have sub : I.filter (fun e => e.1 = U) ⊆ {U} ×ˢ (univ : Finset (Fin n)) := by
      intro e he
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp he).2, mem_univ _⟩
    exact (card_le_card sub).trans (by simp)
  obtain ⟨B,bs,score⟩ := take _ _ n I Prod.fst small cap
  obtain ⟨idx⟩ : Nonempty (↥B ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using bs)
  let row (U : Finset (Fin n)) := if h : U ∈ B then idx ⟨U,h⟩ else ⟨0,hn⟩
  have one {U V : Finset (Fin n)} (hu : U ∈ B) (hv : V ∈ B)
      (eq : row U = row V) : U = V := by
    simp only [row, dif_pos hu, dif_pos hv] at eq
    exact congrArg Subtype.val (idx.injective eq)
  let R := I.filter (fun e => e.1 ∈ B)
  let z (p : Finset (Fin n) × Fin n) := (row p.1, p.2)
  let T := R.image z
  have sz : T.card = R.card := by
    apply card_image_of_injOn
    intro p hp q hq eq
    exact Prod.ext (one (mem_filter.mp hp).2 (mem_filter.mp hq).2
      (congrArg Prod.fst eq)) (congrArg (fun e : Fin n × Fin n => e.2) eq)
  have get (e : Fin n × Fin n) (he : e ∈ T) :
      ∃ a, D e.2 a ∈ B ∧ row (D e.2 a) = e.1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hi,hb⟩ := mem_filter.mp hp
    obtain ⟨⟨y,a⟩,_,rfl⟩ := mem_image.mp hi
    exact ⟨a,hb,rfl⟩
  let g (e) := if h : e ∈ T then (get e h).choose else ⟨0,hn⟩
  have spec (e) (he : e ∈ T) : D e.2 (g e) ∈ B ∧ row (D e.2 (g e)) = e.1 := by
    simpa only [g, dif_pos he] using (get e he).choose_spec
  have hit (e) (he : e ∈ T) (v) (hv : (e.1,v) ∈ T) : v ∈ D e.2 (g e) := by
    obtain ⟨a,ha,eq⟩ := get _ hv
    rw [← one ha (spec e he).1 (eq.trans (spec e he).2.symm)]
    exact self _ _
  refine ⟨T,g,?_,?_⟩
  · rw [sz]
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      n ^ 2 * n = n ^ 3 := by ring
      _ ≤ _ := many
      _ ≤ K * (n * R.card) := Nat.mul_le_mul_left _ score
      _ = _ := by ring
  intro e he f hf eq ef fe
  have sy : e.2 = f.2 := by
    by_contra ne
    have a := hit _ hf _ fe
    rw [← eq] at a
    exact dir _ _ _ ne (hit _ he _ ef) a
  exact Prod.ext ((spec e he).2.symm.trans (by rw [sy,eq]; exact (spec f hf).2)) sy

/-- Give each used row its own extra column and use one fresh color
for all these extra cells. This prevents containment of distinct rows
and leaves at least two cells in every used row. -/
theorem mark_rows {q n : ℕ} (pos : 0 < q) (room : 2 * q ≤ n)
    (S : Finset (Fin q × Fin q)) (g : Fin q × Fin q → Fin q)
    (safe : ∀ e ∈ S, ∀ f ∈ S, g e = g f → (e.1,f.2) ∈ S → (f.1,e.2) ∈ S → e = f) :
    ∃ (T : Finset (Fin n × Fin n)) (h : Fin n × Fin n → Fin n),
      S.card ≤ T.card ∧
      (∀ e ∈ T, ∀ f ∈ T, h e = h f → (e.1,f.2) ∈ T → (f.1,e.2) ∈ T → e = f) ∧
      (∀ e ∈ T, ∃ v, e.2 ≠ v ∧ (e.1,v) ∈ T) ∧
      ∀ e ∈ T, ∀ i, (∀ v, (e.1,v) ∈ T → (i,v) ∈ T) → e.1 = i := by
  classical
  let u : Fin q → Fin n := Fin.castLE (by omega)
  let v (i : Fin q) : Fin n := ⟨q + i.val, by omega⟩
  let fresh : Fin n := ⟨q,by omega⟩
  have iu : Function.Injective u := Fin.castLE_injective _
  have iv : Function.Injective v := by
    intro i j eq
    have z := congrArg (fun t : Fin n => t.val) eq
    change q + i.val = q + j.val at z
    exact Fin.ext (Nat.add_left_cancel z)
  have sep (i j) : u i ≠ v j := by
    intro eq
    have z := congrArg (fun t : Fin n => t.val) eq
    change i.val = q + j.val at z
    omega
  have free (i) : u i ≠ fresh := by
    intro eq
    have z := congrArg (fun t : Fin n => t.val) eq
    exact i.isLt.ne z
  let F (e : Fin q × Fin q) := (u e.1, u e.2)
  let M (e : Fin q × Fin q) := (u e.1, v e.1)
  let T := S.image F ∪ S.image M
  have fi : Function.Injective F := by
    intro e f eq
    exact Prod.ext (iu (Prod.mk.inj eq).1) (iu (Prod.mk.inj eq).2)
  have own {i : Fin n} {j : Fin q} (a : (i,v j) ∈ T) : i = u j := by
    rcases mem_union.mp a with a | a
    · obtain ⟨e,_,eq⟩ := mem_image.mp a
      exact (sep _ _ (Prod.mk.inj eq).2).elim
    obtain ⟨e,_,eq⟩ := mem_image.mp a
    exact (Prod.mk.inj eq).1.symm.trans (congrArg u (iv (Prod.mk.inj eq).2))
  have old (i j : Fin q) (a : (u i,u j) ∈ T) : (i,j) ∈ S := by
    rcases mem_union.mp a with a | a
    · obtain ⟨e,he,eq⟩ := mem_image.mp a
      exact (fi (show F e = F (i,j) from eq)) ▸ he
    obtain ⟨e,_,eq⟩ := mem_image.mp a
    exact (sep _ _ (Prod.mk.inj eq).2.symm).elim
  let _ : Nonempty (Fin q × Fin q) := ⟨(⟨0,pos⟩,⟨0,pos⟩)⟩
  let h (e : Fin n × Fin n) := if e.2.val < q then u (g (Function.invFun F e)) else fresh
  have hf (e) : h (F e) = u (g e) := by
    have lt : (F e).2.val < q := e.2.isLt
    simp only [h, if_pos lt, Function.leftInverse_invFun fi e]
  have hm (e) : h (M e) = fresh := by
    have ge : ¬ (M e).2.val < q := Nat.not_lt.mpr (Nat.le_add_right _ _)
    exact if_neg ge
  have inside (e) (he : e ∈ S) : M e ∈ T := mem_union_right _ (mem_image_of_mem M he)
  refine ⟨T,h,?_,?_,?_,?_⟩
  · rw [← card_image_of_injective S fi]
    exact card_le_card subset_union_left
  · intro e he f hf' eq ef fe
    rcases mem_union.mp he with a | a <;> rcases mem_union.mp hf' with c | c <;>
      obtain ⟨p,hp,rfl⟩ := mem_image.mp a <;> obtain ⟨r,hr,rfl⟩ := mem_image.mp c
    · rw [hf,hf] at eq
      exact congrArg F (safe _ hp _ hr (iu eq) (old _ _ ef) (old _ _ fe))
    · rw [hf,hm] at eq
      exact (free _ eq).elim
    · rw [hm,hf] at eq
      exact (free _ eq.symm).elim
    · exact Prod.ext (own ef) (congrArg v (iu (own ef)))
  · intro e he
    rcases mem_union.mp he with a | a <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    · exact ⟨v p.1,sep _ _,inside _ hp⟩
    · exact ⟨u p.2,(sep _ _).symm,mem_union_left _ (mem_image_of_mem F hp)⟩
  intro e he i inc
  rcases mem_union.mp he with a | a <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp a <;>
    exact (own (inc _ (inside _ hp))).symm

/-- On incomparable row supports, every forced slot is private.
A second occupied column supplies an arrow, so an unassigned slot
cannot become eligible by vacuity. -/
theorem private_slots {n b m : ℕ} (T : Finset (Fin n × Fin n)) (C : Fin n → Fin b)
    (h : Fin n × Fin n → Fin b) (z : Fin n × Fin n → Fin m)
    (rule : ∀ e ∈ T, ∀ f ∈ T, h e = h f → e ≠ f →
      (e.1, f.2) ∈ T → (f.1, e.2) ∈ T → C e.2 = C f.2 ∧ z e ≠ z f)
    (other : ∀ e ∈ T, ∃ v, e.2 ≠ v ∧ (e.1,v) ∈ T)
    (anti : ∀ e ∈ T, ∀ i, (∀ v, (e.1,v) ∈ T → (i,v) ∈ T) → e.1 = i) :
    ∃ (A : Fin b → Fin m → Fin n → Fin n → Prop)
      (L : Fin n × Fin n → Finset (Fin n × Fin b × Fin m)),
      (∀ a z t u v, u ≠ v → A a z u v → A a t v u → C u = C v ∧ z ≠ t) ∧
      (∀ e ∈ T, ∀ u a t, (u,a,t) ∈ L e ↔
        e.2 = u ∧ ∀ v, u ≠ v → (e.1,v) ∈ T → A a t u v) ∧
      ∀ e ∈ T, L e = {(e.2,h e,z e)} ∧
        (T.filter (fun f => (e.2,h e,z e) ∈ L f)) = {e} := by
  classical
  have same {i j u : Fin n} (hi : (i,u) ∈ T) (hj : (j,u) ∈ T)
      (hh : h (i,u) = h (j,u)) (hz : z (i,u) = z (j,u)) : i = j := by
    by_contra ne
    exact (rule _ hi _ hj hh (fun eq => ne (congrArg Prod.fst eq)) hi hj).2 hz
  let A (a : Fin b) (t : Fin m) (u v : Fin n) :=
    u ≠ v ∧ ∃ i, (i,u) ∈ T ∧ (i,v) ∈ T ∧ h (i,u) = a ∧ z (i,u) = t
  let L (e : Fin n × Fin n) : Finset (Fin n × Fin b × Fin m) := {(e.2,h e,z e)}
  refine ⟨A,L,?_,?_,?_⟩
  · rintro a t t' u v ne ⟨_,i,iu,iv,hi,zi⟩ ⟨_,j,jv,ju,hj,zj⟩
    rw [← zi, ← zj]
    exact rule _ iu _ jv (hi.trans hj.symm) (fun eq => ne (congrArg Prod.snd eq)) iv ju
  · rintro ⟨x,y⟩ he u a t
    change (u,a,t) ∈ ({(y,h (x,y),z (x,y))} : Finset _) ↔
      y = u ∧ ∀ v, u ≠ v → (x,v) ∈ T → A a t u v
    rw [mem_singleton]
    constructor
    · rintro eq
      obtain ⟨rfl,rl⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rl
      exact ⟨rfl,fun v ne hv => ⟨ne,x,he,hv,rfl,rfl⟩⟩
    · rintro ⟨rfl,win⟩
      obtain ⟨v,ne,hv⟩ := other _ he
      obtain ⟨_,i,hi,_,ha,ht⟩ := win v ne hv
      have eq : x = i := by
        apply anti _ he i
        intro w hw
        by_cases yw : y = w
        · exact yw ▸ hi
        obtain ⟨_,j,hj,hjw,hb,hz⟩ := win w yw hw
        have ji := same hj hi (hb.trans ha.symm) (hz.trans ht.symm)
        exact ji ▸ hjw
      subst i
      exact Prod.ext rfl (Prod.ext ha.symm ht.symm)
  rintro ⟨x,y⟩ he
  refine ⟨rfl,?_⟩
  ext ⟨i,u⟩
  simp only [mem_filter, L, mem_singleton]
  constructor
  · rintro ⟨hi,hs⟩
    have eq : (y,h (x,y),z (x,y)) = (u,h (i,u),z (i,u)) := hs
    obtain ⟨rfl,rl⟩ := Prod.mk.inj eq
    exact Prod.ext (same he hi (Prod.mk.inj rl).1 (Prod.mk.inj rl).2).symm rfl
  · rintro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨he,rfl⟩

/-- Multiply marked boards. The outer color fixes both outer coordinates
in a conflict. Then equality of the inner colors would fix both inner
coordinates too. Containment of product rows projects to both factors. -/
theorem multiply {b m : ℕ} (X : Finset (Fin b × Fin b)) (Y : Finset (Fin m × Fin m))
    (g : Fin b × Fin b → Fin b) (j : Fin m × Fin m → Fin m)
    (gx : ∀ e ∈ X, ∀ f ∈ X, g e = g f → (e.1,f.2) ∈ X → (f.1,e.2) ∈ X → e = f)
    (gy : ∀ e ∈ Y, ∀ f ∈ Y, j e = j f → (e.1,f.2) ∈ Y → (f.1,e.2) ∈ Y → e = f)
    (ox : ∀ e ∈ X, ∃ v, e.2 ≠ v ∧ (e.1,v) ∈ X)
    (ax : ∀ e ∈ X, ∀ i, (∀ v, (e.1,v) ∈ X → (i,v) ∈ X) → e.1 = i)
    (ay : ∀ e ∈ Y, ∀ i, (∀ v, (e.1,v) ∈ Y → (i,v) ∈ Y) → e.1 = i) :
    let n := b * m
    ∃ (T : Finset (Fin n × Fin n)) (C : Fin n → Fin b) (J : Fin n → Fin m)
      (A : Fin b → Fin m → Fin n → Fin n → Prop)
      (L : Fin n × Fin n → Finset (Fin n × Fin b × Fin m)),
      X.card * Y.card ≤ T.card ∧
      (∀ i j, C i = C j → J i = J j → i = j) ∧
      (∀ a z t u v, u ≠ v → A a z u v → A a t v u → C u = C v ∧ z ≠ t) ∧
      (∀ e ∈ T, ∀ u a z, (u,a,z) ∈ L e ↔
        e.2 = u ∧ ∀ v, u ≠ v → (e.1,v) ∈ T → A a z u v) ∧
      ∀ e ∈ T, ∃ t, L e = {t} ∧ T.filter (fun f => t ∈ L f) = {e} := by
  classical
  let n := b * m
  let d : Fin b × Fin m ≃ Fin n := finProdFinEquiv
  let C (i : Fin n) := (d.symm i).1
  let J (i : Fin n) := (d.symm i).2
  have coord (i j) (h : C i = C j) (k : J i = J j) : i = j :=
    d.symm.injective (Prod.ext h k)
  let x (e : Fin n × Fin n) := (C e.1,C e.2)
  let y (e : Fin n × Fin n) := (J e.1,J e.2)
  let T := (univ : Finset (Fin n × Fin n)).filter (fun e => x e ∈ X ∧ y e ∈ Y)
  have mem (e) : e ∈ T ↔ x e ∈ X ∧ y e ∈ Y := by simp only [T,mem_filter,mem_univ,true_and]
  let join (p : (Fin b × Fin b) × (Fin m × Fin m)) :=
    (d (p.1.1,p.2.1),d (p.1.2,p.2.2))
  have back (p) : (x (join p),y (join p)) = p := by simp [x,y,join,C,J]
  have sz : X.card * Y.card ≤ T.card := by
    rw [← card_product]
    apply card_le_card_of_injOn join
    · intro p hp
      apply (mem _).mpr
      have hh : (x (join p),y (join p)) ∈ X ×ˢ Y := by rw [back]; exact hp
      exact mem_product.mp hh
    intro p _ r _ eq
    rw [← back p,eq,back]
  have rule (e) (he : e ∈ T) (f) (hf : f ∈ T) (eq : g (x e) = g (x f))
      (ne : e ≠ f) (ef : (e.1,f.2) ∈ T) (fe : (f.1,e.2) ∈ T) :
      C e.2 = C f.2 ∧ j (y e) ≠ j (y f) := by
    have hx := gx _ ((mem _).mp he).1 _ ((mem _).mp hf).1 eq
      ((mem _).mp ef).1 ((mem _).mp fe).1
    refine ⟨(Prod.mk.inj hx).2,fun h => ne ?_⟩
    have hy := gy _ ((mem _).mp he).2 _ ((mem _).mp hf).2 h
      ((mem _).mp ef).2 ((mem _).mp fe).2
    exact Prod.ext (coord _ _ (Prod.mk.inj hx).1 (Prod.mk.inj hy).1)
      (coord _ _ (Prod.mk.inj hx).2 (Prod.mk.inj hy).2)
  have other (e) (he : e ∈ T) : ∃ v, e.2 ≠ v ∧ (e.1,v) ∈ T := by
    obtain ⟨ex,ey⟩ := (mem _).mp he
    obtain ⟨v,ne,hv⟩ := ox _ ex
    refine ⟨d (v,J e.2),fun eq => ne ?_,(mem _).mpr ?_⟩
    · have eq' := congrArg C eq
      simpa [C,x] using eq'
    · simpa [x,y,C,J] using And.intro hv ey
  have anti (e) (he : e ∈ T) (i) (inc : ∀ v, (e.1,v) ∈ T → (i,v) ∈ T) : e.1 = i := by
    obtain ⟨ex,ey⟩ := (mem _).mp he
    apply coord
    · apply ax _ ex
      intro v hv
      have h := ((mem _).mp (inc (d (v,J e.2))
        ((mem _).mpr (by simpa [x,y,C,J] using And.intro hv ey)))).1
      simpa [x,C] using h
    · apply ay _ ey
      intro v hv
      have h := ((mem _).mp (inc (d (C e.2,v))
        ((mem _).mpr (by simpa [x,y,C,J] using And.intro ex hv)))).2
      simpa [y,J] using h
  obtain ⟨A,L,dir,opts,single⟩ :=
    private_slots T C (fun e => g (x e)) (fun e => j (y e)) rule other anti
  exact ⟨T,C,J,A,L,sz,coord,dir,opts,fun e he => ⟨_,single _ he⟩⟩

/-- Apply the collision estimate at half the requested order and use
the remaining space to separate rows. -/
theorem factor (take : H1) {K k : ℕ} (hk : 0 < k)
    (boards : ∀ n : ℕ, k ≤ n →
      ∃ D : Fin n → Fin n → Finset (Fin n),
        (∀ y a, y ∈ D y a) ∧
        (∀ y v a, y ≠ v → v ∈ D y a → y ∉ D v a) ∧
        let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2, p.1))
        n ^ 3 ≤ K * (∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card))
    (n : ℕ) (hn : 2 * k ≤ n) :
    ∃ (T : Finset (Fin n × Fin n)) (h : Fin n × Fin n → Fin n),
      n ^ 2 ≤ 9 * K * T.card ∧
      (∀ e ∈ T, ∀ f ∈ T, h e = h f → (e.1,f.2) ∈ T → (f.1,e.2) ∈ T → e = f) ∧
      (∀ e ∈ T, ∃ v, e.2 ≠ v ∧ (e.1,v) ∈ T) ∧
      ∀ e ∈ T, ∀ i, (∀ v, (e.1,v) ∈ T → (i,v) ∈ T) → e.1 = i := by
  let q := n / 2
  have hq : k ≤ q := by unfold q; omega
  have pos := hk.trans_le hq
  obtain ⟨D,self,dir,many⟩ := boards q hq
  obtain ⟨S,g,size,safe⟩ := records take pos D self dir many
  obtain ⟨T,h,sz,rule,other,anti⟩ := mark_rows pos (Nat.mul_div_le n 2) S g safe
  refine ⟨T,h,?_,rule,other,anti⟩
  calc
    n ^ 2 ≤ (3 * q) ^ 2 := Nat.pow_le_pow_left (by unfold q; omega) _
    _ = 9 * q ^ 2 := by ring
    _ ≤ 9 * (K * T.card) := Nat.mul_le_mul_left _
      (size.trans (Nat.mul_le_mul_left _ sz))
    _ = _ := by ring

/-- The whole board can serve as the parent's witness set. Each list is
a singleton and every used slot belongs to just one list. -/
theorem all_private (take : H1) (many : H2) :
    ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ b m : ℕ, k ≤ b → k ≤ m →
    let n := b * m
    ∃ (T : Finset (Fin n × Fin n)) (C : Fin n → Fin b) (J : Fin n → Fin m)
      (A : Fin b → Fin m → Fin n → Fin n → Prop)
      (L : Fin n × Fin n → Finset (Fin n × Fin b × Fin m)),
      (4 * n) ^ 2 ≤ K * T.card ∧
      (∀ i j, C i = C j → J i = J j → i = j) ∧
      (∀ a z t u v, u ≠ v → A a z u v → A a t v u → C u = C v ∧ z ≠ t) ∧
      (∀ e ∈ T, ∀ u a z, (u,a,z) ∈ L e ↔
        e.2 = u ∧ ∀ v, u ≠ v → (e.1,v) ∈ T → A a z u v) ∧
      ∀ e ∈ T, ∃ t, L e = {t} ∧ T.filter (fun f => t ∈ L f) = {e} := by
  obtain ⟨K,k,hK,hk,boards⟩ := many
  have h : 0 < 9 * K := by omega
  refine ⟨16 * (9 * K) ^ 2,2 * k,Nat.mul_pos (by decide) (Nat.pow_pos h),by omega,?_⟩
  intro b m hb hm
  obtain ⟨X,g,bx,gx,ox,ax⟩ := factor take hk boards b hb
  obtain ⟨Y,j,by',gy,_,ay⟩ := factor take hk boards m hm
  obtain ⟨T,C,J,A,L,sz,code,dir,opts,priv⟩ := multiply X Y g j gx gy ox ax ay
  refine ⟨T,C,J,A,L,?_,code,dir,opts,priv⟩
  calc
    (4 * (b * m)) ^ 2 = 16 * (b ^ 2 * m ^ 2) := by ring
    _ ≤ 16 * ((9 * K * X.card) * (9 * K * Y.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul bx by')
    _ = 16 * (9 * K) ^ 2 * (X.card * Y.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ sz

theorem main : H1 → H2 →
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro take many
  obtain ⟨K,k,hK,hk,boards⟩ := all_private take many
  refine ⟨K,k,hK,hk,?_⟩
  intro b m hb hm
  obtain ⟨T,C,J,A,L,sz,code,dir,opts,priv⟩ := boards b m hb hm
  refine ⟨T,C,J,A,L,code,dir,opts,T,Subset.rfl,sz,?_⟩
  intro e he
  obtain ⟨t,one,unique⟩ := priv e he
  exact ⟨t,by rw [one]; exact mem_singleton_self _,by rw [unique,card_singleton]; exact hK⟩

/-- Every selected cell gives a distinct incidence. Incidences from one
row have the same neighborhood. Cauchy bounds their ordered coincidences. -/
theorem row_pairs {q : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset (Fin q × Fin q)) (I : Finset α) (F : Fin q × Fin q → α)
    (sig : α → β) (inc : ∀ e ∈ S, F e ∈ I) (inj : Set.InjOn F (↑S))
    (same : ∀ e ∈ S, ∀ f ∈ S, e.1 = f.1 → sig (F e) = sig (F f)) :
    S.card ^ 2 ≤ q * ∑ d ∈ I, (I.filter (fun u => sig u = sig d)).card := by
  let r (i : Fin q) := (S.filter (fun e => e.1 = i)).card
  let w (d : α) := (I.filter (fun u => sig u = sig d)).card
  have total : S.card = ∑ i, r i :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
  have cs : S.card ^ 2 ≤ q * ∑ i, (r i) ^ 2 := by
    rw [total]
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q => (1 : ℕ)) r
  apply cs.trans
  apply Nat.mul_le_mul_left
  have sub : S.image F ⊆ I := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact inc e he
  calc
    _ = ∑ e ∈ S, r e.1 := by
      rw [← sum_fiberwise' S Prod.fst r]
      simp only [sum_const, smul_eq_mul, sq, r]
    _ ≤ ∑ e ∈ S, w (F e) := by
      apply sum_le_sum
      intro e he
      apply card_le_card_of_injOn F
      · intro f hf
        obtain ⟨hs,eq⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨inc _ hs, same _ hs _ he eq⟩
      intro f hf g hg
      exact inj (mem_filter.mp hf).1 (mem_filter.mp hg).1
    _ = ∑ d ∈ S.image F, w d := (sum_image inj).symm
    _ ≤ ∑ d ∈ I, w d := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

/-- Use one extra vertex per row. At a used root and color, the closed
neighborhood is exactly the row support together with its own marker.
No marker points back, and a repeated support still gives distinct rows. -/
theorem encode_rows {q n : ℕ} (room : 2 * q ≤ n)
    (S : Finset (Fin q × Fin q)) (g : Fin q × Fin q → Fin q)
    (safe : ∀ e ∈ S, ∀ f ∈ S, g e = g f → (e.1,f.2) ∈ S → (f.1,e.2) ∈ S → e = f) :
    ∃ D : Fin n → Fin n → Finset (Fin n),
      (∀ y a, y ∈ D y a) ∧
      (∀ y v a, y ≠ v → v ∈ D y a → y ∉ D v a) ∧
      let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2, p.1))
      S.card ^ 2 ≤ q * (∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card) := by
  classical
  let o (j : Fin q) : Fin n := ⟨j.val, by omega⟩
  let d (i : Fin q) : Fin n := ⟨q + i.val, by omega⟩
  have io : Function.Injective o := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  have id' : Function.Injective d := by
    intro i j h
    have eq : q + i.val = q + j.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel eq)
  have dis (i j) : o j ≠ d i := by
    intro h
    have eq : j.val = q + i.val := congrArg Fin.val h
    omega
  let R (i : Fin q) := insert (d i) ((univ.filter (fun j => (i,j) ∈ S)).image o)
  have col (i j) : o j ∈ R i ↔ (i,j) ∈ S := by
    simp only [R, mem_insert, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h|⟨k,hk,eq⟩)
      · exact (dis _ _ h).elim
      rwa [← io eq]
    exact fun h => Or.inr ⟨j,h,rfl⟩
  have ir : Function.Injective R := by
    intro i j h
    have hi : d i ∈ R i := mem_insert_self _ _
    rw [h] at hi
    rcases mem_insert.mp hi with eq|hm
    · exact id' eq
    obtain ⟨v,_,eq⟩ := mem_image.mp hm
    exact (dis _ _ eq).elim
  let D (y a : Fin n) := insert y
    ((S.filter (fun e => o e.2 = y ∧ o (g e) = a)).biUnion (fun e => R e.1))
  have edge (y v a) (ne : y ≠ v) (hv : v ∈ D y a) :
      ∃ e ∈ S, o e.2 = y ∧ o (g e) = a ∧ v ∈ R e.1 := by
    obtain ⟨e,he,mem⟩ := mem_biUnion.mp ((mem_insert.mp hv).resolve_left (Ne.symm ne))
    obtain ⟨hs,hy,ha⟩ := mem_filter.mp he
    exact ⟨e,hs,hy,ha,mem⟩
  have exact_row (e) (he : e ∈ S) : D (o e.2) (o (g e)) = R e.1 := by
    ext v
    constructor
    · intro hv
      by_cases h : o e.2 = v
      · rw [← h]
        exact (col _ _).mpr he
      obtain ⟨f,hf,hy,ha,hv'⟩ := edge _ _ _ h hv
      have eq := io hy
      have fe : f = e := safe f hf e he (io ha) (by rw [← eq]; exact hf) (by rw [eq]; exact he)
      rwa [fe] at hv'
    exact fun hv => mem_insert.mpr (Or.inr (mem_biUnion.mpr
      ⟨e,mem_filter.mpr ⟨he,rfl,rfl⟩,hv⟩))
  refine ⟨D,fun _ _ => mem_insert_self _ _,?_,?_⟩
  · intro y v a ne hv hy
    obtain ⟨e,he,ey,ea,ev⟩ := edge _ _ _ ne hv
    obtain ⟨f,hf,fv,fa,fy⟩ := edge _ _ _ (Ne.symm ne) hy
    rw [← fv] at ev
    rw [← ey] at fy
    have eq := safe e he f hf (io (ea.trans fa.symm)) ((col _ _).mp ev) ((col _ _).mp fy)
    exact ne (ey.symm.trans (by rw [eq, fv]))
  let F (e : Fin q × Fin q) := (R e.1, o e.2)
  apply row_pairs S _ F Prod.fst
  · intro e he
    exact mem_image.mpr ⟨(o e.2,o (g e)),mem_univ _,Prod.ext (exact_row e he) rfl⟩
  · intro e _ f _ h
    obtain ⟨r,c⟩ := Prod.mk.inj h
    exact Prod.ext (ir r) (io c)
  exact fun _ _ _ _ eq => congrArg R eq

/-- Fix the first factor at the parent's cutoff and fit its board and
one disjoint marker per row into each sufficiently large order. -/
theorem converse :
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  classical
  rintro ⟨K,k,hK,hk,boards⟩
  have step : 0 < 2 * k := by omega
  have start := Nat.mul_pos hk step
  refine ⟨K ^ 4,k * (2 * k),Nat.pow_pos hK,start,?_⟩
  intro n hn
  let m := n / (2 * k)
  let q := k * m
  have hm : k ≤ m := (Nat.le_div_iff_mul_le step).mpr hn
  have pm := hk.trans_le hm
  have lo : k ≤ q := Nat.le_mul_of_pos_right _ pm
  have eq : 2 * q + n % (2 * k) = n := by
    simpa only [q,m,Nat.mul_assoc] using Nat.div_add_mod n (2 * k)
  have rem := Nat.mod_lt n step
  have room : 2 * q ≤ n := by omega
  have full : n ≤ 4 * q := by omega
  obtain ⟨T,C,J,A,L,_,dir,opts,Y,sub,big,light⟩ := boards k m (le_refl _) hm
  have cut :=
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.light_cut
      T Y L hK sub big light
  obtain ⟨S,st,size,h,z,rule⟩ :=
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.assign
      OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.partial_hall
      hk pm (Nat.mul_pos hk pm) T C A L dir opts cut
  let g (e : Fin q × Fin q) : Fin q := finProdFinEquiv (h e,z e)
  have safe : ∀ e ∈ S, ∀ f ∈ S, g e = g f → (e.1,f.2) ∈ S → (f.1,e.2) ∈ S → e = f := by
    intro e he f hf same ef fe
    have pairs : (h e,z e) = (h f,z f) := finProdFinEquiv.injective same
    obtain ⟨hp,hz⟩ := Prod.mk.inj pairs
    by_contra ne
    exact (rule _ he _ hf hp ne (st ef) (st fe)).2 hz
  obtain ⟨D,loops,arrows,bound⟩ := encode_rows room S g safe
  let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2,p.1))
  let c := ∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card
  have cells : n ^ 2 ≤ K * K * S.card := (Nat.pow_le_pow_left full 2).trans size
  have count : S.card ^ 2 ≤ n * c :=
    le_trans bound (Nat.mul_le_mul_right c (show q ≤ n by omega))
  refine ⟨D,loops,arrows,?_⟩
  change n ^ 3 ≤ K ^ 4 * c
  apply Nat.le_of_mul_le_mul_left _ (start.trans_le hn)
  calc
    n * n ^ 3 = (n ^ 2) ^ 2 := by ring
    _ ≤ (K * K * S.card) ^ 2 := Nat.pow_le_pow_left cells 2
    _ = K ^ 4 * S.card ^ 2 := by ring
    _ ≤ K ^ 4 * (n * c) := Nat.mul_le_mul_left _ count
    _ = n * (K ^ 4 * c) := by ring

/-- Every common neighborhood of two different roots requires a color
pointing each way. The two sets of colors are disjoint, giving a bound
of floor(n/2) common neighborhoods per ordered pair of distinct roots. -/
theorem common_cap {n : ℕ} (D : Fin n → Fin n → Finset (Fin n))
    (self : ∀ y a, y ∈ D y a)
    (dir : ∀ y v a, y ≠ v → v ∈ D y a → y ∉ D v a)
    (u v : Fin n) (ne : u ≠ v) :
    ((univ.image (D u)) ∩ (univ.image (D v))).card ≤ n / 2 := by
  classical
  let R (i) := univ.image (D i)
  let A (i j) := univ.filter (fun a => j ∈ D i a)
  have use (i j) : (R i ∩ R j).card ≤ (A i j).card := by
    have sub : R i ∩ R j ⊆ (A i j).image (D i) := by
      intro U h
      obtain ⟨hi,hj⟩ := mem_inter.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨c,_,eq⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,eq ▸ self j c⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le
  have dis : Disjoint (A u v) (A v u) := by
    apply disjoint_left.mpr
    intro a h g
    exact dir u v a ne (mem_filter.mp h).2 (mem_filter.mp g).2
  have total : (A u v).card + (A v u).card ≤ n := by
    rw [← card_union_of_disjoint dis]
    simpa using (A u v ∪ A v u).card_le_univ
  have a := use u v
  have b := use v u
  rw [inter_comm] at b
  change (R u ∩ R v).card ≤ n / 2
  omega

/-- Count coincidences by their ordered pair of roots, keeping diagonal
pairs separate. The cap alone is still cubic. -/
theorem score_cap {n : ℕ} (D : Fin n → Fin n → Finset (Fin n))
    (self : ∀ y a, y ∈ D y a)
    (dir : ∀ y v a, y ≠ v → v ∈ D y a → y ∉ D v a) :
    let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2, p.1))
    (∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card) ≤
      n * (n + (n - 1) * (n / 2)) := by
  classical
  let I := (univ : Finset (Fin n × Fin n)).image (fun p => (D p.1 p.2,p.1))
  let R (u) := univ.image (D u)
  have mem (U u) : (U,u) ∈ I ↔ U ∈ R u := by
    constructor
    · intro h
      obtain ⟨⟨i,a⟩,_,eq⟩ := mem_image.mp h
      have same : i = u := (Prod.mk.inj eq).2
      subst i
      exact mem_image.mpr ⟨a,mem_univ _,(Prod.mk.inj eq).1⟩
    intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(u,a),mem_univ _,rfl⟩
  have roots (U) : (I.filter (fun f => f.1 = U)).card =
      ∑ v : Fin n, if U ∈ R v then 1 else 0 := by
    rw [← card_filter]
    have eq : I.filter (fun f => f.1 = U) =
        {U} ×ˢ (univ.filter (fun v => U ∈ R v)) := by
      ext ⟨V,u⟩
      simp only [mem_filter,mem_product,mem_singleton,mem_univ,true_and,mem]
      constructor
      · rintro ⟨hv,rfl⟩
        exact ⟨rfl,hv⟩
      · rintro ⟨rfl,hv⟩
        exact ⟨hv,rfl⟩
    rw [eq,card_product,card_singleton,one_mul]
  have pair (v : Fin n) : (I.filter (fun e => e.1 ∈ R v)).card =
      ∑ u, (R u ∩ R v).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro u _
    have eq : (I.filter (fun e => e.1 ∈ R v)).filter (fun e => e.2 = u) =
        (R u ∩ R v) ×ˢ {u} := by
      ext ⟨V,i⟩
      simp only [mem_filter,mem_product,mem_singleton,mem_inter,mem]
      by_cases same : i = u
      · subst i
        exact Iff.rfl
      · simp [same]
    rw [eq,card_product,card_singleton,mul_one]
  change (∑ e ∈ I, (I.filter (fun f => f.1 = e.1)).card) ≤ _
  simp_rw [roots]
  rw [sum_comm]
  calc
    _ ≤ ∑ _v : Fin n, (n + (n - 1) * (n / 2)) := by
      apply sum_le_sum
      intro v _
      rw [← card_filter,pair,← add_sum_erase _ _ (mem_univ v)]
      apply Nat.add_le_add
      · rw [inter_self]
        exact card_image_le.trans (by simp)
      · calc
          _ ≤ ∑ _u ∈ univ.erase v, n / 2 :=
            sum_le_sum (fun u hu => common_cap D self dir u v (mem_erase.mp hu).1)
          _ = _ := by simp [card_erase_of_mem]
    _ = _ := by simp

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
